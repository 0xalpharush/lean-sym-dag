import Lean
import Lean.Meta.Sym

namespace SymDag

/-!
# `SymM`-Native DAG-Preserving Rewriter (`sym_dag_rw`)

Implements `sym_dag_rw [h1, h2, ...]` directly on top of Lean 4.37's `Lean.Meta.Sym`:
1. Maximally shares the goal via `Sym.preprocessMVar` / `Sym.shareCommon`.
2. Rewrites expressions with `ExprPtr`-keyed memoization (pointer identity) so shared
   DAG subterms are rewritten at most once.
3. For Prop-level `let`-telescopes (such as `rewrite_nm`), peels `let x := v; body`
   without unfolding `x`, rewrites `v` to `v'`, and emits a hoisted
   `have hx : x = v' := hv` binding so every occurrence of `x` in `body` rewrites
   in O(1) using `hx`, keeping both proof size and kernel checking time O(m * n).
4. For term-level `let`-telescopes (such as `addr0_let_in`), walks the `let`-telescope
   directly in local context and emits a strictly linear `let x := v; let y := v'; have h : x = y := hv; ...`
   proof term without `toBetaApp` n-ary beta congruence, achieving O(n) tactic and kernel time.
-/

open Lean Meta Elab Tactic Sym
open Lean.Meta.Sym.Internal

private inductive RwResult where
  | rfl
  | step (expr : Expr) (proof : Expr)

private structure DagRwState where
  /-- Pointer-keyed memoization cache for rewritten subterms. -/
  cache : Std.HashMap ExprPtr RwResult := {}
  /-- Local `let`-bound variables mapped to `(rewrittenExpr, proofFVar : x = rewrittenExpr)`. -/
  varMap : FVarIdMap (Expr × Expr) := {}
  /-- Step budget to prevent non-termination on looping rules. -/
  steps : Nat := 0
  maxSteps : Nat := 1000000

private abbrev DagRwM := ReaderT Sym.Simp.Theorems (StateRefT DagRwState SymM)

private def mkEqTransFast (a b c hab hbc : Expr) : SymM Expr := do
  let α ← Sym.inferType a
  let u ← Sym.getLevel α
  return mkApp6 (mkConst ``Eq.trans [u]) α a b c hab hbc

private def mkEqSymmFast (a b hab : Expr) : SymM Expr := do
  let α ← Sym.inferType a
  let u ← Sym.getLevel α
  return mkApp4 (mkConst ``Eq.symm [u]) α a b hab

private def mkEqReflFast (a : Expr) : SymM Expr := do
  let α ← Sym.inferType a
  let u ← Sym.getLevel α
  return mkApp2 (mkConst ``Eq.refl [u]) α a

private def mkCongrFast (e f a : Expr) (fr ar : RwResult) : SymM RwResult := do
  match fr, ar with
  | .rfl, .rfl => return .rfl
  | .step f' hf, .rfl =>
    let α ← Sym.inferType a
    let u ← Sym.getLevel α
    let β ← Sym.inferType e
    let v ← Sym.getLevel β
    let e' ← mkAppS f' a
    let h := mkApp6 (mkConst ``congrFun' [u, v]) α β f f' hf a
    return .step e' h
  | .rfl, .step a' ha =>
    let α ← Sym.inferType a
    let u ← Sym.getLevel α
    let β ← Sym.inferType e
    let v ← Sym.getLevel β
    let e' ← mkAppS f a'
    let h := mkApp6 (mkConst ``congrArg [u, v]) α β a a' f ha
    return .step e' h
  | .step f' hf, .step a' ha =>
    let α ← Sym.inferType a
    let u ← Sym.getLevel α
    let β ← Sym.inferType e
    let v ← Sym.getLevel β
    let e' ← mkAppS f' a'
    let h := mkApp8 (mkConst ``congr [u, v]) α β f f' a a' hf ha
    return .step e' h

/-- Try matching a single `Sym.Simp.Theorem` against `e` in `SymM`. -/
private def tryTheorem (thm : Sym.Simp.Theorem) (e : Expr) : SymM RwResult := do
  withNewMCtxDepth do
    let mvarCounterSaved := (← getMCtx).mvarCounter
    let some result ← thm.pattern.match? e | return .rfl
    let mut args := result.args
    let us ← result.us.mapM instantiateLevelMVars
    for i in [:args.size] do
      let arg := args[i]!
      if let .mvar mvarId := arg then
        if (← mvarId.isAssigned) then
          args := args.set! i (← instantiateMVarsS arg)
        else
          let decl ← mvarId.getDecl
          if decl.index ≥ mvarCounterSaved then
            return .rfl
      else if arg.hasMVar then
        args := args.set! i (← instantiateMVarsS arg)
    let proof :=
      if let .const declName [] := thm.expr then
        mkAppN (mkConst declName us) args
      else
        mkAppN (thm.expr.instantiateLevelParams thm.pattern.levelParams us) args
    let rhs := thm.rhs.instantiateLevelParams thm.pattern.levelParams us
    let rhs ← Sym.shareCommon rhs
    let expr ← instantiateRevBetaS rhs args
    if isSameExpr e expr then
      return .rfl
    return .step expr proof

/-- Try rewriting the head of `e` using any matching theorem in `thms`. -/
private def tryRules (e : Expr) : DagRwM RwResult := do
  let thms ← read
  let mctx ← getMCtx
  let candidates := thms.getMatch mctx e
  for thm in candidates do
    let r ← tryTheorem thm e
    if r matches .step _ _ then
      return r
  return .rfl

/-- Core `ExprPtr`-memoized DAG rewriter. -/
private partial def rwExpr (e : Expr) : DagRwM RwResult := withIncRecDepth do
  let key : ExprPtr := { expr := e }
  if let some cached := (← get).cache.get? key then
    return cached
  let st ← get
  if st.steps ≥ st.maxSteps then
    throwError "sym_dag_rw: exceeded maximum rewrite steps ({st.maxSteps})"
  modify fun s => { s with steps := s.steps + 1 }
  let res ← rwExprCore e
  modify fun s => { s with cache := s.cache.insert key res }
  return res
where
  rwExprCore (e : Expr) : DagRwM RwResult := do
    -- 1. Check hoisted `let` variable map in O(1)
    if let .fvar fvarId := e then
      if let some (e', h) := (← get).varMap.get? fvarId then
        return .step e' h
      return .rfl
    -- 2. Term-level `let`-telescope: direct linear `let`/`have` hoisting (no `toBetaApp`)
    if e.isLet then
      return ← rwTermLet e
    -- 3. Top-down (`pre`) rule match: avoids congruence on chains like `f (f ... (f a))` or `mod (mod ...)`
    match ← tryRules e with
    | .step e1 h1 =>
      match ← rwExpr e1 with
      | .rfl => return .step e1 h1
      | .step e2 h2 => return .step e2 (← mkEqTransFast e e1 e2 h1 h2)
    | .rfl =>
      -- 4. Recurse into non-dependent function applications
      match e with
      | .app f a =>
        let fTy ← Sym.inferType f
        let isNonDep := match fTy with
          | .forallE _ _ b _ => !b.hasLooseBVar 0
          | _ => false
        let rSub ←
          if isNonDep then
            let fr ← rwExpr f
            let ar ← rwExpr a
            mkCongrFast e f a fr ar
          else
            pure RwResult.rfl
        match rSub with
        | .rfl => return .rfl
        | .step e1 h1 =>
          -- 5. Bottom-up (`post`) rule match on rebuilt application (e.g. `f x0 ... x0` in `rewrite_nm`)
          match ← tryRules e1 with
          | .rfl => return .step e1 h1
          | .step e2 h2 =>
            let h12 ← mkEqTransFast e e1 e2 h1 h2
            match ← rwExpr e2 with
            | .rfl => return .step e2 h12
            | .step e3 h3 => return .step e3 (← mkEqTransFast e e2 e3 h12 h3)
      | _ => return .rfl

  /-- Rewrite a term-level `let`-telescope directly in local context without `toBetaApp`,
      building a single O(n) `let xᵢ := vᵢ; let yᵢ := vᵢ'; have hᵢ : xᵢ = yᵢ := hvᵢ; ...` proof term. -/
  rwTermLet (e : Expr) : DagRwM RwResult := do
    let savedVarMap := (← get).varMap
    let rec go (cur : Expr) (pfFVars rhsFVars : Array Expr) (anyStep : Bool) : DagRwM RwResult := do
      match cur with
      | .letE name type val body nondep =>
        let valRes ← rwExpr val
        match valRes with
        | .rfl =>
          Sym.withLetDeclS name type val (nondep := nondep) fun x => do
            let bodyInst ← instantiateRevS body #[x]
            go bodyInst (pfFVars.push x) (rhsFVars.push x) anyStep
        | .step val' hVal =>
          let yName := name.appendAfter "'"
          let hxName := name.appendAfter "_eq"
          Sym.withLetDeclS name type val (nondep := nondep) fun x => do
          Sym.withLetDeclS yName type val' (nondep := nondep) fun y => do
            let eqTy ← mkAppS₃ (← mkConstS ``Eq [← Sym.getLevel type]) type x y
            Sym.withLetDeclS hxName eqTy hVal (nondep := true) fun hx => do
              modify fun s => {
                s with
                varMap := s.varMap.insert x.fvarId! (y, hx)
                cache := s.cache.insert { expr := x } (.step y hx)
              }
              let bodyInst ← instantiateRevS body #[x]
              go bodyInst (pfFVars.push x |>.push y |>.push hx) (rhsFVars.push x |>.push y) true
      | _ =>
        let bodyRes ← rwExpr cur
        modify fun s => { s with varMap := savedVarMap }
        match bodyRes with
        | .rfl =>
          if !anyStep then
            return .rfl
          else
            let hBody ← mkEqReflFast cur
            let rhs ← mkLetFVars rhsFVars cur (usedLetOnly := true) (generalizeNondepLet := false)
            let rhs ← Sym.shareCommon rhs
            let pf ← mkLetFVars pfFVars hBody (usedLetOnly := false) (generalizeNondepLet := false)
            return .step rhs pf
        | .step body' hBody =>
          let rhs ← mkLetFVars rhsFVars body' (usedLetOnly := true) (generalizeNondepLet := false)
          let rhs ← Sym.shareCommon rhs
          let pf ← mkLetFVars pfFVars hBody (usedLetOnly := false) (generalizeNondepLet := false)
          return .step rhs pf
    go e #[] #[] false

/-- Solve or simplify a goal proposition `target`, peeling Prop-level `let`-telescopes
    and emitting hoisted `have hx : x = v' := hv` proof terms. -/
private partial def solveTarget (target : Expr) : DagRwM (Option Expr × Option Expr) := do
  -- Returns `(some proof, none)` if closed, or `(none, some newTarget)`? 
  -- Actually, return `(proof?, newTarget?)`: if closed, `(some proof, none)`.
  match target with
  | .letE name type val body nondep =>
    -- Rewrite `val` without unfolding earlier `let`s!
    let valRes ← rwExpr val
    Sym.withLetDeclS name type val (nondep := nondep) fun x => do
      let bodyInst ← instantiateRevS body #[x]
      match valRes with
      | .rfl =>
        let (pf?, _) ← solveTarget bodyInst
        match pf? with
        | some pf =>
          let pfAbs ← mkLetFVars #[x] pf (usedLetOnly := false) (generalizeNondepLet := false)
          return (some pfAbs, none)
        | none => return (none, none)
      | .step val' hval =>
        let eqTy ← mkAppS₃ (← mkConstS ``Eq [← Sym.getLevel type]) type x val'
        let hxName := name.appendAfter "_eq"
        Sym.withLetDeclS hxName eqTy hval (nondep := true) fun hx => do
          -- Save/update `varMap` and `cache` for `x`
          modify fun s => {
            s with
            varMap := s.varMap.insert x.fvarId! (val', hx)
            cache := s.cache.insert { expr := x } (.step val' hx)
          }
          let (pf?, _) ← solveTarget bodyInst
          match pf? with
          | some pf =>
            let pfAbs ← mkLetFVars #[x, hx] pf (usedLetOnly := false) (generalizeNondepLet := false)
            return (some pfAbs, none)
          | none => return (none, none)
  | _ =>
    -- Equality goal: `lhs = rhs`
    if target.isAppOfArity ``Eq 3 then
      let lhs := target.getArg! 1
      let rhs := target.getArg! 2
      let rL ← rwExpr lhs
      let rR ← rwExpr rhs
      let eqMatch (a b : Expr) : SymM Bool := do
        if isSameExpr a b then return true
        if a == b then return true
        let a' ← Sym.letToHave a
        let b' ← Sym.letToHave b
        return isSameExpr a' b' || a' == b'
      match rL, rR with
      | .rfl, .rfl =>
        if ← eqMatch lhs rhs then
          return (some (← mkEqReflFast lhs), none)
        else
          return (none, none)
      | .step lhs' hL, .rfl =>
        if ← eqMatch lhs' rhs then
          return (some hL, none)
        else
          return (none, none)
      | .rfl, .step rhs' hR =>
        if ← eqMatch lhs rhs' then
          return (some (← mkEqSymmFast rhs rhs' hR), none)
        else
          return (none, none)
      | .step lhs' hL, .step rhs' hR =>
        if ← eqMatch lhs' rhs' then
          let hRsym ← mkEqSymmFast rhs rhs' hR
          return (some (← mkEqTransFast lhs lhs' rhs hL hRsym), none)
        else
          return (none, none)
    return (none, none)

/-- Rewrite an `Exists` goal `∃ v', lhs = v'` into `∃ v', lhs' = v'` without unfolding `let`s. -/
private def rewriteExistsEqGoal (mvarId : MVarId) (target : Expr) : DagRwM (Option MVarId) := do
  -- target = @Exists α (fun v' => @Eq α lhs v')
  unless target.isAppOfArity ``Exists 2 do return none
  let α := target.getArg! 0
  let pred := target.getArg! 1
  let .lam vName vTy body bi := pred | return none
  unless body.isAppOfArity ``Eq 3 do return none
  let eqLhs := body.getArg! 1
  let eqRhs := body.getArg! 2
  unless eqRhs == .bvar 0 && !eqLhs.hasLooseBVars do return none
  let rL ← rwExpr eqLhs
  match rL with
  | .rfl => return none
  | .step lhs' hL =>
    -- Build proof of `(∃ v', eqLhs = v') = (∃ v', lhs' = v')` via `congrArg`
    let u ← Sym.getLevel α
    let eqConst := mkApp (mkConst ``Eq [u]) α
    let pred' := Expr.lam vName vTy (mkApp2 eqConst lhs' (.bvar 0)) bi
    let newTarget := mkApp2 (mkConst ``Exists [u]) α pred'
    let ctxFn := Expr.lam `x α (mkApp2 (mkConst ``Exists [u]) α
      (Expr.lam vName vTy (mkApp2 eqConst (.bvar 1) (.bvar 0)) bi)) .default
    let eqTargetPf := mkApp6 (mkConst ``congrArg [u, Level.succ Level.zero]) α (mkSort Level.zero) eqLhs lhs' ctxFn hL
    let newMVar ← mkFreshExprSyntheticOpaqueMVar newTarget
    let pf := mkApp4 (mkConst ``Eq.mpr [Level.zero]) target newTarget eqTargetPf newMVar
    mvarId.assign pf
    return some newMVar.mvarId!

/-- Build `Sym.Simp.Theorems` from an array of elaborated lemma expressions. -/
private def buildTheorems (lemmas : Array Expr) : MetaM Sym.Simp.Theorems := do
  let mut thms : Sym.Simp.Theorems := {}
  for e in lemmas do
    let thm ←
      if let .const declName _ := e then
        Sym.Simp.mkTheoremFromDecl declName
      else
        Sym.Simp.mkTheoremFromExpr e
    thms := thms.insert thm
  return thms

/-- Core entry point for `sym_dag_rw`. -/
def symDagRwGoal (mvarId : MVarId) (lemmas : Array Expr) : MetaM (List MVarId) := do
  let thms ← mvarId.withContext <| buildTheorems lemmas
  SymM.run do
    let mvarId ← Sym.preprocessMVar mvarId
    mvarId.withContext do
      let target ← mvarId.getType
      let runDag {α : Type} (act : DagRwM α) : SymM α :=
        act.run thms |>.run' {}
      -- 1. Try direct DAG-hoisted proof for `let`-telescopes & equalities
      let (pf?, _) ← runDag (solveTarget target)
      if let some pf := pf? then
        mvarId.assign pf
        return []
      -- 2. Try `∃ v', lhs = v'` (e.g., `addr0_let_in`)
      if let some newMVar ← runDag (rewriteExistsEqGoal mvarId target) then
        return [newMVar]
      -- 3. Fallback: rewrite equality sides and leave residual equality goal
      if target.isAppOfArity ``Eq 3 then
        let α := target.getArg! 0
        let lhs := target.getArg! 1
        let rhs := target.getArg! 2
        let (rL, rR) ← runDag do return (← rwExpr lhs, ← rwExpr rhs)
        let u ← Sym.getLevel α
        let (lhs', hL?) := match rL with | .rfl => (lhs, none) | .step e' h => (e', some h)
        let (rhs', hR?) := match rR with | .rfl => (rhs, none) | .step e' h => (e', some h)
        if hL?.isNone && hR?.isNone then
          throwError "sym_dag_rw: made no progress"
        let newTarget := mkApp3 (mkConst ``Eq [u]) α lhs' rhs'
        let newMVar ← mkFreshExprSyntheticOpaqueMVar newTarget
        let pf :=
          match hL?, hR? with
          | some hL, none => mkApp6 (mkConst ``Eq.trans [u]) α lhs lhs' rhs hL newMVar
          | none, some hR => mkApp6 (mkConst ``Eq.trans [u]) α lhs rhs' rhs newMVar (mkApp4 (mkConst ``Eq.symm [u]) α rhs rhs' hR)
          | some hL, some hR =>
            let p1 := mkApp6 (mkConst ``Eq.trans [u]) α lhs lhs' rhs' hL newMVar
            mkApp6 (mkConst ``Eq.trans [u]) α lhs rhs' rhs p1 (mkApp4 (mkConst ``Eq.symm [u]) α rhs rhs' hR)
          | none, none => unreachable!
        mvarId.assign pf
        return [newMVar.mvarId!]
      throwError "sym_dag_rw: made no progress on goal{indentExpr target}"

syntax "sym_dag_rw" "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| sym_dag_rw [$ts,*]) => do
    let mvarId ← getMainGoal
    let lemmas ← mvarId.withContext do
      ts.getElems.mapM fun t => Elab.Term.elabTerm t none
    let goals ← symDagRwGoal mvarId lemmas
    replaceMainGoal goals

end SymDag
