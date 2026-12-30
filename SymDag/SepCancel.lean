import Lean
import Lean.Meta.Sym

namespace SymDag

/-!
# Linear-Pass Separation-Logic Cancellation (`sym_sep_cancel`)

Provides:
1. A clean separation-logic algebra typeclass `SepAlg` (`emp`, `star`, `entails`,
   and the standard AC + unit + monotonicity axioms).
2. Pure-Lean reflective cancellation theorems proved without `sorry` or `native_decide`
   using a balanced `AtomTree` (O(log n) lookup) and bottom-up `msort` (O(n log n)
   kernel reduction with primitive `Nat.ble`).
3. A non-empty right-associated chain cancellation theorem requiring only `sep_comm`
   and `sep_swap` (matching `mengine`'s `separation_logic` benchmark axioms).
4. The `sym_sep_cancel` tactic, which hashes predicates into `ExprPtr`-keyed IDs
   in one O(n) pass via `SymM` and discharges the goal with a compact reflective proof.
-/

universe u

/-- Separation-logic algebra with separating conjunction `star`, unit `emp`, and entailment `entails`. -/
class SepAlg (M : Type u) where
  emp : M
  star : M → M → M
  entails : M → M → Prop
  star_comm : ∀ P Q : M, star P Q = star Q P
  star_assoc : ∀ P Q R : M, star (star P Q) R = star P (star Q R)
  star_emp_left : ∀ P : M, star emp P = P
  star_emp_right : ∀ P : M, star P emp = P
  entails_refl : ∀ P : M, entails P P
  star_mono : ∀ P₁ P₂ Q₁ Q₂ : M,
    entails P₁ Q₁ → entails P₂ Q₂ → entails (star P₁ P₂) (star Q₁ Q₂)

/-- Balanced binary tree of atoms for O(log n) kernel lookup using primitive `Nat` division. -/
inductive AtomTree (M : Type u) where
  | leaf (val : M)
  | node (l r : AtomTree M)

/-- Lookup by index in `AtomTree` using structural recursion on the tree. -/
def AtomTree.get {M : Type u} : AtomTree M → Nat → M
  | .leaf v, _ => v
  | .node l r, n => match Nat.mod n 2 with | 0 => l.get (Nat.div n 2) | _ => r.get (Nat.div n 2)

/-- Reified separation-logic expression over atom indices. -/
inductive SepExpr where
  | emp
  | atom (idx : Nat)
  | star (l r : SepExpr)
  deriving Repr, BEq, Inhabited

/-- Evaluate a `SepExpr` in a `SepAlg`. -/
def SepExpr.eval {M : Type u} [SepAlg M] (env : AtomTree M) : SepExpr → M
  | .emp => SepAlg.emp
  | .atom i => env.get i
  | .star l r => SepAlg.star (l.eval env) (r.eval env)

/-- Flatten a `SepExpr` into a list of atom indices in O(n) time. -/
def SepExpr.flatten : SepExpr → List Nat → List Nat
  | .emp, acc => acc
  | .atom i, acc => i :: acc
  | .star l r, acc => l.flatten (r.flatten acc)

/-- Evaluate a list of atom indices as a right-associated `star` chain. -/
def evalList {M : Type u} [SepAlg M] (env : AtomTree M) : List Nat → M
  | [] => SepAlg.emp
  | i :: is => SepAlg.star (env.get i) (evalList env is)

/-- Helper for structurally recursive `mergeNat` (no mutual/well-founded recursion). -/
def mergeNatStep (x : Nat) (xs : List Nat) (rest : List Nat → List Nat) : List Nat → List Nat
  | [] => x :: xs
  | y :: ys =>
    match Nat.ble x y with
    | true => x :: rest (y :: ys)
    | false => y :: mergeNatStep x xs rest ys

/-- Merge two sorted `List Nat`s (structurally recursive, kernel-reducible). -/
def mergeNat : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => mergeNatStep x xs (mergeNat xs) ys

/-- Merge adjacent pairs of lists. -/
def mergePairs : List (List Nat) → List (List Nat)
  | [] => []
  | [xs] => [xs]
  | xs :: ys :: rest => mergeNat xs ys :: mergePairs rest

/-- Repeatedly merge pairs until a single sorted list remains (O(log n) rounds). -/
def mergeAll : Nat → List (List Nat) → List Nat
  | _, [] => []
  | _, [xs] => xs
  | 0, xs :: _ => xs
  | fuel + 1, xss => mergeAll fuel (mergePairs xss)

/-- Bottom-up mergesort on `List Nat` (structurally recursive, O(n log n) in kernel). -/
def msort (xs : List Nat) : List Nat :=
  mergeAll xs.length (xs.map fun x => [x])

/-- Helper for structurally recursive `cancelSorted` (no mutual/well-founded recursion). -/
def cancelSortedStep (x : Nat) (xs : List Nat) (rest : List Nat → List Nat × List Nat × List Nat) :
    List Nat → List Nat × List Nat × List Nat
  | [] => ([], x :: xs, [])
  | y :: ys =>
    match Nat.beq x y with
    | true =>
      let (c, rl, rr) := rest ys
      (x :: c, rl, rr)
    | false =>
      match Nat.ble x y with
      | true =>
        let (c, rl, rr) := rest (y :: ys)
        (c, x :: rl, rr)
      | false =>
        let (c, rl, rr) := cancelSortedStep x xs rest ys
        (c, rl, y :: rr)

/-- Linear-time cancellation of two sorted lists of atom indices (structurally recursive).
    Returns `(common, remL, remR)`. -/
def cancelSorted : List Nat → List Nat → List Nat × List Nat × List Nat
  | [], ys => ([], [], ys)
  | x :: xs, ys => cancelSortedStep x xs (cancelSorted xs) ys

/-! ### Permutation and Correctness Proofs -/

private theorem mergeNat_perm (xs ys : List Nat) : List.Perm (mergeNat xs ys) (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => simp [mergeNat]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [mergeNat, mergeNatStep]
    | cons y ys ihy =>
      simp only [mergeNat, mergeNatStep]
      cases Nat.ble x y
      · have h1 : List.Perm (y :: mergeNatStep x xs (mergeNat xs) ys) (y :: ((x :: xs) ++ ys)) :=
          List.Perm.cons y (by simpa [mergeNat] using ihy)
        have h2 : List.Perm (y :: ((x :: xs) ++ ys)) ((x :: xs) ++ (y :: ys)) :=
          List.perm_middle.symm
        exact h1.trans h2
      · exact List.Perm.cons x (ihx (y :: ys))

private theorem mergePairs_perm (xss : List (List Nat)) :
    List.Perm (mergePairs xss).flatten xss.flatten := by
  match xss with
  | [] => simp [mergePairs]
  | [xs] => simp [mergePairs]
  | xs :: ys :: rest =>
    simp only [mergePairs, List.flatten_cons]
    have h1 := mergeNat_perm xs ys
    have h2 := mergePairs_perm rest
    rw [← List.append_assoc]
    exact h1.append h2

private theorem mergePairs_length_le (l : List (List Nat)) :
    (mergePairs l).length ≤ (l.length + 1) / 2 := by
  match l with
  | [] => simp [mergePairs]
  | [_] => simp [mergePairs]
  | _ :: _ :: r =>
    simp only [mergePairs, List.length_cons]
    have := mergePairs_length_le r
    omega

private theorem mergeAll_perm (fuel : Nat) (xss : List (List Nat))
    (hfuel : xss.length ≤ fuel + 1) :
    List.Perm (mergeAll fuel xss) xss.flatten := by
  induction fuel generalizing xss with
  | zero =>
    match xss with
    | [] => simp [mergeAll]
    | [xs] => simp [mergeAll]
    | _ :: _ :: _ => simp at hfuel
  | succ fuel ih =>
    match xss with
    | [] => simp [mergeAll]
    | [xs] => simp [mergeAll]
    | xs :: ys :: rest =>
      simp only [mergeAll]
      have hlen : (mergePairs (xs :: ys :: rest)).length ≤ fuel + 1 := by
        have := mergePairs_length_le (xs :: ys :: rest)
        simp only [List.length_cons] at hfuel this ⊢
        omega
      exact (ih (mergePairs (xs :: ys :: rest)) hlen).trans (mergePairs_perm (xs :: ys :: rest))

theorem msort_perm (xs : List Nat) : List.Perm (msort xs) xs := by
  unfold msort
  have hlen : (xs.map fun x => [x]).length ≤ xs.length + 1 := by simp
  have h1 := mergeAll_perm xs.length (xs.map fun x => [x]) hlen
  have h2 : ∀ l : List Nat, (l.map fun x => [x]).flatten = l := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp [ih]
  rw [h2 xs] at h1
  exact h1

private theorem star_swap {M : Type u} [SepAlg M] (P Q R : M) :
    SepAlg.star P (SepAlg.star Q R) = SepAlg.star Q (SepAlg.star P R) := by
  rw [← SepAlg.star_assoc, SepAlg.star_comm P Q, SepAlg.star_assoc]

theorem evalList_perm {M : Type u} [SepAlg M] (env : AtomTree M)
    {xs ys : List Nat} (h : List.Perm xs ys) :
    evalList env xs = evalList env ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (SepAlg.star (env.get x)) ih
  | swap x y l => exact star_swap (env.get y) (env.get x) (evalList env l)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem evalList_append {M : Type u} [SepAlg M] (env : AtomTree M) (xs ys : List Nat) :
    evalList env (xs ++ ys) = SepAlg.star (evalList env xs) (evalList env ys) := by
  induction xs with
  | nil => simp [evalList, SepAlg.star_emp_left]
  | cons x xs ih =>
    simp only [List.cons_append, evalList, ih, SepAlg.star_assoc]

theorem evalList_flatten {M : Type u} [SepAlg M] (env : AtomTree M)
    (e : SepExpr) (acc : List Nat) :
    evalList env (e.flatten acc) = SepAlg.star (e.eval env) (evalList env acc) := by
  induction e generalizing acc with
  | emp => simp [SepExpr.flatten, SepExpr.eval, SepAlg.star_emp_left]
  | atom i => rfl
  | star l r ihl ihr =>
    simp only [SepExpr.flatten, SepExpr.eval, ihl, ihr, SepAlg.star_assoc]

theorem eval_eq_evalList_flatten {M : Type u} [SepAlg M] (env : AtomTree M) (e : SepExpr) :
    e.eval env = evalList env (e.flatten []) := by
  rw [evalList_flatten, evalList, SepAlg.star_emp_right]

theorem evalList_msort {M : Type u} [SepAlg M] (env : AtomTree M) (xs : List Nat) :
    evalList env (msort xs) = evalList env xs :=
  evalList_perm env (msort_perm xs)

theorem cancelSorted_spec {M : Type u} [SepAlg M] (env : AtomTree M)
    (xs ys : List Nat) :
    let r := cancelSorted xs ys
    evalList env xs = SepAlg.star (evalList env r.1) (evalList env r.2.1) ∧
    evalList env ys = SepAlg.star (evalList env r.1) (evalList env r.2.2) := by
  induction xs generalizing ys with
  | nil =>
    simp [cancelSorted, evalList, SepAlg.star_emp_left]
  | cons x xs ihx =>
    induction ys with
    | nil =>
      simp [cancelSorted, cancelSortedStep, evalList, SepAlg.star_emp_left]
    | cons y ys ihy =>
      simp only [cancelSorted, cancelSortedStep]
      cases hxy : Nat.beq x y
      · cases Nat.ble x y
        · have ⟨hl, hr⟩ : evalList env (x :: xs) = SepAlg.star (evalList env (cancelSortedStep x xs (cancelSorted xs) ys).1) (evalList env (cancelSortedStep x xs (cancelSorted xs) ys).2.1) ∧
              evalList env ys = SepAlg.star (evalList env (cancelSortedStep x xs (cancelSorted xs) ys).1) (evalList env (cancelSortedStep x xs (cancelSorted xs) ys).2.2) := by
            simpa [cancelSorted] using ihy
          refine ⟨hl, ?_⟩
          simp only [evalList, hr]
          rw [← SepAlg.star_assoc, SepAlg.star_comm (env.get y), SepAlg.star_assoc]
        · have ⟨hl, hr⟩ := ihx (y :: ys)
          refine ⟨?_, hr⟩
          simp only [evalList, hl]
          rw [← SepAlg.star_assoc, SepAlg.star_comm (env.get x), SepAlg.star_assoc]
      · have hxy' : x = y := Nat.eq_of_beq_eq_true hxy
        subst hxy'
        have ⟨hl, hr⟩ := ihx ys
        refine ⟨?_, ?_⟩
        · simp only [evalList, hl, SepAlg.star_assoc]
        · simp only [evalList, hr, SepAlg.star_assoc]

/-- Reflective equality theorem for `SepAlg`. -/
theorem sep_cancel_eq {M : Type u} [SepAlg M] (env : AtomTree M) (lhs rhs : SepExpr)
    (h : msort (lhs.flatten []) = msort (rhs.flatten [])) :
    lhs.eval env = rhs.eval env := by
  rw [eval_eq_evalList_flatten, eval_eq_evalList_flatten,
      ← evalList_msort env (lhs.flatten []), ← evalList_msort env (rhs.flatten []), h]

/-- Reflective full-cancellation entailment theorem for `SepAlg`. -/
theorem sep_cancel_entails_full {M : Type u} [SepAlg M] (env : AtomTree M) (lhs rhs : SepExpr)
    (h : msort (lhs.flatten []) = msort (rhs.flatten [])) :
    SepAlg.entails (lhs.eval env) (rhs.eval env) := by
  rw [sep_cancel_eq env lhs rhs h]
  exact SepAlg.entails_refl _

/-- Reflective partial-cancellation entailment theorem for `SepAlg`. -/
theorem sep_cancel_entails_partial {M : Type u} [SepAlg M] (env : AtomTree M)
    (lhs rhs : SepExpr) (common remL remR : List Nat)
    (h : cancelSorted (msort (lhs.flatten [])) (msort (rhs.flatten [])) = (common, remL, remR))
    (hrem : SepAlg.entails (evalList env remL) (evalList env remR)) :
    SepAlg.entails (lhs.eval env) (rhs.eval env) := by
  have ⟨hl, hr⟩ := cancelSorted_spec env (msort (lhs.flatten [])) (msort (rhs.flatten []))
  rw [h] at hl hr
  rw [eval_eq_evalList_flatten, eval_eq_evalList_flatten,
      ← evalList_msort env (lhs.flatten []), ← evalList_msort env (rhs.flatten []), hl, hr]
  exact SepAlg.star_mono _ _ _ _ (SepAlg.entails_refl _) hrem

/-! ### Non-empty Right-Associated Chain Cancellation (only `sep_comm` + `sep_swap`) -/

/-- Evaluate a non-empty list of atom indices as a right-associated `sep` chain. -/
def evalNE {M : Type u} (sep : M → M → M) (env : AtomTree M) : Nat → List Nat → M
  | x, [] => env.get x
  | x, y :: ys => sep (env.get x) (evalNE sep env y ys)

private theorem evalNE_perm_aux {M : Type u} (sep : M → M → M)
    (sep_comm : ∀ P Q : M, sep P Q = sep Q P)
    (sep_swap : ∀ P Q R : M, sep P (sep Q R) = sep Q (sep P R))
    (env : AtomTree M)
    {xs ys : List Nat} (h : List.Perm xs ys) :
    ∀ (x y : Nat) (xs' ys' : List Nat), xs = x :: xs' → ys = y :: ys' →
      evalNE sep env x xs' = evalNE sep env y ys' := by
  induction h with
  | nil => intro _ _ _ _ h1 _; cases h1
  | cons a hp ih =>
    intro x y xs' ys' hx hy
    cases hx; cases hy
    rename_i l1 l2
    cases l1 with
    | nil =>
      have hnil := hp.nil_eq
      subst hnil
      rfl
    | cons x1 xs1 =>
      cases l2 with
      | nil =>
        have hnil := hp.symm.nil_eq
        cases hnil
      | cons y1 ys1 =>
        exact congrArg (sep (env.get a)) (ih x1 y1 xs1 ys1 rfl rfl)
  | swap a b l =>
    intro x y xs' ys' hx hy
    cases hx; cases hy
    cases l with
    | nil => exact sep_comm (env.get b) (env.get a)
    | cons c cs => exact sep_swap (env.get b) (env.get a) (evalNE sep env c cs)
  | trans hp1 _ ih1 ih2 =>
    intro x y xs' ys' hx hy
    cases hx; cases hy
    rename_i l2 _
    cases l2 with
    | nil =>
      have hnil := hp1.symm.nil_eq
      cases hnil
    | cons z zs =>
      exact (ih1 x z xs' zs rfl rfl).trans (ih2 z y zs ys' rfl rfl)

/-- Reflective equality for non-empty right-associated `sep` chains using only `sep_comm` and `sep_swap`. -/
theorem sep_chain_eq_of_msort {M : Type u} (sep : M → M → M)
    (sep_comm : ∀ P Q : M, sep P Q = sep Q P)
    (sep_swap : ∀ P Q R : M, sep P (sep Q R) = sep Q (sep P R))
    (env : AtomTree M) (x y : Nat) (xs ys : List Nat)
    (h : msort (x :: xs) = msort (y :: ys)) :
    evalNE sep env x xs = evalNE sep env y ys := by
  have hp : List.Perm (x :: xs) (y :: ys) :=
    (msort_perm (x :: xs)).symm.trans (h ▸ msort_perm (y :: ys))
  exact evalNE_perm_aux sep sep_comm sep_swap env hp x y xs ys rfl rfl

/-! ### `SymM`-Native Tactic Implementation (`sym_sep_cancel`) -/

section Tactic
open Lean Meta Elab Tactic Sym

/-- Build a balanced `AtomTree` from an array of atom expressions so that `AtomTree.get tree i = atoms[i]`. -/
private partial def mkAtomTreeExpr (u : Level) (M : Expr) (atoms : Array Expr) : Expr :=
  if atoms.size == 0 then
    mkApp2 (mkConst ``AtomTree.leaf [u]) M (mkConst ``Unit.unit)
  else if atoms.size == 1 then
    mkApp2 (mkConst ``AtomTree.leaf [u]) M atoms[0]!
  else Id.run do
    let mut evens : Array Expr := #[]
    let mut odds : Array Expr := #[]
    for i in [:atoms.size] do
      if i % 2 == 0 then
        evens := evens.push atoms[i]!
      else
        odds := odds.push atoms[i]!
    let l := mkAtomTreeExpr u M evens
    let r := mkAtomTreeExpr u M odds
    mkApp3 (mkConst ``AtomTree.node [u]) M l r

private def mkNatListExpr (xs : List Nat) : Expr :=
  let natTy := mkConst ``Nat
  let nilE := mkApp (mkConst ``List.nil [Level.zero]) natTy
  let consC := mkApp (mkConst ``List.cons [Level.zero]) natTy
  xs.foldr (fun n acc => mkApp2 consC (mkNatLit n) acc) nilE

private def mkSepExprExpr : SepExpr → Expr
  | .emp => mkConst ``SepExpr.emp
  | .atom i => mkApp (mkConst ``SepExpr.atom) (mkNatLit i)
  | .star l r => mkApp2 (mkConst ``SepExpr.star) (mkSepExprExpr l) (mkSepExprExpr r)

private structure AtomTable where
  map : Std.HashMap ExprPtr Nat := {}
  atoms : Array Expr := #[]
  deriving Inhabited

private def AtomTable.intern (t : AtomTable) (e : Expr) : AtomTable × Nat :=
  let key : ExprPtr := { expr := e }
  match t.map.get? key with
  | some idx => (t, idx)
  | none =>
    let idx := t.atoms.size
    ({ map := t.map.insert key idx, atoms := t.atoms.push e }, idx)

/-- Reify a `SepAlg` expression into a `SepExpr` in one O(n) pass using `ExprPtr` identity. -/
private partial def reifySepAlg (empExpr starFn : Expr) (e : Expr)
    (tbl : AtomTable) : AtomTable × SepExpr :=
  if isSameExpr e empExpr then
    (tbl, .emp)
  else if e.isAppOfArity ``SepAlg.emp 2 then
    (tbl, .emp)
  else if e.isAppOfArity ``SepAlg.star 4 then
    let l := e.getArg! 2
    let r := e.getArg! 3
    let (tbl, rl) := reifySepAlg empExpr starFn l tbl
    let (tbl, rr) := reifySepAlg empExpr starFn r tbl
    (tbl, .star rl rr)
  else if e.isApp && e.getAppNumArgs == 2 && isSameExpr e.getAppFn starFn then
    let l := e.getArg! 0
    let r := e.getArg! 1
    let (tbl, rl) := reifySepAlg empExpr starFn l tbl
    let (tbl, rr) := reifySepAlg empExpr starFn r tbl
    (tbl, .star rl rr)
  else
    let (tbl, idx) := tbl.intern e
    (tbl, .atom idx)

/-- Flatten a right-associated raw `sep` chain into atom indices in one O(n) pass. -/
private partial def flattenRawSep (sepFn : Expr) (e : Expr)
    (tbl : AtomTable) (acc : Array Nat) : AtomTable × Array Nat :=
  if e.isApp && e.getAppNumArgs == 2 && isSameExpr e.getAppFn sepFn then
    let head := e.getArg! 0
    let rest := e.getArg! 1
    let (tbl, idx) := tbl.intern head
    flattenRawSep sepFn rest tbl (acc.push idx)
  else
    let (tbl, idx) := tbl.intern e
    (tbl, acc.push idx)

/-- Solve a `SepAlg` equality or entailment goal using `SymM` + reflective `msort` cancellation. -/
private def solveSepAlgGoal (mvarId : MVarId) (isEq : Bool) (M inst lhs rhs : Expr) : SymM (List MVarId) := do
  let u ← Sym.getLevel M
  let u := u.dec.getD Level.zero
  let empExpr ← Sym.shareCommon (mkApp2 (mkConst ``SepAlg.emp [u]) M inst)
  let starFn ← Sym.shareCommon (mkApp2 (mkConst ``SepAlg.star [u]) M inst)
  let (tbl, lhsReif) := reifySepAlg empExpr starFn lhs {}
  let (tbl, rhsReif) := reifySepAlg empExpr starFn rhs tbl
  let envAtoms := if tbl.atoms.isEmpty then #[empExpr] else tbl.atoms
  let envExpr := mkAtomTreeExpr u M envAtoms
  let lhsExpr := mkSepExprExpr lhsReif
  let rhsExpr := mkSepExprExpr rhsReif
  let lhsSorted := msort (lhsReif.flatten [])
  let rhsSorted := msort (rhsReif.flatten [])
  if lhsSorted == rhsSorted then
    let rflPf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero])
      (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat))
      (mkNatListExpr lhsSorted)
    let pf :=
      if isEq then
        mkApp6 (mkConst ``sep_cancel_eq [u]) M inst envExpr lhsExpr rhsExpr rflPf
      else
        mkApp6 (mkConst ``sep_cancel_entails_full [u]) M inst envExpr lhsExpr rhsExpr rflPf
    mvarId.assign pf
    return []
  else if !isEq then
    let (common, remL, remR) := cancelSorted lhsSorted rhsSorted
    let listNatTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)
    let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) listNatTy listNatTy
    let prodTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) listNatTy pairTy
    let commonE := mkNatListExpr common
    let remLE := mkNatListExpr remL
    let remRE := mkNatListExpr remR
    let tripleE := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
      listNatTy pairTy commonE
      (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) listNatTy listNatTy remLE remRE)
    let rflPf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) prodTy tripleE
    let evalRemL := mkApp4 (mkConst ``evalList [u]) M inst envExpr remLE
    let evalRemR := mkApp4 (mkConst ``evalList [u]) M inst envExpr remRE
    let remGoalTy := mkApp4 (mkConst ``SepAlg.entails [u]) M inst evalRemL evalRemR
    let remMVar ← mkFreshExprSyntheticOpaqueMVar remGoalTy
    let pf := mkAppN (mkConst ``sep_cancel_entails_partial [u])
      #[M, inst, envExpr, lhsExpr, rhsExpr, commonE, remLE, remRE, rflPf, remMVar]
    mvarId.assign pf
    return [remMVar.mvarId!]
  else
    throwError "sym_sep_cancel: multisets do not match"

/-- Solve a raw `(sep, sep_comm, sep_swap)` equality goal on right-associated chains. -/
private def solveRawSepGoal (mvarId : MVarId) (M lhs rhs sepComm sepSwap : Expr) : SymM (List MVarId) := do
  let u ← Sym.getLevel M
  let u := u.dec.getD Level.zero
  unless lhs.isApp && lhs.getAppNumArgs == 2 do
    throwError "sym_sep_cancel: expected binary `sep` application on LHS"
  let sepFn := lhs.getAppFn
  let (tbl, lhsArr) := flattenRawSep sepFn lhs {} #[]
  let (tbl, rhsArr) := flattenRawSep sepFn rhs tbl #[]
  if lhsArr.isEmpty || rhsArr.isEmpty then
    throwError "sym_sep_cancel: empty sep chain"
  let lhsList := lhsArr.toList
  let rhsList := rhsArr.toList
  let lhsSorted := msort lhsList
  let rhsSorted := msort rhsList
  unless lhsSorted == rhsSorted do
    throwError "sym_sep_cancel: multisets do not match"
  let envExpr := mkAtomTreeExpr u M tbl.atoms
  let x := lhsList.head!
  let xs := lhsList.tail!
  let y := rhsList.head!
  let ys := rhsList.tail!
  let rflPf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero])
    (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat))
    (mkNatListExpr lhsSorted)
  let pf := mkAppN (mkConst ``sep_chain_eq_of_msort [u])
    #[M, sepFn, sepComm, sepSwap, envExpr, mkNatLit x, mkNatLit y,
      mkNatListExpr xs, mkNatListExpr ys, rflPf]
  mvarId.assign pf
  return []

/-- Core entry point for `sym_sep_cancel`. -/
def symSepCancelGoal (mvarId : MVarId) (rawLemmas? : Option (Expr × Expr) := none) : MetaM (List MVarId) := do
  SymM.run do
    let mvarId ← Sym.preprocessMVar mvarId
    mvarId.withContext do
      let target ← mvarId.getType
      if target.isAppOfArity ``SepAlg.entails 4 then
        let M := target.getArg! 0
        let inst := target.getArg! 1
        let lhs := target.getArg! 2
        let rhs := target.getArg! 3
        solveSepAlgGoal mvarId false M inst lhs rhs
      else if target.isAppOfArity ``Eq 3 then
        let M := target.getArg! 0
        let lhs := target.getArg! 1
        let rhs := target.getArg! 2
        if let some (sepComm, sepSwap) := rawLemmas? then
          solveRawSepGoal mvarId M lhs rhs sepComm sepSwap
        else
          let u ← Sym.getLevel M
          let u := u.dec.getD Level.zero
          let instTy := mkApp (mkConst ``SepAlg [u]) M
          if let .some inst ← trySynthInstance instTy then
            let inst ← Sym.shareCommon inst
            solveSepAlgGoal mvarId true M inst lhs rhs
          else
            throwError "sym_sep_cancel: no `SepAlg` instance found for {M} (pass `[sep_comm, sep_swap]` for raw chains)"
      else
        throwError "sym_sep_cancel: expected `SepAlg.entails` or `Eq` goal, got {target}"

syntax "sym_sep_cancel" : tactic
syntax "sym_sep_cancel" "[" term "," term "]" : tactic

elab_rules : tactic
  | `(tactic| sym_sep_cancel) => do
    let goals ← symSepCancelGoal (← getMainGoal)
    replaceMainGoal goals
  | `(tactic| sym_sep_cancel [$comm, $swap]) => do
    let mvarId ← getMainGoal
    let (commE, swapE) ← mvarId.withContext do
      let c ← Elab.Term.elabTerm comm none
      let s ← Elab.Term.elabTerm swap none
      return (c, s)
    let goals ← symSepCancelGoal mvarId (some (commE, swapE))
    replaceMainGoal goals

end Tactic

end SymDag
