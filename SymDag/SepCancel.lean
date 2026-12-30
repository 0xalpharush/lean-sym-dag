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

/-! ### Direct O(n log n) Radix-Tree AC Proof-Term Lemmas (Zero Kernel WHNF) -/

/-- Derive associativity from `sep_comm` and `sep_swap`. -/
theorem ac_assoc {M : Type u} (sep : M → M → M)
    (sep_comm : ∀ P Q : M, sep P Q = sep Q P)
    (sep_swap : ∀ P Q R : M, sep P (sep Q R) = sep Q (sep P R))
    (P Q R : M) : sep (sep P Q) R = sep P (sep Q R) := by
  rw [sep_comm (sep P Q) R, sep_swap R P Q, sep_comm R Q]

/-- Partition step: route head `x` into the left bucket `L`. -/
theorem ac_split_add_l {M : Type u} (sep : M → M → M)
    (sep_comm : ∀ P Q : M, sep P Q = sep Q P)
    (sep_swap : ∀ P Q R : M, sep P (sep Q R) = sep Q (sep P R))
    (x A L R : M) (h : A = sep L R) : sep x A = sep (sep x L) R := by
  rw [h, ac_assoc sep sep_comm sep_swap]

/-- Partition step: route head `x` into the right bucket `R`. -/
theorem ac_split_add_r {M : Type u} (sep : M → M → M)
    (sep_swap : ∀ P Q R : M, sep P (sep Q R) = sep Q (sep P R))
    (x A L R : M) (h : A = sep L R) : sep x A = sep L (sep x R) := by
  rw [h, sep_swap]

/-- Partition base step: first element routed right when suffix is all-left. -/
theorem ac_split_first_r {M : Type u} (sep : M → M → M)
    (sep_comm : ∀ P Q : M, sep P Q = sep Q P)
    (x A L : M) (h : A = L) : sep x A = sep L x := by
  rw [h, sep_comm]

/-- Binary congruence for `sep`. -/
theorem ac_congr {M : Type u} (sep : M → M → M)
    (L L' R R' : M) (hL : L = L') (hR : R = R') : sep L R = sep L' R' := by
  rw [hL, hR]

/-- Left congruence for `sep`. -/
theorem ac_congr_l {M : Type u} (sep : M → M → M)
    (L L' R : M) (hL : L = L') : sep L R = sep L' R := by
  rw [hL]

/-- Right congruence for `sep`. -/
theorem ac_congr_r {M : Type u} (sep : M → M → M)
    (L R R' : M) (hR : R = R') : sep L R = sep L R' := by
  rw [hR]

/-- Swap lemma for `SepAlg.star`. -/
theorem sep_alg_swap {M : Type u} [SepAlg M] (P Q R : M) :
    SepAlg.star P (SepAlg.star Q R) = SepAlg.star Q (SepAlg.star P R) :=
  star_swap P Q R

/-- Entailment from equality in `SepAlg`. -/
theorem sep_alg_entails_of_eq {M : Type u} [SepAlg M] (lhs rhs : M) (h : lhs = rhs) :
    SepAlg.entails lhs rhs := by
  rw [h]
  exact SepAlg.entails_refl rhs

/-- Partial cancellation in `SepAlg` from direct equality proofs. -/
theorem sep_alg_entails_cancel {M : Type u} [SepAlg M] (lhs rhs C remL remR : M)
    (hL : lhs = SepAlg.star C remL) (hR : rhs = SepAlg.star C remR)
    (hRem : SepAlg.entails remL remR) :
    SepAlg.entails lhs rhs := by
  rw [hL, hR]
  exact SepAlg.star_mono C remL C remR (SepAlg.entails_refl C) hRem

/-- O(1) flattening step for `SepAlg.star (SepAlg.star l r) acc`. -/
theorem sep_alg_flatten_assoc {M : Type u} [SepAlg M] (l r acc rAcc res : M)
    (hr : SepAlg.star r acc = rAcc) (hl : SepAlg.star l rAcc = res) :
    SepAlg.star (SepAlg.star l r) acc = res := by
  rw [SepAlg.star_assoc, hr, hl]

/-- O(1) flattening step when RHS of `star` reduces to `emp`. -/
theorem sep_alg_flatten_emp_r {M : Type u} [SepAlg M] (l r lFlat : M)
    (hr : r = SepAlg.emp) (hl : l = lFlat) :
    SepAlg.star l r = lFlat := by
  rw [hr, SepAlg.star_emp_right, hl]

/-- O(1) flattening step when RHS of `star` reduces to `rFlat`. -/
theorem sep_alg_flatten_l_r {M : Type u} [SepAlg M] (l r rFlat res : M)
    (hr : r = rFlat) (hl : SepAlg.star l rFlat = res) :
    SepAlg.star l r = res := by
  rw [hr, hl]

/-! ### `SymM`-Native Tactic Implementation (`sym_sep_cancel`) -/

section Tactic
open Lean Meta Elab Tactic Sym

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

/-- Pre-applied O(1) proof constructors for direct AC radix-tree normalization. -/
private structure ACCtx where
  u : Level
  M : Expr
  sep : Expr
  addL : Expr
  addR : Expr
  firstR : Expr
  congr : Expr
  congrL : Expr
  congrR : Expr
  eqTrans : Expr
  eqSymm : Expr
  eqRefl : Expr

private def mkACCtx (u : Level) (M sep sepComm sepSwap : Expr) : ACCtx :=
  let eqU := u.succ
  { u, M, sep
    addL := mkApp4 (mkConst ``ac_split_add_l [u]) M sep sepComm sepSwap
    addR := mkApp3 (mkConst ``ac_split_add_r [u]) M sep sepSwap
    firstR := mkApp3 (mkConst ``ac_split_first_r [u]) M sep sepComm
    congr := mkApp2 (mkConst ``ac_congr [u]) M sep
    congrL := mkApp2 (mkConst ``ac_congr_l [u]) M sep
    congrR := mkApp2 (mkConst ``ac_congr_r [u]) M sep
    eqTrans := mkApp (mkConst ``Eq.trans [eqU]) M
    eqSymm := mkApp (mkConst ``Eq.symm [eqU]) M
    eqRefl := mkApp (mkConst ``Eq.refl [eqU]) M }

private def mkTransOpt (ctx : ACCtx) (a b c : Expr) (h1? h2? : Option Expr) : Option Expr :=
  match h1?, h2? with
  | none, none => none
  | some h1, none => some h1
  | none, some h2 => some h2
  | some h1, some h2 => some (mkApp5 ctx.eqTrans a b c h1 h2)

/-- Partition a non-empty right-associated chain by predicate `goRight : Nat → Bool`
    in O(n) direct proof steps (zero kernel WHNF reduction). -/
private partial def partitionChainBy (ctx : ACCtx) (goRight : Nat → Bool)
    (items : Array (Nat × Expr)) (chainExprs : Array Expr) (i : Nat)
    : Array (Nat × Expr) × Option (Expr × Array Expr) × Array (Nat × Expr) × Option (Expr × Array Expr) × Option Expr :=
  let (idx, atom) := items[i]!
  let right := goRight i
  if i + 1 == items.size then
    if right then
      (#[], none, #[(idx, atom)], some (atom, #[atom]), none)
    else
      (#[(idx, atom)], some (atom, #[atom]), #[], none, none)
  else
    let (lItems, lOpt, rItems, rOpt, hRest?) := partitionChainBy ctx goRight items chainExprs (i + 1)
    let restExpr := chainExprs[i + 1]!
    match lOpt, rOpt with
    | some (lE, lChain), some (rE, rChain) =>
      let hRest := hRest?.get!
      if right then
        let newRE := mkApp2 ctx.sep atom rE
        let pf := mkApp5 ctx.addR atom restExpr lE rE hRest
        (lItems, some (lE, lChain), rItems.push (idx, atom), some (newRE, rChain.push newRE), some pf)
      else
        let newLE := mkApp2 ctx.sep atom lE
        let pf := mkApp5 ctx.addL atom restExpr lE rE hRest
        (lItems.push (idx, atom), some (newLE, lChain.push newLE), rItems, some (rE, rChain), some pf)
    | some (lE, lChain), none =>
      if right then
        let pf := mkApp4 ctx.firstR atom restExpr lE (mkApp ctx.eqRefl lE)
        (lItems, some (lE, lChain), #[(idx, atom)], some (atom, #[atom]), some pf)
      else
        let newLE := mkApp2 ctx.sep atom lE
        (lItems.push (idx, atom), some (newLE, lChain.push newLE), #[], none, none)
    | none, some (rE, rChain) =>
      if right then
        let newRE := mkApp2 ctx.sep atom rE
        (#[], none, rItems.push (idx, atom), some (newRE, rChain.push newRE), none)
      else
        let pf := mkApp ctx.eqRefl (mkApp2 ctx.sep atom rE)
        (#[(idx, atom)], some (atom, #[atom]), rItems, some (rE, rChain), some pf)
    | none, none => unreachable!

/-- Normalize a non-empty right-associated chain into a canonical radix binary tree
    in O(n log n) direct proof steps (zero kernel WHNF reduction). -/
private partial def normalizeChain (ctx : ACCtx) (bit maxBit : Nat)
    (items : Array (Nat × Expr)) (chainExprs : Array Expr) : Expr × Option Expr := Id.run do
  if items.size <= 1 || bit > maxBit then
    return (chainExprs[0]!, none)
  let b0 := (items[0]!.1 >>> bit) &&& 1
  let mut allSame := true
  for j in [1:items.size] do
    if ((items[j]!.1 >>> bit) &&& 1) != b0 then
      allSame := false
      break
  if allSame then
    return normalizeChain ctx (bit + 1) maxBit items chainExprs
  let goRight (k : Nat) : Bool := ((items[k]!.1 >>> bit) &&& 1) == 1
  let (lItemsRev, lOpt, rItemsRev, rOpt, hSplit?) := partitionChainBy ctx goRight items chainExprs 0
  let (lE, lChainRev) := lOpt.get!
  let (rE, rChainRev) := rOpt.get!
  let lItems := lItemsRev.reverse
  let lChain := lChainRev.reverse
  let rItems := rItemsRev.reverse
  let rChain := rChainRev.reverse
  let (lCanon, hL?) := normalizeChain ctx (bit + 1) maxBit lItems lChain
  let (rCanon, hR?) := normalizeChain ctx (bit + 1) maxBit rItems rChain
  let canon := mkApp2 ctx.sep lCanon rCanon
  let hCongr? : Option Expr := match hL?, hR? with
    | none, none => none
    | some hL, none => some (mkApp4 ctx.congrL lE lCanon rE hL)
    | none, some hR => some (mkApp4 ctx.congrR lE rE rCanon hR)
    | some hL, some hR => some (mkApp6 ctx.congr lE lCanon rE rCanon hL hR)
  let startE := chainExprs[0]!
  let midE := mkApp2 ctx.sep lE rE
  let hTotal? := mkTransOpt ctx startE midE canon hSplit? hCongr?
  return (canon, hTotal?)

/-- Flatten a right-associated raw `sep` chain into `(items, suffixChainExprs)` in one O(n) pass,
    preserving the exact input sub-expressions for O(1) kernel pointer sharing. -/
private partial def flattenRawSep (sepFn : Expr) (e : Expr)
    (tbl : AtomTable) (items : Array (Nat × Expr)) (chains : Array Expr)
    : AtomTable × Array (Nat × Expr) × Array Expr :=
  if e.isApp && e.getAppNumArgs == 2 && isSameExpr e.getAppFn sepFn then
    let head := e.getArg! 0
    let rest := e.getArg! 1
    let (tbl, idx) := tbl.intern head
    flattenRawSep sepFn rest tbl (items.push (idx, head)) (chains.push e)
  else
    let (tbl, idx) := tbl.intern e
    (tbl, items.push (idx, e), chains.push e)

/-- Check if two item arrays have the exact same multiset of atom indices in O(n log n) native code. -/
private def sameMultiset (a b : Array (Nat × Expr)) : Bool :=
  if a.size != b.size then false
  else
    let sa := (a.map (·.1)).qsort (· < ·)
    let sb := (b.map (·.1)).qsort (· < ·)
    sa == sb

/-- Result of O(n) direct proof-term flattening of an arbitrary `SepAlg` expression. -/
private inductive FlatRes where
  | empty (pf? : Option Expr) -- pf? : e = emp (none means e == emp)
  | chain (items : Array (Nat × Expr)) (chains : Array Expr) (pf? : Option Expr)
  deriving Inhabited
    -- chains[0]! is the right-associated chain; pf? : e = chains[0]!

private def isSepAlgEmp (empExpr e : Expr) : Bool :=
  isSameExpr e empExpr || e.isAppOfArity ``SepAlg.emp 2

private def getSepAlgStar? (starFn e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``SepAlg.star 4 then
    some (e.getArg! 2, e.getArg! 3)
  else if e.isApp && e.getAppNumArgs == 2 && isSameExpr e.getAppFn starFn then
    some (e.getArg! 0, e.getArg! 1)
  else
    none

/-- Flatten an arbitrary `SepAlg` expression into a right-associated non-empty chain (or `emp`)
    in strictly O(n) direct proof steps (zero kernel WHNF reduction). -/
private partial def flattenSepAlg (ctx : ACCtx) (inst empExpr starFn : Expr)
    (e : Expr) (tbl : AtomTable) : AtomTable × FlatRes :=
  let empLeft := mkApp2 (mkConst ``SepAlg.star_emp_left [ctx.u]) ctx.M inst
  let flatAssoc := mkApp2 (mkConst ``sep_alg_flatten_assoc [ctx.u]) ctx.M inst
  let flatEmpR := mkApp2 (mkConst ``sep_alg_flatten_emp_r [ctx.u]) ctx.M inst
  let flatLR := mkApp2 (mkConst ``sep_alg_flatten_l_r [ctx.u]) ctx.M inst
  let rec goAcc (cur : Expr) (accItems : Array (Nat × Expr)) (accChains : Array Expr) (tbl : AtomTable)
      : AtomTable × Array (Nat × Expr) × Array Expr × Option Expr :=
    -- Proves `star cur accChains[0]! = resChains[0]!`
    let accE := accChains[0]!
    if isSepAlgEmp empExpr cur then
      (tbl, accItems, accChains, some (mkApp empLeft accE))
    else if let some (l, r) := getSepAlgStar? starFn cur then
      let (tbl, rItems, rChains, hr?) := goAcc r accItems accChains tbl
      let rAccE := rChains[0]!
      let (tbl, lItems, lChains, hl?) := goAcc l rItems rChains tbl
      let resE := lChains[0]!
      let hr := hr?.getD (mkApp ctx.eqRefl rAccE)
      let hl := hl?.getD (mkApp ctx.eqRefl resE)
      let pf := mkApp7 flatAssoc l r accE rAccE resE hr hl
      (tbl, lItems, lChains, some pf)
    else
      let (tbl, idx) := tbl.intern cur
      let newE := mkApp2 starFn cur accE
      (tbl, #[(idx, cur)] ++ accItems, #[newE] ++ accChains, none)
  let rec go (cur : Expr) (tbl : AtomTable) : AtomTable × FlatRes :=
    if isSepAlgEmp empExpr cur then
      (tbl, .empty none)
    else if let some (l, r) := getSepAlgStar? starFn cur then
      let (tbl, rRes) := go r tbl
      match rRes with
      | .empty hr? =>
        let hr := hr?.getD (mkApp ctx.eqRefl empExpr)
        let (tbl, lRes) := go l tbl
        match lRes with
        | .empty hl? =>
          let hl := hl?.getD (mkApp ctx.eqRefl empExpr)
          (tbl, .empty (some (mkApp5 flatEmpR l r empExpr hr hl)))
        | .chain lItems lChains hl? =>
          let lFlat := lChains[0]!
          let hl := hl?.getD (mkApp ctx.eqRefl lFlat)
          (tbl, .chain lItems lChains (some (mkApp5 flatEmpR l r lFlat hr hl)))
      | .chain rItems rChains hr? =>
        let rFlat := rChains[0]!
        let (tbl, resItems, resChains, hl?) := goAcc l rItems rChains tbl
        let resE := resChains[0]!
        let pf? := match hr?, hl? with
          | none, none => none
          | _, _ =>
            let hr := hr?.getD (mkApp ctx.eqRefl rFlat)
            let hl := hl?.getD (mkApp ctx.eqRefl resE)
            some (mkApp6 flatLR l r rFlat resE hr hl)
        (tbl, .chain resItems resChains pf?)
    else
      let (tbl, idx) := tbl.intern cur
      (tbl, .chain #[(idx, cur)] #[cur] none)
  go e tbl

/-- Append a trailing `emp` to a non-empty right-associated chain `a₁ * (a₂ * ... * aₖ)`
    so it matches `evalList` format `a₁ * (a₂ * ... * (aₖ * emp))`, with direct proof. -/
private partial def appendEmpTail (ctx : ACCtx) (inst empExpr : Expr)
    (items : Array (Nat × Expr)) (chains : Array Expr) (i : Nat) : Expr × Expr :=
  let atom := items[i]!.2
  if i + 1 == items.size then
    let res := mkApp2 ctx.sep atom empExpr
    let pf := mkApp3 ctx.eqSymm res atom (mkApp3 (mkConst ``SepAlg.star_emp_right [ctx.u]) ctx.M inst atom)
    (res, pf)
  else
    let (restRes, hRest) := appendEmpTail ctx inst empExpr items chains (i + 1)
    let res := mkApp2 ctx.sep atom restRes
    let pf := mkApp4 ctx.congrR atom chains[i + 1]! restRes hRest
    (res, pf)

/-- Compute boolean mask marking which elements of `lhsItems` and `rhsItems` belong to the common multiset. -/
private def computeCommonMasks (lhsItems rhsItems : Array (Nat × Expr)) : Array Bool × Array Bool × Bool := Id.run do
  let mut cntL : Std.HashMap Nat Nat := {}
  for (id, _) in lhsItems do
    cntL := cntL.insert id (cntL.getD id 0 + 1)
  let mut cntR : Std.HashMap Nat Nat := {}
  for (id, _) in rhsItems do
    cntR := cntR.insert id (cntR.getD id 0 + 1)
  let mut commonRemL : Std.HashMap Nat Nat := {}
  let mut commonRemR : Std.HashMap Nat Nat := {}
  let mut hasCommon := false
  for (id, cL) in cntL.toList do
    let cR := cntR.getD id 0
    let c := Nat.min cL cR
    if c > 0 then
      hasCommon := true
      commonRemL := commonRemL.insert id c
      commonRemR := commonRemR.insert id c
  let mut maskL : Array Bool := Array.mkEmpty lhsItems.size
  for (id, _) in lhsItems do
    let c := commonRemL.getD id 0
    if c > 0 then
      maskL := maskL.push true
      commonRemL := commonRemL.insert id (c - 1)
    else
      maskL := maskL.push false
  let mut maskR : Array Bool := Array.mkEmpty rhsItems.size
  for (id, _) in rhsItems do
    let c := commonRemR.getD id 0
    if c > 0 then
      maskR := maskR.push true
      commonRemR := commonRemR.insert id (c - 1)
    else
      maskR := maskR.push false
  return (maskL, maskR, hasCommon)

/-- Solve a `SepAlg` equality or entailment goal using `SymM` + direct O(n log n) radix-tree AC proofs. -/
private def solveSepAlgGoal (mvarId : MVarId) (isEq : Bool) (M inst lhs rhs : Expr) : SymM (List MVarId) := do
  let u ← Sym.getLevel M
  let u := u.dec.getD Level.zero
  let empExpr ← Sym.shareCommon (mkApp2 (mkConst ``SepAlg.emp [u]) M inst)
  let starFn ← Sym.shareCommon (mkApp2 (mkConst ``SepAlg.star [u]) M inst)
  let starComm := mkApp2 (mkConst ``SepAlg.star_comm [u]) M inst
  let starSwap := mkApp2 (mkConst ``sep_alg_swap [u]) M inst
  let ctx := mkACCtx u M starFn starComm starSwap
  let (tbl, flatL) := flattenSepAlg ctx inst empExpr starFn lhs {}
  let (tbl, flatR) := flattenSepAlg ctx inst empExpr starFn rhs tbl
  match flatL, flatR with
  | .empty hL?, .empty hR? =>
    let hEq := match hL?, hR? with
      | none, none => mkApp ctx.eqRefl lhs
      | some hL, none => hL
      | none, some hR => mkApp3 ctx.eqSymm rhs empExpr hR
      | some hL, some hR => mkApp5 ctx.eqTrans lhs empExpr rhs hL (mkApp3 ctx.eqSymm rhs empExpr hR)
    let pf :=
      if isEq then hEq
      else mkApp5 (mkConst ``sep_alg_entails_of_eq [u]) M inst lhs rhs hEq
    mvarId.assign pf
    return []
  | .chain lhsItems lhsChains hFlatL?, .chain rhsItems rhsChains hFlatR? =>
    let lhsChainE := lhsChains[0]!
    let rhsChainE := rhsChains[0]!
    if sameMultiset lhsItems rhsItems then
      let maxBit := Nat.log2 (Nat.max 1 tbl.atoms.size) + 1
      let (canonL, hNormL?) := normalizeChain ctx 0 maxBit lhsItems lhsChains
      let (canonR, hNormR?) := normalizeChain ctx 0 maxBit rhsItems rhsChains
      unless canonL == canonR do
        throwError "sym_sep_cancel: internal canonicalization mismatch"
      let hL? := mkTransOpt ctx lhs lhsChainE canonL hFlatL? hNormL?
      let hR? := mkTransOpt ctx rhs rhsChainE canonR hFlatR? hNormR?
      let hEq := match hL?, hR? with
        | none, none => mkApp ctx.eqRefl lhs
        | some hL, none => hL
        | none, some hR => mkApp3 ctx.eqSymm rhs canonR hR
        | some hL, some hR => mkApp5 ctx.eqTrans lhs canonL rhs hL (mkApp3 ctx.eqSymm rhs canonR hR)
      let pf :=
        if isEq then hEq
        else mkApp5 (mkConst ``sep_alg_entails_of_eq [u]) M inst lhs rhs hEq
      mvarId.assign pf
      return []
    else if !isEq then
      let (maskL, maskR, hasCommon) := computeCommonMasks lhsItems rhsItems
      if !hasCommon then
        -- Nothing cancels; leave goal with `emp`-terminated chains
        let (remLE, hTailL) := appendEmpTail ctx inst empExpr lhsItems lhsChains 0
        let (remRE, hTailR) := appendEmpTail ctx inst empExpr rhsItems rhsChains 0
        let hL := (mkTransOpt ctx lhs lhsChainE remLE hFlatL? (some hTailL)).get!
        let hR := (mkTransOpt ctx rhs rhsChainE remRE hFlatR? (some hTailR)).get!
        let remGoalTy := mkApp4 (mkConst ``SepAlg.entails [u]) M inst remLE remRE
        let remMVar ← mkFreshExprSyntheticOpaqueMVar remGoalTy
        -- lhs = emp * remLE, rhs = emp * remRE
        let empL := mkApp3 ctx.eqSymm (mkApp2 starFn empExpr remLE) remLE (mkApp3 (mkConst ``SepAlg.star_emp_left [u]) M inst remLE)
        let empR := mkApp3 ctx.eqSymm (mkApp2 starFn empExpr remRE) remRE (mkApp3 (mkConst ``SepAlg.star_emp_left [u]) M inst remRE)
        let hL' := mkApp5 ctx.eqTrans lhs remLE (mkApp2 starFn empExpr remLE) hL empL
        let hR' := mkApp5 ctx.eqTrans rhs remRE (mkApp2 starFn empExpr remRE) hR empR
        let pf := mkAppN (mkConst ``sep_alg_entails_cancel [u]) #[M, inst, lhs, rhs, empExpr, remLE, remRE, hL', hR', remMVar]
        mvarId.assign pf
        return [remMVar.mvarId!]
      else
        let maxBit := Nat.log2 (Nat.max 1 tbl.atoms.size) + 1
        let splitSide (origE : Expr) (items : Array (Nat × Expr)) (chains : Array Expr) (hFlat? : Option Expr) (mask : Array Bool)
            : Expr × Expr × Expr :=
          -- Returns (canonCommon, remWithEmp, proof : origE = star canonCommon remWithEmp)
          let (cItemsRev, cOpt, rItemsRev, rOpt, hSplit?) :=
            partitionChainBy ctx (fun i => !mask[i]!) items chains 0
          let (cE, cChainRev) := cOpt.get!
          let cItems := cItemsRev.reverse
          let cChains := cChainRev.reverse
          let (cCanon, hNormC?) := normalizeChain ctx 0 maxBit cItems cChains
          match rOpt with
          | none =>
            -- All elements were common; remainder is emp
            let hC? := mkTransOpt ctx origE chains[0]! cCanon hFlat? hNormC?
            let hC := hC?.getD (mkApp ctx.eqRefl cCanon)
            let hEmp := mkApp3 ctx.eqSymm (mkApp2 starFn cCanon empExpr) cCanon
              (mkApp3 (mkConst ``SepAlg.star_emp_right [u]) M inst cCanon)
            (cCanon, empExpr, mkApp5 ctx.eqTrans origE cCanon (mkApp2 starFn cCanon empExpr) hC hEmp)
          | some (rE, rChainRev) =>
            let rItems := rItemsRev.reverse
            let rChains := rChainRev.reverse
            let (remEmp, hTail) := appendEmpTail ctx inst empExpr rItems rChains 0
            let hCongr := match hNormC? with
              | none => mkApp4 ctx.congrR cE rE remEmp hTail
              | some hNC => mkApp6 ctx.congr cE cCanon rE remEmp hNC hTail
            let mid1 := chains[0]!
            let mid2 := mkApp2 starFn cE rE
            let target := mkApp2 starFn cCanon remEmp
            let h12? := mkTransOpt ctx origE mid1 mid2 hFlat? hSplit?
            let hAll := (mkTransOpt ctx origE mid2 target h12? (some hCongr)).get!
            (cCanon, remEmp, hAll)
        let (canonCL, remLE, hL) := splitSide lhs lhsItems lhsChains hFlatL? maskL
        let (canonCR, remRE, hR) := splitSide rhs rhsItems rhsChains hFlatR? maskR
        unless canonCL == canonCR do
          throwError "sym_sep_cancel: internal common canonicalization mismatch"
        let remGoalTy := mkApp4 (mkConst ``SepAlg.entails [u]) M inst remLE remRE
        let remMVar ← mkFreshExprSyntheticOpaqueMVar remGoalTy
        let pf := mkAppN (mkConst ``sep_alg_entails_cancel [u])
          #[M, inst, lhs, rhs, canonCL, remLE, remRE, hL, hR, remMVar]
        mvarId.assign pf
        return [remMVar.mvarId!]
    else
      throwError "sym_sep_cancel: multisets do not match"
  | _, _ =>
    if isEq then
      throwError "sym_sep_cancel: multisets do not match"
    else
      -- One side is empty, one side is non-empty: no common atoms to cancel
      let remGoalTy := mkApp4 (mkConst ``SepAlg.entails [u]) M inst lhs rhs
      let remMVar ← mkFreshExprSyntheticOpaqueMVar remGoalTy
      mvarId.assign remMVar
      return [remMVar.mvarId!]

/-- Solve a raw `(sep, sep_comm, sep_swap)` equality goal on right-associated chains
    using a direct O(n log n) radix-tree AC proof term (zero kernel WHNF reduction). -/
private def solveRawSepGoal (mvarId : MVarId) (M lhs rhs sepComm sepSwap : Expr) : SymM (List MVarId) := do
  let u ← Sym.getLevel M
  let u := u.dec.getD Level.zero
  unless lhs.isApp && lhs.getAppNumArgs == 2 do
    throwError "sym_sep_cancel: expected binary `sep` application on LHS"
  let sepFn := lhs.getAppFn
  let (tbl, lhsItems, lhsChains) := flattenRawSep sepFn lhs {} #[] #[]
  let (tbl, rhsItems, rhsChains) := flattenRawSep sepFn rhs tbl #[] #[]
  if lhsItems.isEmpty || rhsItems.isEmpty then
    throwError "sym_sep_cancel: empty sep chain"
  unless sameMultiset lhsItems rhsItems do
    throwError "sym_sep_cancel: multisets do not match"
  let ctx := mkACCtx u M sepFn sepComm sepSwap
  let maxBit := Nat.log2 (Nat.max 1 tbl.atoms.size) + 1
  let (canonL, hL?) := normalizeChain ctx 0 maxBit lhsItems lhsChains
  let (canonR, hR?) := normalizeChain ctx 0 maxBit rhsItems rhsChains
  unless canonL == canonR do
    throwError "sym_sep_cancel: internal canonicalization mismatch"
  let pf := match hL?, hR? with
    | none, none => mkApp ctx.eqRefl lhs
    | some hL, none => hL
    | none, some hR => mkApp3 ctx.eqSymm rhs canonR hR
    | some hL, some hR => mkApp5 ctx.eqTrans lhs canonL rhs hL (mkApp3 ctx.eqSymm rhs canonR hR)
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
