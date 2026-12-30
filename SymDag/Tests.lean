import SymDag.DagRewrite
import SymDag.SepCancel

namespace SymDag.Tests

/-! ## 1. `rewrite_fa` tests -/
section RewriteFa
theorem test_rewrite_fa_5 (T : Type) (f : T → T) (a : T) (eq_fa_a : ∀ x : T, f x = x) :
    f (f (f (f (f a)))) = a := by
  sym_dag_rw [eq_fa_a]

theorem test_rewrite_fa_20 (T : Type) (f : T → T) (a : T) (eq_fa_a : ∀ x : T, f x = x) :
    f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f a))))))))))))))))))) = a := by
  sym_dag_rw [eq_fa_a]
end RewriteFa

/-! ## 2. `repeat_mod` tests -/
section RepeatMod
theorem test_repeat_mod_5 (T : Type) (b p : T) (myMod : T → T → T)
    (mod_mod : ∀ a n : T, myMod (myMod a n) n = myMod a n) :
    myMod (myMod (myMod (myMod (myMod b p) p) p) p) p = myMod b p := by
  sym_dag_rw [mod_mod]
end RepeatMod

/-! ## 3. `addr0_let_in` tests (existential and equality forms) -/
section Addr0LetIn
theorem test_addr0_let_in_exists (T : Type) (add : T → T → T) (O v0 : T)
    (add_r_O : ∀ n : T, add n O = n) :
    ∃ v', (
      let v1 := add (add v0 v0) O
      let v2 := add (add v1 v1) O
      let v3 := add (add v2 v2) O
      let v4 := add (add v3 v3) O
      add (add v4 v4) O
    ) = v' := by
  sym_dag_rw [add_r_O]
  exact ⟨_, rfl⟩

theorem test_addr0_let_in_eq (T : Type) (add : T → T → T) (O v0 : T)
    (add_r_O : ∀ n : T, add n O = n) :
    (
      let v1 := add (add v0 v0) O
      let v2 := add (add v1 v1) O
      let v3 := add (add v2 v2) O
      add (add v3 v3) O
    ) = (
      let w1 := add v0 v0
      let w2 := add w1 w1
      let w3 := add w2 w2
      add w3 w3
    ) := by
  sym_dag_rw [add_r_O]
end Addr0LetIn

/-! ## 4. `rewrite_nm` tests (cascading let-DAG with n-ary f) -/
section RewriteNM
theorem test_rewrite_nm_3_6 (T : Type) (x0 : T) (f3 : T → T → T → T)
    (f3_x0 : f3 x0 x0 x0 = x0) :
    let x1 := f3 x0 x0 x0
    let x2 := f3 x1 x1 x1
    let x3 := f3 x2 x2 x2
    let x4 := f3 x3 x3 x3
    let x5 := f3 x4 x4 x4
    let x6 := f3 x5 x5 x5
    x6 = x0 := by
  sym_dag_rw [f3_x0]
end RewriteNM

/-! ## 5. `separation_logic` tests (`SepAlg` and raw `sep_comm`/`sep_swap`) -/
section SepLogic
theorem test_sep_alg_eq_rev {M : Type} [SepAlg M] (P1 P2 P3 P4 P5 P6 : M) :
    SepAlg.star P1 (SepAlg.star P2 (SepAlg.star P3 (SepAlg.star P4 (SepAlg.star P5 P6)))) =
    SepAlg.star P6 (SepAlg.star P5 (SepAlg.star P4 (SepAlg.star P3 (SepAlg.star P2 P1)))) := by
  sym_sep_cancel

theorem test_sep_alg_entails_full {M : Type} [SepAlg M] (P1 P2 P3 P4 : M) :
    SepAlg.entails
      (SepAlg.star (SepAlg.star P1 P2) (SepAlg.star SepAlg.emp (SepAlg.star P3 P4)))
      (SepAlg.star P4 (SepAlg.star P1 (SepAlg.star P3 (SepAlg.star P2 SepAlg.emp)))) := by
  sym_sep_cancel

theorem test_sep_alg_entails_partial {M : Type} [SepAlg M] (P1 P2 P3 P5 : M)
    (h : SepAlg.entails (SepAlg.star P2 SepAlg.emp) (SepAlg.star P5 SepAlg.emp)) :
    SepAlg.entails
      (SepAlg.star P1 (SepAlg.star P2 P3))
      (SepAlg.star P3 (SepAlg.star P5 P1)) := by
  sym_sep_cancel
  exact h
end SepLogic

section RawSep
theorem test_raw_sep_rev_6 (M : Type) (sep : M → M → M)
    (sep_comm : ∀ P Q : M, sep P Q = sep Q P)
    (sep_swap : ∀ P Q R : M, sep P (sep Q R) = sep Q (sep P R))
    (P1 P2 P3 P4 P5 P6 : M) :
    sep P1 (sep P2 (sep P3 (sep P4 (sep P5 P6)))) =
    sep P6 (sep P5 (sep P4 (sep P3 (sep P2 P1)))) := by
  sym_sep_cancel [sep_comm, sep_swap]
end RawSep

end SymDag.Tests
