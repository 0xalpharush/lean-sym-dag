import SymDag.DagRewrite

namespace SymDag.Tests
axiom nat : Type
axiom f : nat → nat
axiom a : nat
axiom eq_fa_a : f a = a

theorem test_rewrite_fa : f (f (f (f a))) = a := by
  sym_dag_rw [eq_fa_a]

axiom add : nat → nat → nat
axiom O : nat
axiom add_r_O : ∀ x, add x O = x

theorem test_addr0_let_in :
    ∃ v', (
      let v1 := add a O
      let v2 := add (add v1 v1) O
      let v3 := add (add v2 v2) O
      add (add v3 v3) O
    ) = v' := by
  sym_dag_rw [add_r_O]
  exact ⟨_, rfl⟩
end SymDag.Tests
