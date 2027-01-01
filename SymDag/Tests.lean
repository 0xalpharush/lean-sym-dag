import SymDag.SepCancel

namespace SymDag.Tests
axiom M : Type
axiom sep : M → M → M
axiom sep_comm : ∀ P Q : M, sep P Q = sep Q P
axiom sep_swap : ∀ P Q R : M, sep P (sep Q R) = sep Q (sep P R)
axiom P0 : M
axiom P1 : M
axiom P2 : M
axiom P3 : M

theorem raw_reverse_4 :
    sep P0 (sep P1 (sep P2 P3)) = sep P3 (sep P2 (sep P1 P0)) := by
  sym_sep_cancel [sep_comm, sep_swap]
end SymDag.Tests
