# RFC: Replace O(n²) kernel insertion sort in `Lean.Meta.AC` with an O(n log n) direct radix-tree proof builder

### Proposal

Replace the kernel WHNF insertion-sort reflection in `Init.Data.AC` / `Lean.Meta.AC.rewriteUnnormalizedRefl` with a direct $O(n \log n)$ binary radix-tree proof-term builder (or switch to it above a small size threshold), eliminating super-quadratic kernel type-checking blowups on large associative-commutative goals.

#### Why current `Init.Data.AC` blows up

`Init.Data.AC.norm` normalizes AC expressions by reflection using `Init.Data.AC.insert` / `Init.Data.AC.sort` — an $O(n^2)$ insertion sort executed inside the kernel's WHNF reducer via `Context.eq_of_norm ... rfl`. On reversed or heavily permuted chains of $n$ atoms, tactic execution is fast (~24 ms at $n = 500$), but kernel type checking spends tens of seconds reducing $\binom{n}{2}$ `insert` steps and `List`/`Nat` operations in WHNF.

#### Inspiration

This bottleneck shows up directly in large separation-logic and symbolic-execution proofs:
- [`AeneasVerif/kraken`](https://github.com/AeneasVerif/kraken/blob/main/Kraken/SeparationTactics.lean) calls `Lean.Meta.AC.rewriteUnnormalizedRefl` to cancel `Std.ExtHashMap.sep` (`⋆`) frames in assembly verification.
- [`triviajon/mengine`](https://github.com/triviajon/mengine) (POPL 2027) benchmarks separation-logic cancellation up to $n = 500$ atoms, where both naive `rw`-based cancellers and reflective WHNF sorting hit quadratic/super-quadratic scaling.

#### Design

Instead of sorting inside kernel WHNF, do atom matching in `MetaM` and emit a direct $O(n \log n)$ proof term that requires **zero kernel WHNF reduction** (standard axioms `{propext, Classical.choice, Quot.sound}` only, no `native_decide`):

1. **ID assignment in `MetaM` ($O(n)$):** Assign each distinct atom an integer ID `0 .. k-1` (via `Sym.shareCommon` / `ExprPtr` pointer equality). Every ID fits in $\lceil \log_2 k \rceil$ bits.
2. **Binary radix partitioning into a shared canonical tree $T$:** Partition both `lhs` and `rhs` bit-by-bit (bit 0 splits even/odd IDs, bit 1 splits the next bit, …, down to singletons). Because `lhs` and `rhs` have the same multiset of IDs, both reduce to the exact same canonical binary tree $T$, and `Eq.trans hL hR.symm` closes the goal.
3. **One lemma per atom per bit level ($O(n \log n)$ proof nodes):** Each partition step uses three constant-size lemmas derived from `Std.Associative` + `Std.Commutative`:
   - `ac_split_add_l : A = L ⋆ R → x ⋆ A = (x ⋆ L) ⋆ R` (bit $b = 0$)
   - `ac_split_add_r : A = L ⋆ R → x ⋆ A = L ⋆ (x ⋆ R)` (bit $b = 1$)
   - `ac_congr : L = L' → R = R' → L ⋆ R = L' ⋆ R'`

Because Lean's kernel only typechecks $n \log_2 n$ direct `App` nodes without reducing any recursive functions, kernel checking scales as $O(n \log n)$.

#### Core Integration Diff

- Lean 4 core prototype branch (1 commit ahead of `leanprover/lean4:master`): [`0xalpharush/lean4@rfc/radix-ac-proof-builder`](https://github.com/leanprover/lean4/compare/master...0xalpharush:lean4:rfc/radix-ac-proof-builder) (`src/Init/Data/AC.lean` + `src/Lean/Meta/Tactic/AC/Main.lean`)

#### Benchmarks (Lean 4.37.1, Linux x86-64, `set_option profiler true`)

![Lean 4.37 Kernel Type-Checking Time on AC / Separation-Logic Frames](benchmarks/ac_kernel_scaling.png)

Reversed $n$-atom AC chains (`P₀ ⋆ (P₁ ⋆ ... Pₙ₋₁) = Pₙ₋₁ ⋆ (... P₀)`):

| `n` | Current `Lean.Meta.AC` *(WHNF insertion sort)* | Alternative: Kronecker GMP reflection *(`∑ B^i` via `Nat.pow`)* | Proposed: Direct Radix-Tree Proof Term | Kernel Speedup vs Current |
|---:|---:|---:|---:|---:|
| `100` | 3.7 ms tac / **705 ms** kernel | 47.8 ms kernel | 14.8 ms tac / **4.9 ms** kernel | **145×** |
| `200` | 7.5 ms tac / **3,370 ms** kernel | 117 ms kernel | 15.3 ms tac / **11.9 ms** kernel | **283×** |
| `500` | 24.1 ms tac / **28,700 ms (28.7 s)** kernel | 376 ms kernel | 22.7 ms tac / **35.5–48 ms** kernel | **600×–800×** |
| `1000` | *(>100 s)* | 1,110 ms kernel | 32.9 ms tac / **118 ms** kernel | **9.4× faster than GMP** |

#### Alternatives Considered

- **Kronecker single-GMP `Nat` reflection** (inspired by `Init.Grind.Ring.Kronecker`, encoding a multiset as $\sum_i B^{\text{id}_i}$ via `Nat.pow` and checking equality by `rfl` over a balanced lookup tree): 76× faster than current `Init.Data.AC` at $n = 500$ with $O(n)$ proof size, **but** still ~9–10× slower than direct radix-tree proof terms (`376 ms` vs `35–48 ms` at $n = 500$; `1.11 s` vs `118 ms` at $n = 1000$) because of $O(n \log n)$-bit GMP additions and WHNF traversal of `bagHash`/`eval`.
- **Mergesort in kernel WHNF** (`msort` over `AtomTree`): ~65× faster than insertion sort (`440.7 ms` at $n = 500$), but still ~10× slower than direct radix-tree proof terms due to WHNF reduction overhead.

#### One-line Reproduce (Lean 4.37.1)

```bash
git clone --depth 1 -b rfc/radix-ac-proof-builder https://github.com/0xalpharush/lean-sym-dag.git && cd lean-sym-dag && lake build && python3 tools/repro_ac_bench.py 100 200 500
```

### Impact

Add :+1: to [issues you consider important](https://github.com/leanprover/lean4/issues?q=is%3Aissue+is%3Aopen+sort%3Areactions-%2B1-desc). If others benefit from the changes in this proposal being added, please ask them to add :+1: to it.
