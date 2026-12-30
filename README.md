# lean-sym-dag

`SymM`-native DAG-preserving rewriting (`sym_dag_rw`) and linear-pass reflective separation-logic cancellation (`sym_sep_cancel`) for Lean 4.37.1 (zero Mathlib, `-DautoImplicit=false`), benchmarked apples-to-apples against [`triviajon/mengine`](https://github.com/triviajon/mengine) and stock Lean 4.37.1 on all 6 POPL'27 benchmarks.

## Architecture

- **`SymDag/DagRewrite.lean` (`sym_dag_rw [h1, ...]`)**:
  1. Maximally shares the goal and local context via `Sym.preprocessMVar` / `Sym.shareCommon`.
  2. Performs top-down + bottom-up rewriting memoized by `ExprPtr` (pointer identity) so shared DAG subterms are rewritten at most once.
  3. For Prop-level `let`-telescopes (e.g., `rewrite_nm`), peels `let x := v; body` without unfolding `x`, rewrites `v → v'`, and emits hoisted `have hx : x = v' := hv` bindings so every reference to `x` in `body` rewrites in O(1) via `hx` — keeping both proof term size and kernel checking time **O(m · n)** instead of **O(n^m)**.
  4. For term-level `let`-telescopes (e.g., `addr0_let_in`), walks the `let`-telescope directly in local context and emits a strictly linear `let xᵢ := vᵢ; let yᵢ := vᵢ'; have hᵢ : xᵢ = yᵢ := hvᵢ; ...` proof term without `toBetaApp` n-ary beta congruence, keeping both tactic and kernel checking time strictly O(n).
- **`SymDag/SepCancel.lean` (`SepAlg`, `sym_sep_cancel`)**:
  1. Defines `SepAlg` (`emp`, `star`, `entails`, `star_comm`, `star_assoc`, `star_emp_left`, `star_emp_right`, `entails_refl`, `star_mono`).
  2. Derives `ac_assoc` from `sep_comm` + `sep_swap` alone and provides O(1) AC partition/congruence lemmas (`ac_split_add_l`, `ac_split_add_r`, `ac_split_first_r`, `ac_congr`, `sep_alg_flatten_*`) plus the pure-Lean reflective theorems — all with zero `sorry`, zero `native_decide`, and strictly standard axioms `{propext, Classical.choice, Quot.sound}`.
  3. Interns predicates by `ExprPtr` in one O(n) pass and emits a direct O(n log n) radix-tree AC proof term with **zero kernel WHNF reduction**, avoiding both O(n²) `sep_swap` chains and O(n log n) kernel `msort`/`AtomTree` reduction.
- **`SymDag/Tests.lean`**: Unit tests covering all 5 tactic benchmark patterns (`rewrite_fa`, `repeat_mod`, `addr0_let_in` in existential and equality forms, `rewrite_nm`, `SepAlg` equality/entailment/partial cancellation, and raw `sep_comm`/`sep_swap` reversal).

## Apples-to-Apples Benchmark Results (Same Machine, 15s Timeout)

![MEngine vs Lean 4.37 Stock vs Lean 4.37 SymM](benchmarks/mengine_vs_lean_sym.png)

| Benchmark | Max Size | MEngine (C++) | Lean 4.37 Stock | Lean 4.37 SymM (Total Wall) | Lean 4.37 SymM (Tactic + Kernel) |
|---|---:|---:|---:|---:|---:|
| `rewrite_fa` | `n = 1500` | 53.7 ms | 752.2 ms | 507.9 ms | **22.6 ms** (17.4 + 5.2) |
| `repeat_mod` | `n = 1000` | 73.4 ms | 232.2 ms | 459.7 ms | **25.1 ms** (18.6 + 6.5) |
| `addr0_let_in` | `n = 600` | 94.9 ms | 306.8 ms | 581.1 ms | **69.6 ms** (53.0 + 16.6) |
| `rewrite_nm` | `m = 8, n = 100` (`100^8` tree) | 37.6 ms | 150.0 ms | 427.4 ms | **34.7 ms** (23.9 + 10.8) |
| `separation_logic` | `n = 500` | 13,734.7 ms | 14,803.8 ms | **616.6 ms** | **42.5 ms** (19.4 + 23.1) |
| `symbolic_execution` | `n = 200` | 736.2 ms | **TIMEOUT** (>15s @ `n=100`) | **662.6 ms** | **70.6 ms** (37.4 + 33.2) |

### Kernel Optimization Before / After

| Bottleneck | Before (Kernel) | After (Kernel) | Kernel Speedup | Before → After (Tactic + Kernel) |
|---|---:|---:|---:|---:|
| `addr0_let_in` (`n = 600`) | 82.3 ms (`toBetaApp`) | **16.6 ms** (direct `let`/`have` hoisting) | **5.0×** | 113.6 ms → **69.6 ms** |
| `separation_logic` (`n = 500`) | 440.7 ms (kernel `msort` WHNF) | **23.1 ms** (direct O(n log n) radix-tree AC) | **19.1×** | 451.3 ms → **42.5 ms** |

## Lean 4.37 Kernel Findings

1. **Olean startup dominates small/medium CLI wall time (~350 ms)**: Across `rewrite_fa`, `repeat_mod`, `addr0_let_in`, and `rewrite_nm`, importing `Lean.Meta.Sym` / `SymDag` adds a fixed ~350 ms process startup cost. In-process (amortized inside a Lean file or `lean-beam` server), `SymM` beats C++ `mengine` on **all 6 benchmarks** (1.1×–323× faster).
2. **Strictly linear kernel checking on hoisted `let`/`have`-DAGs**: Replacing `Sym.letToHave` + `toBetaApp` with direct `let xᵢ := vᵢ; let yᵢ := vᵢ'; have hᵢ : xᵢ = yᵢ := hvᵢ; ...` hoisting cut `addr0_let_in` (`n=600`) kernel time from **82.3 ms → 16.6 ms** (2.2 ms @ 100 → 5.9 ms @ 200 → 8.9 ms @ 400 → 16.6 ms @ 600), matching the single-digit/low-teens kernel times of `rewrite_fa` (5.2 ms), `repeat_mod` (6.5 ms), and `rewrite_nm` (10.8 ms).
3. **Zero-WHNF direct radix-tree AC proofs for `sym_sep_cancel`**: Deriving `ac_assoc` from `sep_comm` + `sep_swap` and emitting a direct O(n log n) radix-partition proof term cut `separation_logic` (`n=500`) kernel time from **440.7 ms → 23.1 ms** (**19.1× kernel speedup**, **323× faster** in-process and **22.3× faster** end-to-end CLI wall than `mengine`'s 13.7 s), with zero `native_decide` and strictly standard axioms.

## Kraken / `Lean.Meta.AC` Kernel Scaling (688× Faster Kernel)

Google/INRIA/Lean FRO's [`AeneasVerif/kraken`](https://github.com/AeneasVerif/kraken/blob/main/Kraken/SeparationTactics.lean) cancels `Std.ExtHashMap.sep` (`⋆`) separation-logic frames via Lean 4's built-in `Lean.Meta.AC.rewriteUnnormalizedRefl`, which executes an $O(n^2)$ insertion sort (`Init.Data.AC.sort`) inside the kernel WHNF reducer.

![Lean 4.37 Kernel Type-Checking Time on AC / Separation-Logic Frames](benchmarks/ac_kernel_scaling.png)

| Atoms `n` | `Lean.Meta.AC` *(Kraken / `ac_rfl` — WHNF insertion sort)* | Kronecker Single-GMP *(`∑ B^i` via `Nat.pow`)* | Direct Radix-Tree (`sym_sep_cancel`) | Kernel Speedup vs `Lean.Meta.AC` |
|---:|---:|---:|---:|---:|
| `100` | 3.7 ms tac / **705 ms** kernel | 47.8 ms kernel | 14.8 ms tac / **4.9 ms** kernel | **145×** |
| `200` | 7.5 ms tac / **3,370 ms** kernel | 117 ms kernel | 15.3 ms tac / **11.9 ms** kernel | **283×** |
| `500` | 24.1 ms tac / **28,700 ms (28.7 s)** kernel | 376 ms kernel | 22.7 ms tac / **35.5–48 ms** kernel | **600×–800×** |
| `1000` | *(>100 s)* | 1,110 ms (1.11 s) kernel | 32.9 ms tac / **118 ms** kernel | **9.4× faster than GMP** |

### One-line Reproduce

```bash
python3 tools/repro_ac_bench.py 100 200 500
```

## Verification

```bash
python3 -I -B tools/verify.py all
```
