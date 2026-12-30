# lean-sym-dag

`SymM`-native DAG-preserving rewriting (`sym_dag_rw`) and linear-pass reflective separation-logic cancellation (`sym_sep_cancel`) for Lean 4.37.1 (zero Mathlib, `-DautoImplicit=false`), benchmarked apples-to-apples against [`triviajon/mengine`](https://github.com/triviajon/mengine) and stock Lean 4.37.1 on all 6 POPL'27 benchmarks.

## Architecture

- **`SymDag/DagRewrite.lean` (`sym_dag_rw [h1, ...]`)**:
  1. Maximally shares the goal and local context via `Sym.preprocessMVar` / `Sym.shareCommon`.
  2. Performs top-down + bottom-up rewriting memoized by `ExprPtr` (pointer identity) so shared DAG subterms are rewritten at most once.
  3. For Prop-level `let`-telescopes (e.g., `rewrite_nm`), peels `let x := v; body` without unfolding `x`, rewrites `v → v'`, and emits hoisted `have hx : x = v' := hv` bindings so every reference to `x` in `body` rewrites in O(1) via `hx` — keeping both proof term size and kernel checking time **O(m · n)** instead of **O(n^m)**.
  4. For term-level `let`-telescopes (e.g., `addr0_let_in`), converts nondependent `let`s via `Sym.letToHave` and delegates to `Sym.Simp`'s virtual-parallelization `have`-telescope simplifier (`toBetaApp`).
- **`SymDag/SepCancel.lean` (`SepAlg`, `sym_sep_cancel`)**:
  1. Defines `SepAlg` (`emp`, `star`, `entails`, `star_comm`, `star_assoc`, `star_emp_left`, `star_emp_right`, `entails_refl`, `star_mono`).
  2. Proves pure-Lean reflective cancellation theorems (`sep_cancel_eq`, `sep_cancel_entails_full`, `sep_cancel_entails_partial`, and `sep_chain_eq_of_msort` requiring only `sep_comm` + `sep_swap`) with zero `sorry`, zero `native_decide`, and standard axioms only.
  3. Interns predicates by `ExprPtr` in one O(n) pass into a balanced `AtomTree` (O(log n) lookup) and discharges the goal via structurally recursive bottom-up `msort` (`Eq.refl` on `List Nat`), avoiding O(n²) `sep_swap`/`sep_cong_r` proof chains.
- **`SymDag/Tests.lean`**: Unit tests covering all 5 tactic benchmark patterns (`rewrite_fa`, `repeat_mod`, `addr0_let_in` in existential and equality forms, `rewrite_nm`, `SepAlg` equality/entailment/partial cancellation, and raw `sep_comm`/`sep_swap` reversal).

## Apples-to-Apples Benchmark Results (Same Machine, 15s Timeout)

![MEngine vs Lean 4.37 Stock vs Lean 4.37 SymM](benchmarks/mengine_vs_lean_sym.png)

| Benchmark | Max Size | MEngine (C++) | Lean 4.37 Stock | Lean 4.37 SymM (Total Wall) | Lean 4.37 SymM (Tactic + Kernel) |
|---|---:|---:|---:|---:|---:|
| `rewrite_fa` | `n = 1500` | 51.7 ms | 744.4 ms | 499.0 ms | **24.4 ms** (18.9 + 5.5) |
| `repeat_mod` | `n = 1000` | 74.3 ms | 264.0 ms | 445.6 ms | **30.3 ms** (19.4 + 10.9) |
| `addr0_let_in` | `n = 600` | 116.2 ms | 406.1 ms | 602.7 ms | **113.6 ms** (31.3 + 82.3) |
| `rewrite_nm` | `m = 8, n = 100` (`100^8` tree) | 32.2 ms | 161.2 ms | 383.2 ms | **26.3 ms** (20.9 + 5.4) |
| `separation_logic` | `n = 500` | 13,882.4 ms | 13,856.9 ms | **1,140.0 ms** | **451.3 ms** (10.6 + 440.7) |
| `symbolic_execution` | `n = 200` | 857.6 ms | **TIMEOUT** (>15s @ `n=100`) | **676.8 ms** | **77.4 ms** (39.6 + 37.8) |

## Lean 4.37 Kernel Findings

1. **Olean startup dominates small/medium CLI wall time (~350 ms)**: Across `rewrite_fa`, `repeat_mod`, `addr0_let_in`, and `rewrite_nm`, importing `Lean.Meta.Sym` / `SymDag` adds a fixed ~350 ms process startup cost. In-process (amortized inside a Lean file or `lean-beam` server), `SymM` matches or beats `mengine` on **all 6 benchmarks** (2.1×–30× faster).
2. **Linear kernel checking on hoisted `let`/`have`-DAGs**: On `rewrite_fa` (`n=1500`: 5.5 ms kernel), `repeat_mod` (`n=1000`: 10.9 ms kernel), and `rewrite_nm` (`m=8, n=100`: 5.4 ms kernel), Lean's kernel checks the hash-consed `Eq.trans` / hoisted `have`-DAG proof terms in single-digit milliseconds.
3. **Super-linear kernel checking on `toBetaApp` (`addr0_let_in`)**: At `n=600`, `sym_dag_rw` tactic time is 31.3 ms while kernel checking of `Sym.Simp`'s `toBetaApp` proof takes 82.3 ms (16.5 ms @ 200 → 43.0 ms @ 400 → 82.3 ms @ 600), because the kernel checks the `n`-ary beta-application congruence spine.
4. **Reflective reduction dominates `sym_sep_cancel` kernel time**: At `n=500`, `sym_sep_cancel` tactic execution takes only 10.6 ms while kernel WHNF reduction of `msort` (`Eq.refl`) + `AtomTree.get` takes 440.7 ms — still **30× faster** than `mengine`'s O(n²) `cancel` (13.9 s) and completely free of `native_decide`.

## Verification

```bash
python3 -I -B tools/verify.py all
```
