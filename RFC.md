# RFC: Linear-time `have`-telescope simplification in `Lean.Meta.Sym.Simp.Have` without `toBetaApp`

### Proposal

Add a direct linear-time `have`-telescope simplifier (`simpHaveLinear`) in `Lean.Meta.Sym.Simp.Have` that rewrites deep `have`-telescopes in local context via hoisted equality bindings rather than converting to an $n$-ary beta-application (`toBetaApp` + `simpBetaApp` + `toHave`), eliminating super-linear kernel type-checking overhead on deep sequential `let`/`have` chains.

#### Why `toBetaApp` scales super-linearly in the kernel

`Lean.Meta.Sym.Simp.Have.simpHaveCore` currently converts a `have`-telescope (`have x₁ := v₁; ...; have xₙ := vₙ; b`) into an $n$-ary beta-application `(fun x₁ x₂' ... xₙ' => b') v₁ ... vₙ`, builds a congruence spine (`simpBetaApp`), and converts back (`toHave`). On deep sequential chains where each `vᵢ` depends on earlier bindings and rewrites non-trivially (such as `addr0_let_in` from [`triviajon/mengine`](https://github.com/triviajon/mengine)), kernel type-checking of the $n$-ary beta congruence spine grows super-linearly (`16.5 ms @ n=200 → 43.0 ms @ n=400 → 82.3 ms @ n=600`).

#### Inspiration

- [`triviajon/mengine`](https://github.com/triviajon/mengine) (POPL 2027) benchmarks rewriting inside nested `let`-telescopes (`addr0_let_in`, `rewrite_nm`), showing that preserving `let`-sharing without unfolding or flattening into large congruence spines is critical for linear proof-checking time.
- Lean 4's own `tests/elab_bench/sym_let_to_have_{chain,nested,closed_body}.lean` and Kraken-style symbolic execution generate deep 500–3,000-binding `let`/`have` telescopes.

#### Design

Walk the `have`-telescope once in local context and emit a single hoisted `have`-DAG proof term (`have x₁ := v₁; have y₁ := v₁'; have h₁ : x₁ = y₁ := hv₁; ...; h_body`):

1. Maintain an `FVarIdMap (Expr × Expr)` mapping each simplified binding `xᵢ ↦ (yᵢ, hᵢ : xᵢ = yᵢ)`.
2. For each binding `val`, substitute prior `xⱼ → yⱼ` via `hⱼ` (`substHaveVars`) and apply `Simp.simp`, producing `hvᵢ : vᵢ = vᵢ'` in $O(|v_i|)$ proof nodes.
3. Abstract back once over the local `have` bindings with `mkLetFVars (generalizeNondepLet := false)`. Every step has $O(1)$ type-term overhead instead of carrying an $O(n - i)$ partial-application function type, so both proof size and kernel checking time are strictly $O(n)$.

#### Core Integration Diff

- Lean 4 core prototype branch (1 commit ahead of `leanprover/lean4:master`): [`0xalpharush/lean4@rfc/sym-linear-let-telescope`](https://github.com/leanprover/lean4/compare/master...0xalpharush:lean4:rfc/sym-linear-let-telescope) (`src/Lean/Meta/Sym/Simp/Have.lean`)

#### Benchmarks (Lean 4.37.1, Linux x86-64, `addr0_let_in`)

![Lean 4.37 SymM vs C++ MEngine & Stock Lean 4.37](benchmarks/mengine_vs_lean_sym.png)

| Bindings `n` | `Sym.letToHave` + `toBetaApp` (kernel) | Direct `have`-telescope hoisting (kernel) | Kernel Speedup |
|---:|---:|---:|---:|
| `100` | — | **2.2 ms** | — |
| `200` | 16.5 ms | **5.9 ms** | **2.8×** |
| `400` | 43.0 ms | **8.9 ms** | **4.8×** |
| `600` | 82.3 ms | **16.6 ms** | **5.0×** |

At `n = 600`, total in-process time (tactic + kernel) drops from `113.6 ms → 69.6 ms`, outperforming C++ `mengine` (`94.9 ms`) and stock Lean `repeat rw` (`306.8 ms`) on the same machine.

#### One-line Reproduce (Lean 4.37.1)

```bash
git clone --depth 1 -b rfc/sym-linear-let-telescope https://github.com/0xalpharush/lean-sym-dag.git && cd lean-sym-dag && lake build
```

### Impact

Add :+1: to [issues you consider important](https://github.com/leanprover/lean4/issues?q=is%3Aissue+is%3Aopen+sort%3Areactions-%2B1-desc). If others benefit from the changes in this proposal being added, please ask them to add :+1: to it.
