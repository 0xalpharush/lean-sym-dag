# RFC: Linear-Time `have`-Telescope Simplification (`rfc/sym-linear-let-telescope`)

Standalone Lean 4.37.1 benchmark and tactic branch for **RFC #2**: direct linear-time `let`/`have`-telescope hoisting in `Lean.Meta.Sym.Simp.Have` without `toBetaApp`.

- **Full RFC draft:** [`RFC.md`](RFC.md)
- **Lean 4 core integration diff:** [`0xalpharush/lean4@rfc/sym-linear-let-telescope`](https://github.com/leanprover/lean4/compare/master...0xalpharush:lean4:rfc/sym-linear-let-telescope) (`src/Lean/Meta/Sym/Simp/Have.lean`)
- **Tactic implementation:** [`SymDag/DagRewrite.lean`](SymDag/DagRewrite.lean) (`sym_dag_rw`)
- **Benchmark suite & plots:** [`tools/bench_mengine.py`](tools/bench_mengine.py), [`benchmarks/mengine_vs_lean_sym.png`](benchmarks/mengine_vs_lean_sym.png)

![Lean 4.37 SymM vs C++ MEngine & Stock Lean 4.37](benchmarks/mengine_vs_lean_sym.png)

## Reproduce

```bash
lake build
```
