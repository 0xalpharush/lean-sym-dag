# RFC: O(n log n) Direct Radix-Tree AC Proof Builder (`rfc/radix-ac-proof-builder`)

Standalone Lean 4.37.1 benchmark and tactic branch for **RFC #1**: replacing the $O(n^2)$ kernel WHNF insertion sort in `Init.Data.AC` / `Lean.Meta.AC` with a direct $O(n \log n)$ radix-tree proof-term builder.

- **Full RFC draft:** [`RFC.md`](RFC.md)
- **Lean 4 core integration diff:** [`0xalpharush/lean4@rfc/radix-ac-proof-builder`](https://github.com/leanprover/lean4/compare/master...0xalpharush:lean4:rfc/radix-ac-proof-builder) (`src/Init/Data/AC.lean`, `src/Lean/Meta/Tactic/AC/Main.lean`)
- **Tactic implementation:** [`SymDag/SepCancel.lean`](SymDag/SepCancel.lean) (`sym_sep_cancel`)
- **One-line benchmark reproducer:** [`tools/repro_ac_bench.py`](tools/repro_ac_bench.py)

![Lean 4.37 Kernel Type-Checking Time on AC / Separation-Logic Frames](benchmarks/ac_kernel_scaling.png)

## Reproduce

```bash
lake build && python3 tools/repro_ac_bench.py 100 200 500
```
