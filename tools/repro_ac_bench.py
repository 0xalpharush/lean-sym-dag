#!/usr/bin/env python3
"""One-line reproducible benchmark: Init.Data.AC vs Kronecker GMP vs Radix-Tree AC (sym_sep_cancel)."""
import os, re, subprocess, sys, tempfile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SIZES = [int(x) for x in sys.argv[1:]] if len(sys.argv) > 1 else [100, 200, 500]

def chain(ps):
    s = ps[-1]
    for p in reversed(ps[:-1]):
        s = f"sep {p} ({s})"
    return s

def run_prof(code):
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(code)
        path = f.name
    try:
        p = subprocess.run(["lake", "env", "lean", path], cwd=REPO, capture_output=True, text=True, timeout=120)
        out = p.stdout + "\n" + p.stderr
        tac = re.findall(r"tactic execution\s+([0-9.]+(?:ms|s))", out)
        kern = re.findall(r"type checking\s+([0-9.]+(?:ms|s))", out)
        return p.returncode, (tac[0] if tac else "-"), (kern[0] if kern else "-")
    finally:
        os.unlink(path)

print(f"{'n':>4} | {'Lean.Meta.AC (tac / kern)':>26} | {'sym_sep_cancel (tac / kern)':>28}")
print("-" * 66)
for n in SIZES:
    preds = [f"P{i}" for i in range(n)]
    axioms = "\n".join(f"axiom {p} : M" for p in preds)
    lhs, rhs = chain(preds), chain(preds[::-1])

    code_ac = f"""import Lean
open Lean Elab Tactic Meta
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
axiom M : Type
axiom sep : M → M → M
axiom sep_comm : ∀ P Q : M, sep P Q = sep Q P
axiom sep_assoc : ∀ P Q R : M, sep (sep P Q) R = sep P (sep Q R)
instance : Std.Associative sep := ⟨sep_assoc⟩
instance : Std.Commutative sep := ⟨sep_comm⟩
elab "ac_only" : tactic => do Lean.Meta.AC.rewriteUnnormalizedRefl (← getMainGoal)
{axioms}
set_option profiler true in
theorem bench : {lhs} = {rhs} := by ac_only
"""
    code_rad = f"""import SymDag.SepCancel
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
axiom M : Type
axiom sep : M → M → M
axiom sep_comm : ∀ P Q : M, sep P Q = sep Q P
axiom sep_swap : ∀ P Q R : M, sep P (sep Q R) = sep Q (sep P R)
{axioms}
set_option profiler true in
theorem bench : {lhs} = {rhs} := by sym_sep_cancel [sep_comm, sep_swap]
"""
    _, at, ak = run_prof(code_ac)
    _, rt, rk = run_prof(code_rad)
    print(f"{n:4d} | {at:>10} / {ak:<13} | {rt:>10} / {rk:<15}")
