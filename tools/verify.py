#!/usr/bin/env python3
"""
Verification suite for lean-sym-dag:
  - build:    lake build with zero warnings/errors
  - scan:     forbidden-token scan across all .lean files
  - axioms:   axiom audit ensuring all theorems use only {propext, Classical.choice, Quot.sound}
  - negative: negative controls ensuring Lean rejects false goals
  - smoke:    smoke benchmark via tools/bench_mengine.py --smoke
  - all:      run all checks
"""

import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_PATTERNS = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"^\s*axiom\b", "axiom"),
    (r"\bunsafe\b", "unsafe"),
    (r"implemented_by", "implemented_by"),
    (r"\bnative_decide\b", "native_decide"),
]


def lean_env():
    env = os.environ.copy()
    env["PATH"] = f"/home/hand/.elan/bin:{env.get('PATH', '')}"
    return env


def check_build():
    print("[1/5] Running lake build...", flush=True)
    p = subprocess.run(
        ["lake", "build"],
        cwd=str(ROOT),
        env=lean_env(),
        capture_output=True,
        text=True,
    )
    out = (p.stdout or "") + (p.stderr or "")
    if p.returncode != 0:
        print(out)
        raise RuntimeError("lake build failed")
    if "warning:" in out:
        print(out)
        raise RuntimeError("lake build emitted warnings")
    print("  OK: lake build passed with zero errors and zero warnings.")


def check_scan():
    print("[2/5] Running forbidden-token scan...", flush=True)
    lean_files = sorted(ROOT.glob("SymDag/**/*.lean")) + [ROOT / "SymDag.lean"]
    violations = []
    for path in lean_files:
        text = path.read_text()
        # Strip block comments /- ... -/ and line comments -- ...
        no_block = re.sub(r"/-.*?-/", "", text, flags=re.S)
        for lineno, line in enumerate(no_block.splitlines(), 1):
            code = re.sub(r"--.*$", "", line)
            for pat, label in FORBIDDEN_PATTERNS:
                if re.search(pat, code):
                    violations.append(f"{path.relative_to(ROOT)}:{lineno}: forbidden token '{label}'")
    if violations:
        for v in violations:
            print("  FAIL:", v)
        raise RuntimeError(f"Found {len(violations)} forbidden token violations")
    print(f"  OK: scanned {len(lean_files)} Lean files, 0 forbidden tokens.")


def check_axioms():
    print("[3/5] Running axiom audit...", flush=True)
    theorems = [
        "SymDag.msort_perm",
        "SymDag.evalList_perm",
        "SymDag.evalList_append",
        "SymDag.evalList_flatten",
        "SymDag.eval_eq_evalList_flatten",
        "SymDag.evalList_msort",
        "SymDag.cancelSorted_spec",
        "SymDag.sep_cancel_eq",
        "SymDag.sep_cancel_entails_full",
        "SymDag.sep_cancel_entails_partial",
        "SymDag.sep_chain_eq_of_msort",
        "SymDag.ac_assoc",
        "SymDag.ac_split_add_l",
        "SymDag.ac_split_add_r",
        "SymDag.ac_split_first_r",
        "SymDag.ac_congr",
        "SymDag.ac_congr_l",
        "SymDag.ac_congr_r",
        "SymDag.sep_alg_swap",
        "SymDag.sep_alg_entails_of_eq",
        "SymDag.sep_alg_entails_cancel",
        "SymDag.sep_alg_flatten_assoc",
        "SymDag.sep_alg_flatten_emp_r",
        "SymDag.sep_alg_flatten_l_r",
        "SymDag.Tests.test_rewrite_fa_5",
        "SymDag.Tests.test_rewrite_fa_20",
        "SymDag.Tests.test_repeat_mod_5",
        "SymDag.Tests.test_addr0_let_in_exists",
        "SymDag.Tests.test_addr0_let_in_eq",
        "SymDag.Tests.test_rewrite_nm_3_6",
        "SymDag.Tests.test_sep_alg_eq_rev",
        "SymDag.Tests.test_sep_alg_entails_full",
        "SymDag.Tests.test_sep_alg_entails_partial",
        "SymDag.Tests.test_raw_sep_rev_6",
    ]
    script = "import SymDag\n" + "\n".join(f"#print axioms {t}" for t in theorems) + "\n"
    p = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=script,
        cwd=str(ROOT),
        env=lean_env(),
        capture_output=True,
        text=True,
    )
    if p.returncode != 0:
        print(p.stdout, p.stderr)
        raise RuntimeError("Axiom audit script failed")
    bad = []
    for line in p.stdout.splitlines():
        m = re.match(r"^'([^']+)' depends on axioms: \[(.*)\]$", line.strip())
        if m:
            name = m.group(1)
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
            extra = axs - ALLOWED_AXIOMS
            if extra:
                bad.append((name, sorted(extra)))
    if bad:
        for name, extra in bad:
            print(f"  FAIL: {name} uses disallowed axioms {extra}")
        raise RuntimeError("Axiom audit failed")
    print(f"  OK: audited {len(theorems)} theorems; all axioms within {sorted(ALLOWED_AXIOMS)}.")


def check_negative():
    print("[4/5] Running negative controls (false goals must be rejected)...", flush=True)
    cases = [
        ("dag_rw_false_eq", """import SymDag.DagRewrite
theorem neg1 (T : Type) (f : T → T) (a b : T) (h : ∀ x, f x = x) : f (f a) = b := by
  sym_dag_rw [h]
"""),
        ("dag_rw_false_nm", """import SymDag.DagRewrite
theorem neg2 (T : Type) (x0 y0 : T) (f : T → T → T) (h : f x0 x0 = x0) :
    let x1 := f x0 x0
    let x2 := f x1 x1
    x2 = y0 := by
  sym_dag_rw [h]
"""),
        ("sep_alg_false_eq", """import SymDag.SepCancel
theorem neg3 {M : Type} [SymDag.SepAlg M] (P1 P2 P3 : M) :
    SymDag.SepAlg.star P1 P2 = SymDag.SepAlg.star P1 P3 := by
  sym_sep_cancel
"""),
        ("raw_sep_false_eq", """import SymDag.SepCancel
theorem neg4 (M : Type) (sep : M → M → M)
    (sc : ∀ P Q, sep P Q = sep Q P)
    (ss : ∀ P Q R, sep P (sep Q R) = sep Q (sep P R))
    (P1 P2 P3 : M) : sep P1 P2 = sep P1 P3 := by
  sym_sep_cancel [sc, ss]
"""),
    ]
    for name, code in cases:
        p = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            input=code,
            cwd=str(ROOT),
            env=lean_env(),
            capture_output=True,
            text=True,
        )
        if p.returncode == 0:
            raise RuntimeError(f"Negative control '{name}' unexpectedly succeeded!")
    print(f"  OK: all {len(cases)} negative controls cleanly rejected by Lean.")


def check_smoke():
    print("[5/5] Running smoke benchmark...", flush=True)
    p = subprocess.run(
        [sys.executable, "-I", "-B", str(ROOT / "tools" / "bench_mengine.py"), "--smoke"],
        cwd=str(ROOT),
        env=lean_env(),
        capture_output=True,
        text=True,
    )
    if p.returncode != 0:
        print(p.stdout, p.stderr)
        raise RuntimeError("Smoke benchmark failed")
    data = json.loads((ROOT / "benchmarks" / "smoke_results.json").read_text())
    for bench, rows in data.items():
        for r in rows:
            if r["lean_sym"]["status"] != "ok":
                raise RuntimeError(f"Smoke benchmark {bench} n={r['n']} failed for lean_sym")
    print(f"  OK: smoke benchmark passed across all {len(data)} POPL'27 benchmarks.")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["build", "scan", "axioms", "negative", "smoke", "all"])
    args = ap.parse_args()
    steps = {
        "build": [check_build],
        "scan": [check_scan],
        "axioms": [check_axioms],
        "negative": [check_negative],
        "smoke": [check_smoke],
        "all": [check_build, check_scan, check_axioms, check_negative, check_smoke],
    }[args.cmd]
    for fn in steps:
        fn()
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
