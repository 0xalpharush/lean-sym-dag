#!/usr/bin/env python3
"""
Apples-to-apples same-machine scaling benchmark comparing:
  1. triviajon/mengine (C++ proof engine, exact .me generators)
  2. Lean 4.37.1 stock (simp / rw / MetaM cancel, exact .lean generators)
  3. Lean 4.37.1 SymM (sym_dag_rw / sym_sep_cancel / Sym.simp)
     - Both total CLI wall time AND in-process tactic + kernel time.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MENGINE_REPO = Path("/home/hand/pyramid-workspace/mengine-bench/mengine")
MENGINE_BIN = str(MENGINE_REPO / "build" / "mengine")
LEAN_BIN = "/home/hand/.elan/bin/lean"
TIMEOUT_S = 15.0

sys.path.insert(0, str(MENGINE_REPO / "benchmarks"))
from framework.benchmark import Strategy
from benchmarks.rewrite_fa import RewriteFa
from benchmarks.repeat_mod import RepeatMod
from benchmarks.addr0_let_in import Addr0LetIn
from benchmarks.rewrite_nm import RewriteNM
from benchmarks.separation_logic import SeparationLogic
from benchmarks.symbolic_execution import SymbolicExecution


def get_lean_path() -> str:
    env = os.environ.copy()
    env["PATH"] = f"/home/hand/.elan/bin:{env.get('PATH', '')}"
    p = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=str(ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=True,
    )
    return p.stdout.strip()


def run_timed(cmd, env=None, timeout=TIMEOUT_S):
    t0 = time.perf_counter()
    try:
        p = subprocess.run(
            cmd,
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
            cwd=str(ROOT),
        )
        dt = time.perf_counter() - t0
        if p.returncode != 0:
            return {"status": "error", "wall_s": dt, "err": (p.stderr or p.stdout)[:300]}
        return {"status": "ok", "wall_s": dt, "stdout": p.stdout, "stderr": p.stderr}
    except subprocess.TimeoutExpired:
        return {"status": "timeout", "wall_s": timeout}


def gen_sym_rewrite_fa(n: int, td: str) -> str:
    expr = "a"
    for _ in range(n):
        expr = f"f ({expr})"
    content = f"""import SymDag.DagRewrite
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
axiom nat : Type
axiom f : nat → nat
axiom a : nat
axiom eq_fa_a : ∀ x : nat, f x = x

theorem bench : ({expr}) = a := by
  sym_dag_rw [eq_fa_a]
"""
    path = os.path.join(td, "sym_fa.lean")
    Path(path).write_text(content)
    return path


def gen_sym_rewrite_fa_inproc(n: int, td: str) -> str:
    expr = "a"
    for _ in range(n):
        expr = f"f ({expr})"
    content = f"""import SymDag.DagRewrite
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open Lean Meta
axiom nat : Type
axiom f : nat → nat
axiom a : nat
axiom eq_fa_a : ∀ x : nat, f x = x

def targetProp : Prop := ({expr}) = a

#eval show MetaM Unit from do
  let goalTy ← unfoldDefinition (mkConst ``targetProp)
  let mvar ← mkFreshExprMVar goalTy
  let t0 ← IO.monoNanosNow
  let goals ← SymDag.symDagRwGoal mvar.mvarId! #[mkConst ``eq_fa_a]
  let t1 ← IO.monoNanosNow
  unless goals.isEmpty do throwError "unsolved goals"
  let pf ← instantiateExprMVars mvar
  let t2 ← IO.monoNanosNow
  checkWithKernel pf
  let t3 ← IO.monoNanosNow
  IO.println s!"METRIC tactic_ms={{(t1 - t0).toFloat / 1e6}} kernel_ms={{(t3 - t2).toFloat / 1e6}}"
"""
    path = os.path.join(td, "sym_fa_inproc.lean")
    Path(path).write_text(content)
    return path


def gen_sym_repeat_mod(n: int, td: str) -> str:
    lhs = "b"
    for _ in range(n):
        lhs = f"mod ({lhs}) p"
    content = f"""import SymDag.DagRewrite
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
axiom nat : Type
axiom b : nat
axiom p : nat
axiom mod : nat → nat → nat
axiom mod_mod : ∀ (a n : nat), mod (mod a n) n = mod a n

theorem bench : {lhs} = mod b p := by
  sym_dag_rw [mod_mod]
"""
    path = os.path.join(td, "sym_mod.lean")
    Path(path).write_text(content)
    return path


def gen_sym_repeat_mod_inproc(n: int, td: str) -> str:
    lhs = "b"
    for _ in range(n):
        lhs = f"mod ({lhs}) p"
    content = f"""import SymDag.DagRewrite
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open Lean Meta
axiom nat : Type
axiom b : nat
axiom p : nat
axiom mod : nat → nat → nat
axiom mod_mod : ∀ (a n : nat), mod (mod a n) n = mod a n

def targetProp : Prop := {lhs} = mod b p

#eval show MetaM Unit from do
  let goalTy ← unfoldDefinition (mkConst ``targetProp)
  let mvar ← mkFreshExprMVar goalTy
  let t0 ← IO.monoNanosNow
  let goals ← SymDag.symDagRwGoal mvar.mvarId! #[mkConst ``mod_mod]
  let t1 ← IO.monoNanosNow
  unless goals.isEmpty do throwError "unsolved goals"
  let pf ← instantiateExprMVars mvar
  let t2 ← IO.monoNanosNow
  checkWithKernel pf
  let t3 ← IO.monoNanosNow
  IO.println s!"METRIC tactic_ms={{(t1 - t0).toFloat / 1e6}} kernel_ms={{(t3 - t2).toFloat / 1e6}}"
"""
    path = os.path.join(td, "sym_mod_inproc.lean")
    Path(path).write_text(content)
    return path


def _lean_addr0_lets(n: int) -> str:
    lines = []
    for i in range(1, n + 1):
        vp = "v0" if i == 1 else f"v{i-1}"
        lines.append(f"  let v{i} := add (add {vp} {vp}) O")
    last = f"v{n}" if n > 0 else "v0"
    lines.append(f"  add (add {last} {last}) O")
    return "\n".join(lines)


def gen_sym_addr0(n: int, td: str) -> str:
    lets = _lean_addr0_lets(n)
    content = f"""import SymDag.DagRewrite
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
axiom nat : Type
axiom add : nat → nat → nat
axiom O : nat
axiom v0 : nat
axiom add_r_O : ∀ (n : nat), add n O = n

theorem bench : ∃ v', (
{lets}
) = v' := by
  sym_dag_rw [add_r_O]
  exact ⟨_, rfl⟩
"""
    path = os.path.join(td, "sym_addr0.lean")
    Path(path).write_text(content)
    return path


def gen_sym_addr0_inproc(n: int, td: str) -> str:
    lets = _lean_addr0_lets(n)
    content = f"""import SymDag.DagRewrite
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open Lean Meta
axiom nat : Type
axiom add : nat → nat → nat
axiom O : nat
axiom v0 : nat
axiom add_r_O : ∀ (n : nat), add n O = n

def targetProp : Prop := ∃ v', (
{lets}
) = v'

#eval show MetaM Unit from do
  let goalTy ← unfoldDefinition (mkConst ``targetProp)
  let mvar ← mkFreshExprMVar goalTy
  let t0 ← IO.monoNanosNow
  let goals ← SymDag.symDagRwGoal mvar.mvarId! #[mkConst ``add_r_O]
  let [g] := goals | throwError "expected 1 goal"
  g.withContext do
    let ty ← g.getType
    let body := ty.getArg! 1
    let lhs := (body.bindingBody!).getArg! 1
    let α := ty.getArg! 0
    let u ← getLevel α
    let pf := mkApp4 (mkConst ``Exists.intro [u]) α body lhs (mkApp2 (mkConst ``Eq.refl [u]) α lhs)
    g.assign pf
  let t1 ← IO.monoNanosNow
  let pf ← instantiateExprMVars mvar
  let t2 ← IO.monoNanosNow
  checkWithKernel pf
  let t3 ← IO.monoNanosNow
  IO.println s!"METRIC tactic_ms={{(t1 - t0).toFloat / 1e6}} kernel_ms={{(t3 - t2).toFloat / 1e6}}"
"""
    path = os.path.join(td, "sym_addr0_inproc.lean")
    Path(path).write_text(content)
    return path


def gen_sym_rewrite_nm(n: int, m: int, td: str) -> str:
    nat_args = " → ".join(["nat"] * (n + 1))
    x0_args = " ".join(["x0"] * n)
    lets = []
    for i in range(1, m + 1):
        prev = "x0" if i == 1 else f"x{i-1}"
        lets.append(f"  let x{i} := f " + " ".join([prev] * n))
    let_str = "\n".join(lets)
    content = f"""import SymDag.DagRewrite
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
axiom nat : Type
axiom x0 : nat
axiom f : {nat_args}
axiom f_n_x0 : f {x0_args} = x0

theorem bench :
{let_str}
  x{m} = x0 := by
  sym_dag_rw [f_n_x0]
"""
    path = os.path.join(td, "sym_rwnm.lean")
    Path(path).write_text(content)
    return path


def gen_sym_rewrite_nm_inproc(n: int, m: int, td: str) -> str:
    nat_args = " → ".join(["nat"] * (n + 1))
    x0_args = " ".join(["x0"] * n)
    lets = []
    for i in range(1, m + 1):
        prev = "x0" if i == 1 else f"x{i-1}"
        lets.append(f"  let x{i} := f " + " ".join([prev] * n))
    let_str = "\n".join(lets)
    content = f"""import SymDag.DagRewrite
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open Lean Meta
axiom nat : Type
axiom x0 : nat
axiom f : {nat_args}
axiom f_n_x0 : f {x0_args} = x0

def targetProp : Prop :=
{let_str}
  x{m} = x0

#eval show MetaM Unit from do
  let goalTy ← unfoldDefinition (mkConst ``targetProp)
  let mvar ← mkFreshExprMVar goalTy
  let t0 ← IO.monoNanosNow
  let goals ← SymDag.symDagRwGoal mvar.mvarId! #[mkConst ``f_n_x0]
  let t1 ← IO.monoNanosNow
  unless goals.isEmpty do throwError "unsolved goals"
  let pf ← instantiateExprMVars mvar
  let t2 ← IO.monoNanosNow
  checkWithKernel pf
  let t3 ← IO.monoNanosNow
  IO.println s!"METRIC tactic_ms={{(t1 - t0).toFloat / 1e6}} kernel_ms={{(t3 - t2).toFloat / 1e6}}"
"""
    path = os.path.join(td, "sym_rwnm_inproc.lean")
    Path(path).write_text(content)
    return path


def _lean_sep_chain(ps):
    s = ps[-1]
    for p in reversed(ps[:-1]):
        s = f"sep {p} ({s})"
    return s


def gen_sym_sep(n: int, td: str) -> str:
    preds = [f"P{i}" for i in range(1, n + 1)]
    lhs = _lean_sep_chain(preds)
    rhs = _lean_sep_chain(preds[::-1])
    decls = "\n".join(f"axiom {p} : M" for p in preds)
    content = f"""import SymDag.SepCancel
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
axiom M : Type
axiom sep : M → M → M
axiom sep_comm : ∀ (P Q : M), sep P Q = sep Q P
axiom sep_swap : ∀ (P Q R : M), sep P (sep Q R) = sep Q (sep P R)
{decls}

theorem bench : {lhs} = {rhs} := by
  sym_sep_cancel [sep_comm, sep_swap]
"""
    path = os.path.join(td, "sym_sep.lean")
    Path(path).write_text(content)
    return path


def gen_sym_sep_inproc(n: int, td: str) -> str:
    preds = [f"P{i}" for i in range(1, n + 1)]
    lhs = _lean_sep_chain(preds)
    rhs = _lean_sep_chain(preds[::-1])
    decls = "\n".join(f"axiom {p} : M" for p in preds)
    content = f"""import SymDag.SepCancel
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open Lean Meta
axiom M : Type
axiom sep : M → M → M
axiom sep_comm : ∀ (P Q : M), sep P Q = sep Q P
axiom sep_swap : ∀ (P Q R : M), sep P (sep Q R) = sep Q (sep P R)
{decls}

def targetProp : Prop := {lhs} = {rhs}

#eval show MetaM Unit from do
  let goalTy ← unfoldDefinition (mkConst ``targetProp)
  let mvar ← mkFreshExprMVar goalTy
  let t0 ← IO.monoNanosNow
  let goals ← SymDag.symSepCancelGoal mvar.mvarId! (some (mkConst ``sep_comm, mkConst ``sep_swap))
  let t1 ← IO.monoNanosNow
  unless goals.isEmpty do throwError "unsolved goals"
  let pf ← instantiateExprMVars mvar
  let t2 ← IO.monoNanosNow
  checkWithKernel pf
  let t3 ← IO.monoNanosNow
  IO.println s!"METRIC tactic_ms={{(t1 - t0).toFloat / 1e6}} kernel_ms={{(t3 - t2).toFloat / 1e6}}"
"""
    path = os.path.join(td, "sym_sep_inproc.lean")
    Path(path).write_text(content)
    return path


def parse_metric(stdout: str):
    m = re.search(r"METRIC tactic_ms=([0-9.eE+-]+) kernel_ms=([0-9.eE+-]+)", stdout)
    if m:
        return float(m.group(1)), float(m.group(2))
    m2 = re.search(r"goal_\d+:\s*([0-9.eE+-]+)\s*ms,\s*kernel:\s*([0-9.eE+-]+)\s*ms", stdout)
    if m2:
        return float(m2.group(1)), float(m2.group(2))
    return None, None


def run_benchmark_suite(smoke: bool = False):
    lean_path = get_lean_path()
    lean_env = os.environ.copy()
    lean_env["PATH"] = f"/home/hand/.elan/bin:{lean_env.get('PATH', '')}"
    lean_env["LEAN_PATH"] = lean_path

    if smoke:
        sweeps = {
            "rewrite_fa": [50, 200],
            "repeat_mod": [50, 200],
            "addr0_let_in": [20, 100],
            "rewrite_nm": [(3, 8), (10, 8)],
            "separation_logic": [20, 100],
            "symbolic_execution": [10, 30],
        }
    else:
        sweeps = {
            "rewrite_fa": [10, 50, 100, 250, 500, 1000, 1500],
            "repeat_mod": [10, 50, 100, 250, 500, 1000],
            "addr0_let_in": [10, 50, 100, 200, 400, 600],
            "rewrite_nm": [(2, 8), (3, 8), (4, 8), (5, 8), (10, 8), (25, 8), (50, 8), (100, 8)],
            "separation_logic": [10, 25, 50, 100, 200, 350, 500],
            "symbolic_execution": [5, 15, 30, 60, 100, 150, 200],
        }

    results = {}

    def run_gen_bench(bench_obj, strat, params, engine_bin, env=None):
        with tempfile.TemporaryDirectory() as td:
            gen = bench_obj.generate(strat, params, td)
            cmd = bench_obj.get_command(strat, params, engine_bin, gen)
            return run_timed(cmd, env=env)

    def fmt_ms(v):
        return "N/A" if v is None else f"{v:.1f}"

    # 1. rewrite_fa
    print("=== 1. rewrite_fa ===", flush=True)
    b = RewriteFa()
    rows = []
    stock_timed_out = False
    for n in sweeps["rewrite_fa"]:
        me = run_gen_bench(b, Strategy("mengine", "native", "MEngine"), {"n": n}, MENGINE_BIN)
        if stock_timed_out:
            st = {"status": "timeout", "wall_s": TIMEOUT_S}
        else:
            st = run_gen_bench(b, Strategy("lean", "repeat_rw", "Lean"), {"n": n}, LEAN_BIN, env=lean_env)
            if st["status"] != "ok":
                stock_timed_out = True
        with tempfile.TemporaryDirectory() as td:
            f_sym = gen_sym_rewrite_fa(n, td)
            sy = run_timed([LEAN_BIN, "--tstack=1000000", f_sym], env=lean_env)
            f_ip = gen_sym_rewrite_fa_inproc(n, td)
            ip = run_timed([LEAN_BIN, "--tstack=1000000", f_ip], env=lean_env)
            t_ms, k_ms = parse_metric(ip.get("stdout", "")) if ip["status"] == "ok" else (None, None)
        row = {"n": n, "mengine": me, "lean_stock": st, "lean_sym": sy, "sym_tactic_ms": t_ms, "sym_kernel_ms": k_ms}
        rows.append(row)
        print(f"  n={n:4d}: mengine={me['wall_s']*1e3:7.1f}ms ({me['status']}) | stock={st['wall_s']*1e3:7.1f}ms ({st['status']}) | sym_wall={sy['wall_s']*1e3:6.1f}ms | sym_tac={fmt_ms(t_ms)}ms kern={fmt_ms(k_ms)}ms", flush=True)
    results["rewrite_fa"] = rows

    # 2. repeat_mod
    print("=== 2. repeat_mod ===", flush=True)
    b = RepeatMod()
    rows = []
    stock_timed_out = False
    for n in sweeps["repeat_mod"]:
        me = run_gen_bench(b, Strategy("mengine", "native", "MEngine"), {"n": n}, MENGINE_BIN)
        if stock_timed_out:
            st = {"status": "timeout", "wall_s": TIMEOUT_S}
        else:
            st = run_gen_bench(b, Strategy("lean", "simp_only", "Lean"), {"n": n}, LEAN_BIN, env=lean_env)
            if st["status"] != "ok":
                stock_timed_out = True
        with tempfile.TemporaryDirectory() as td:
            f_sym = gen_sym_repeat_mod(n, td)
            sy = run_timed([LEAN_BIN, "--tstack=1000000", f_sym], env=lean_env)
            f_ip = gen_sym_repeat_mod_inproc(n, td)
            ip = run_timed([LEAN_BIN, "--tstack=1000000", f_ip], env=lean_env)
            t_ms, k_ms = parse_metric(ip.get("stdout", "")) if ip["status"] == "ok" else (None, None)
        row = {"n": n, "mengine": me, "lean_stock": st, "lean_sym": sy, "sym_tactic_ms": t_ms, "sym_kernel_ms": k_ms}
        rows.append(row)
        print(f"  n={n:4d}: mengine={me['wall_s']*1e3:7.1f}ms ({me['status']}) | stock={st['wall_s']*1e3:7.1f}ms ({st['status']}) | sym_wall={sy['wall_s']*1e3:6.1f}ms | sym_tac={fmt_ms(t_ms)}ms kern={fmt_ms(k_ms)}ms", flush=True)
    results["repeat_mod"] = rows

    # 3. addr0_let_in
    print("=== 3. addr0_let_in ===", flush=True)
    b = Addr0LetIn()
    rows = []
    stock_timed_out = False
    for n in sweeps["addr0_let_in"]:
        me = run_gen_bench(b, Strategy("mengine", "native", "MEngine"), {"n": n}, MENGINE_BIN)
        if stock_timed_out:
            st = {"status": "timeout", "wall_s": TIMEOUT_S}
        else:
            st = run_gen_bench(b, Strategy("lean", "simp_only", "Lean"), {"n": n}, LEAN_BIN, env=lean_env)
            if st["status"] != "ok":
                stock_timed_out = True
        with tempfile.TemporaryDirectory() as td:
            f_sym = gen_sym_addr0(n, td)
            sy = run_timed([LEAN_BIN, "--tstack=1000000", f_sym], env=lean_env)
            f_ip = gen_sym_addr0_inproc(n, td)
            ip = run_timed([LEAN_BIN, "--tstack=1000000", f_ip], env=lean_env)
            t_ms, k_ms = parse_metric(ip.get("stdout", "")) if ip["status"] == "ok" else (None, None)
        row = {"n": n, "mengine": me, "lean_stock": st, "lean_sym": sy, "sym_tactic_ms": t_ms, "sym_kernel_ms": k_ms}
        rows.append(row)
        print(f"  n={n:4d}: mengine={me['wall_s']*1e3:7.1f}ms ({me['status']}) | stock={st['wall_s']*1e3:7.1f}ms ({st['status']}) | sym_wall={sy['wall_s']*1e3:6.1f}ms | sym_tac={fmt_ms(t_ms)}ms kern={fmt_ms(k_ms)}ms", flush=True)
    results["addr0_let_in"] = rows

    # 4. rewrite_nm
    print("=== 4. rewrite_nm (m=8, varying arity n) ===", flush=True)
    b = RewriteNM()
    rows = []
    stock_timed_out = False
    for (n, m) in sweeps["rewrite_nm"]:
        me = run_gen_bench(b, Strategy("mengine", "native", "MEngine"), {"n": n, "m": m}, MENGINE_BIN)
        if stock_timed_out:
            st = {"status": "timeout", "wall_s": TIMEOUT_S}
        else:
            st = run_gen_bench(b, Strategy("lean", "simp_only", "Lean"), {"n": n, "m": m}, LEAN_BIN, env=lean_env)
            if st["status"] != "ok":
                stock_timed_out = True
        with tempfile.TemporaryDirectory() as td:
            f_sym = gen_sym_rewrite_nm(n, m, td)
            sy = run_timed([LEAN_BIN, "--tstack=1000000", f_sym], env=lean_env)
            f_ip = gen_sym_rewrite_nm_inproc(n, m, td)
            ip = run_timed([LEAN_BIN, "--tstack=1000000", f_ip], env=lean_env)
            t_ms, k_ms = parse_metric(ip.get("stdout", "")) if ip["status"] == "ok" else (None, None)
        row = {"n": n, "m": m, "mengine": me, "lean_stock": st, "lean_sym": sy, "sym_tactic_ms": t_ms, "sym_kernel_ms": k_ms}
        rows.append(row)
        print(f"  n={n:3d},m={m}: mengine={me['wall_s']*1e3:7.1f}ms ({me['status']}) | stock={st['wall_s']*1e3:7.1f}ms ({st['status']}) | sym_wall={sy['wall_s']*1e3:6.1f}ms | sym_tac={fmt_ms(t_ms)}ms kern={fmt_ms(k_ms)}ms", flush=True)
    results["rewrite_nm"] = rows

    # 5. separation_logic
    print("=== 5. separation_logic ===", flush=True)
    b = SeparationLogic()
    rows = []
    stock_timed_out = False
    me_timed_out = False
    for n in sweeps["separation_logic"]:
        if me_timed_out:
            me = {"status": "timeout", "wall_s": TIMEOUT_S}
        else:
            me = run_gen_bench(b, Strategy("mengine", "cancel", "MEngine"), {"n": n}, MENGINE_BIN)
            if me["status"] != "ok":
                me_timed_out = True
        if stock_timed_out:
            st = {"status": "timeout", "wall_s": TIMEOUT_S}
        else:
            st = run_gen_bench(b, Strategy("lean", "cancel", "Lean"), {"n": n}, LEAN_BIN, env=lean_env)
            if st["status"] != "ok":
                stock_timed_out = True
        with tempfile.TemporaryDirectory() as td:
            f_sym = gen_sym_sep(n, td)
            sy = run_timed([LEAN_BIN, "--tstack=1000000", f_sym], env=lean_env)
            f_ip = gen_sym_sep_inproc(n, td)
            ip = run_timed([LEAN_BIN, "--tstack=1000000", f_ip], env=lean_env)
            t_ms, k_ms = parse_metric(ip.get("stdout", "")) if ip["status"] == "ok" else (None, None)
        row = {"n": n, "mengine": me, "lean_stock": st, "lean_sym": sy, "sym_tactic_ms": t_ms, "sym_kernel_ms": k_ms}
        rows.append(row)
        print(f"  n={n:4d}: mengine={me['wall_s']*1e3:7.1f}ms ({me['status']}) | stock={st['wall_s']*1e3:7.1f}ms ({st['status']}) | sym_wall={sy['wall_s']*1e3:6.1f}ms | sym_tac={fmt_ms(t_ms)}ms kern={fmt_ms(k_ms)}ms", flush=True)
    results["separation_logic"] = rows

    # 6. symbolic_execution
    print("=== 6. symbolic_execution ===", flush=True)
    b = SymbolicExecution()
    rows = []
    stock_timed_out = False
    for n in sweeps["symbolic_execution"]:
        me = run_gen_bench(b, Strategy("mengine", "repeat_exec", "MEngine"), {"n": n}, MENGINE_BIN)
        if stock_timed_out:
            st = {"status": "timeout", "wall_s": TIMEOUT_S}
        else:
            st = run_gen_bench(b, Strategy("lean", "repeat_exec", "Lean"), {"n": n}, LEAN_BIN, env=lean_env)
            if st["status"] != "ok":
                stock_timed_out = True
        sy = run_gen_bench(b, Strategy("lean", "symm", "Lean SymM"), {"n": n}, LEAN_BIN, env=lean_env)
        t_ms, k_ms = parse_metric(sy.get("stdout", "")) if sy["status"] == "ok" else (None, None)
        row = {"n": n, "mengine": me, "lean_stock": st, "lean_sym": sy, "sym_tactic_ms": t_ms, "sym_kernel_ms": k_ms}
        rows.append(row)
        print(f"  n={n:4d}: mengine={me['wall_s']*1e3:7.1f}ms ({me['status']}) | stock={st['wall_s']*1e3:7.1f}ms ({st['status']}) | sym_wall={sy['wall_s']*1e3:6.1f}ms | sym_tac={fmt_ms(t_ms)}ms kern={fmt_ms(k_ms)}ms", flush=True)
    results["symbolic_execution"] = rows

    return results


def plot_results(results: dict, out_path: Path):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    panels = [
        ("rewrite_fa", "1. rewrite_fa: f^n(a) = a", "n (nesting depth)"),
        ("repeat_mod", "2. repeat_mod: mod^n(b, p) = mod(b, p)", "n (nesting depth)"),
        ("addr0_let_in", "3. addr0_let_in: nested let + 0", "n (# let bindings)"),
        ("rewrite_nm", "4. rewrite_nm (m=8): cascading let-DAG", "n (arity of f; tree = n^8)"),
        ("separation_logic", "5. separation_logic: reverse n predicates", "n (# predicates)"),
        ("symbolic_execution", "6. symbolic_execution: n set+sub steps", "n (# loop steps)"),
    ]

    fig, axes = plt.subplots(2, 3, figsize=(16, 9.5), dpi=160)
    fig.patch.set_facecolor("white")

    for ax, (key, title, xlabel) in zip(axes.flat, panels):
        rows = results[key]

        def series(field):
            ok_x, ok_y, to_x = [], [], []
            for r in rows:
                d = r[field]
                if d["status"] == "ok":
                    ok_x.append(r["n"])
                    ok_y.append(d["wall_s"] * 1000.0)
                else:
                    to_x.append(r["n"])
            return ok_x, ok_y, to_x

        me_x, me_y, me_to = series("mengine")
        st_x, st_y, st_to = series("lean_stock")
        sy_x, sy_y, sy_to = series("lean_sym")

        ip_x, ip_y = [], []
        for r in rows:
            if r.get("sym_tactic_ms") is not None and r.get("sym_kernel_ms") is not None:
                ip_x.append(r["n"])
                ip_y.append(max(0.1, r["sym_tactic_ms"] + r["sym_kernel_ms"]))

        if me_x:
            ax.plot(me_x, me_y, "-o", color="#2563eb", lw=2.0, ms=5, label="MEngine (C++)")
        if st_x:
            ax.plot(st_x, st_y, "--s", color="#dc2626", lw=2.0, ms=5, label="Lean 4.37 stock")
        if sy_x:
            ax.plot(sy_x, sy_y, "-^", color="#16a34a", lw=2.2, ms=5.5, label="Lean 4.37 SymM (total wall)")
        if ip_x:
            ax.plot(ip_x, ip_y, ":D", color="#0d9488", lw=2.0, ms=4.5, label="Lean 4.37 SymM (tactic+kernel)")

        if st_to:
            ax.plot([st_to[0]], [TIMEOUT_S * 1000.0], "x", color="#dc2626", ms=9, mew=2.2)
            ax.annotate("stock\nTIMEOUT", xy=(st_to[0], TIMEOUT_S * 1000.0),
                        xytext=(-6, -18), textcoords="offset points",
                        fontsize=7.5, color="#dc2626", ha="center", fontweight="bold")
        if me_to:
            ax.plot([me_to[0]], [TIMEOUT_S * 1000.0], "x", color="#2563eb", ms=9, mew=2.2)
            ax.annotate("MEngine\nTIMEOUT", xy=(me_to[0], TIMEOUT_S * 1000.0),
                        xytext=(-6, -18), textcoords="offset points",
                        fontsize=7.5, color="#2563eb", ha="center", fontweight="bold")

        ax.axhline(TIMEOUT_S * 1000.0, color="#9ca3af", ls=":", lw=1.0)
        ax.set_yscale("log")
        ax.set_ylim(0.2, TIMEOUT_S * 1000.0 * 1.6)
        ax.set_title(title, fontsize=10.5, fontweight="bold", pad=6)
        ax.set_xlabel(xlabel, fontsize=9)
        ax.set_ylabel("Time (ms, log scale)", fontsize=9)
        ax.grid(True, which="major", alpha=0.35, ls="-")
        ax.grid(True, which="minor", alpha=0.15, ls=":")
        ax.tick_params(labelsize=8.5)

    handles, labels = axes[0, 0].get_legend_handles_labels()
    fig.legend(handles, labels, loc="upper center", ncol=4, frameon=True,
               fontsize=10, bbox_to_anchor=(0.5, 0.995))
    fig.suptitle("POPL'27 Benchmarks: MEngine vs Lean 4.37 Stock vs Lean 4.37 SymM (same machine, 15s timeout)",
                 fontsize=13, fontweight="bold", y=0.945)
    fig.tight_layout(rect=[0, 0, 1, 0.91])
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=160)
    print(f"Saved plot to {out_path}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--smoke", action="store_true", help="Run small smoke benchmark")
    ap.add_argument("--no-plot", action="store_true", help="Skip plot generation")
    args = ap.parse_args()

    results = run_benchmark_suite(smoke=args.smoke)
    out_json = ROOT / "benchmarks" / ("smoke_results.json" if args.smoke else "results.json")
    out_json.parent.mkdir(parents=True, exist_ok=True)
    clean = {}
    for k, rows in results.items():
        clean[k] = []
        for r in rows:
            cr = {kk: vv for kk, vv in r.items() if kk not in ("mengine", "lean_stock", "lean_sym")}
            for eng in ("mengine", "lean_stock", "lean_sym"):
                cr[eng] = {"status": r[eng]["status"], "wall_s": round(r[eng]["wall_s"], 4)}
            clean[k].append(cr)
    out_json.write_text(json.dumps(clean, indent=2))
    print(f"Saved results to {out_json}")

    if not args.no_plot and not args.smoke:
        plot_results(results, ROOT / "benchmarks" / "mengine_vs_lean_sym.png")


if __name__ == "__main__":
    main()
