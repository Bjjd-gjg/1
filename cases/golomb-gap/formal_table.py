"""Reconstruct per-order integer certificates and check every batch with Lean's kernel."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from math import ceil, lcm
import gzip
import json
import os
from pathlib import Path
import subprocess
import tempfile

from cover import PAIRS
from check import rank
from global_check import CERTS, affine_system, comparison_rows, face_vertices, verify_dual

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def conditioned_bounds(rows, den, weights):
    independent = []
    for i in weights:
        if rank([rows[j] for j in independent+[i]]) > len(independent):
            independent.append(i)
    if len(independent) != 7:
        raise ValueError("short chamber needs a spanning positive dual")
    pts = face_vertices(rows, weights)
    if len(pts) != 1:
        raise ValueError("expected singleton")
    point, = pts
    if any(v.denominator != 1 for v in point):
        raise ValueError("fractional short optimum")
    for k, value in enumerate(point):
        transpose = [[rows[i][j] for i in independent]+[int(j == k)] for j in range(7)]
        coeff = affine_system(transpose, 7)
        for sign in (1, -1):
            signed = {i: sign*a[0] for i, a in zip(independent, coeff)}
            shift = max(0, max(ceil(-a*den/weights[i]) for i, a in signed.items()))
            summed = {i: signed.get(i, Q(0))+Q(shift*w, den) for i, w in weights.items()}
            summed[28] = Q(shift)
            scale = lcm(*(a.denominator for a in summed.values()))
            entries = [(i, int(v*scale)) for i, v in summed.items() if v]
            yield k, sign, int(sign*value), scale, entries


def pairs_literal(ps):
    return "["+",".join(f"({a},{b})" for a,b in ps)+"]"


def statement(index, record):
    code, (den, entries) = record
    order = bytes.fromhex(code)
    rows = comparison_rows(order)
    bound, weights = verify_dual(rows, (den, entries))
    o = f"o{index}"
    parts = [f"private def {o} : Order := #"+pairs_literal(PAIRS[i] for i in order)]
    if bound >= 40:
        parts.append(f"theorem verdict{index} : shortIntegral {o} := "
                     f"short_of_lower {o} {den} {pairs_literal(entries)} (by decide +kernel)")
    else:
        if bound.denominator != 1:
            raise ValueError("noninteger bound")
        values = list(conditioned_bounds(rows, den, weights))
        gaps = [value for _, sign, value, _, _ in values if sign == 1]
        parts.append(f"private def w{index} : Array Int := #["+ ",".join(map(str,gaps))+"]")
        multipliers = [f"({scale},{pairs_literal(combo)})" for _,_,_,scale,combo in values]
        axes = [f"({multipliers[2*k]},{multipliers[2*k+1]})" for k in range(7)]
        parts.append(f"private def a{index} : Array (Multiplier × Multiplier) := #["+ ",".join(axes)+"]")
        parts.append(f"""theorem verdict{index} : shortIntegral {o} := by
  apply short_of_witness {o} {int(bound)} w{index} (by decide +kernel)
  have h : ∀ j : Fin 7, checkAxis {o} {int(bound)} j.val (w{index}[j.val]?.getD 0)
    (a{index}[j.val]!).1 (a{index}[j.val]!).2 = true := by decide +kernel
  intro k hk
  exact ⟨_, _, h ⟨k,hk⟩⟩""")
    parts.append(f"#print axioms verdict{index}")
    return "\n".join(parts)


def check_batch(lean, tmp, records, offset):
    defs = [statement(offset+i, rec) for i,rec in enumerate(records)]
    text = ("import LinearCertificates\nopen RulerLP\nset_option maxRecDepth 20000\n"
            "set_option maxHeartbeats 0\n"+"\n".join(defs))
    env = dict(os.environ, LEAN_PATH=str(tmp))
    result = subprocess.run([str(lean), "-DwarningAsError=true", "--stdin"], cwd=tmp,
                            env=env, input=text, capture_output=True, encoding="utf-8")
    if result.returncode:
        raise RuntimeError(f"batch {offset}: "+(result.stdout+result.stderr)[-4000:])
    for i in range(offset, offset+len(records)):
        lines = [s for s in result.stdout.splitlines() if s.startswith(f"'verdict{i}' ")]
        if len(lines) != 1 or not (lines[0].endswith("does not depend on any axioms") or
                lines[0].endswith("depends on axioms: [propext, Classical.choice, Quot.sound]") or
                lines[0].endswith("depends on axioms: [propext, Quot.sound]")):
            raise RuntimeError(f"unexpected axiom output for {i}: {lines}")
    return len(records)


def main():
    import sys
    sys.path.insert(0, str(ROOT))
    from math_agent import lean_binary, LEAN_PIN
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--limit", type=int)
    p.add_argument("--workers", type=int, default=4)
    args = p.parse_args()
    lean = Path(lean_binary()).resolve()
    version = subprocess.check_output([str(lean),"--version"], text=True).strip()
    if f"version {LEAN_PIN}," not in version:
        raise ValueError(version)
    with gzip.open(CERTS, "rt", encoding="ascii") as f:
        records = json.load(f)[:args.limit]
    count = 0
    (ROOT/".tools").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT/".tools") as path:
        tmp = Path(path)
        source = tmp/"LinearCertificates.lean"
        source.write_bytes((HERE/source.name).read_bytes())
        subprocess.run([str(lean), "-DwarningAsError=true", "-o", str(tmp/"LinearCertificates.olean"),
                        source.name], cwd=tmp, check=True)
        offsets = range(0,len(records),64)
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            for n in pool.map(lambda i: check_batch(lean,tmp,records[i:i+64],i), offsets):
                count += n
                if count % 2048 == 0:
                    print("Checked",count,flush=True)
    print(version,"kernel-checked chamber records:",count,flush=True)


if __name__ == "__main__":
    main()
