"""Compare every order emitted by the Lean enumerator to the checked archive."""

import argparse
import gzip
from hashlib import sha256
from itertools import combinations
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

CASE = Path(__file__).resolve().parent
sys.path.insert(0, str(CASE.parents[1]))
from math_agent import LEAN_PIN, lean_binary


def compare(output, records):
    header, *lines = output.splitlines()
    points, reported = map(int, header.split())
    pairs = list(combinations(range(8), 2))
    digit_to_id = {8*i+j: k for k, (i, j) in enumerate(pairs)}
    all_ids = set(range(28))
    actual = set()
    for line in lines:
        code = int(line)
        order = bytearray(28)
        for k in reversed(range(28)):
            code, digit = divmod(code, 64)
            order[k] = digit_to_id[digit]
        if code or set(order) != all_ids:
            raise ValueError("Invalid Lean distance order")
        actual.add(bytes(order))
    expected = {bytes.fromhex(order) for order, _ in records}
    if reported != len(lines) or len(lines) != len(actual) or len(expected) != len(records):
        raise ValueError("Invalid order counts or duplicate order")
    missing, extra = expected-actual, actual-expected
    print(f"Rounded representatives: {points}; Lean orders: {len(actual)}; archive orders: {len(expected)}")
    print(f"Missing: {len(missing)}; extra: {len(extra)}; duplicate orders: 0")
    if missing or extra:
        raise ValueError(f"First missing/extra orders: {sorted(missing)[:1]}, {sorted(extra)[:1]}")
    if (points, reported) != (121177, 14281):
        raise ValueError("Both sides matched but counts differ from the recorded eight-mark result")
    print("Order SHA-256:", sha256(b"".join(sorted(actual))).hexdigest())


def check_coverage_proof(lean):
    # Rebuild both imports from the case sources, without a cached project .olean.
    with tempfile.TemporaryDirectory(dir=CASE.parents[1]/".tools") as directory:
        env = dict(os.environ, LEAN_PATH=directory)
        for module in ("Cover", "Proof"):
            subprocess.run([lean, "-DwarningAsError=true", "-o",
                            str(Path(directory)/(module+".olean")), module+".lean"],
                           cwd=CASE, env=env, check=True)
        out = subprocess.check_output([lean, "-DwarningAsError=true", "CoverageBridge.lean"],
                                      cwd=CASE, env=env, text=True, encoding="utf-8")
        if ("'RulerCover.short_covered' depends on axioms: "
            "[propext, Classical.choice, Quot.sound]") not in out.splitlines():
            raise ValueError("Missing or unexpected coverage theorem axiom report")
        print(out, end="", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof-only", action="store_true", help="Skip the runtime enumeration")
    args = parser.parse_args()
    lean = lean_binary()
    if not lean:
        raise SystemExit("Lean binary unavailable")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if f"version {LEAN_PIN}," not in version:
        raise SystemExit(version)
    print(version, flush=True)
    check_coverage_proof(lean)
    if not args.proof_only:
        data = subprocess.check_output([lean, "-DwarningAsError=true", "--run", "Cover.lean"],
                                       cwd=CASE, text=True, encoding="utf-8")
        with gzip.open(CASE/"global-certificates.json.gz", "rt", encoding="ascii") as archive:
            compare(data, json.load(archive))
