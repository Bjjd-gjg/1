"""Replay the selected research artifacts with Python 3.10+ or Lean 4.35.0."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
FACES = ROOT / "optimal-faces"
DENOM = ROOT / "denominators"


def compare(path, computed):
    # JSON serializes tuples as lists and dictionary keys as strings.
    if json.loads(json.dumps(computed)) != json.loads(path.read_text(encoding="utf-8")):
        raise ValueError(f"Replay differs from {path.name}")


def replay():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    sys.path[:0] = [str(FACES), str(DENOM)]
    import midpoint_gap_equations
    import pinned_second_order
    import prescribed_denominator

    count = pinned_second_order.finite_check()
    examples = [pinned_second_order.face(p) for p in (127, 251, 509, 1009)]
    compare(FACES / "pinned_second_order.json",
            dict(finite_even_depths=103, maximum_depth=208,
                 unordered_sums_with_repetition=count, examples=examples))
    templates = midpoint_gap_equations.check()
    compare(FACES / "midpoint_gap_equations.json", templates)
    rows = [prescribed_denominator.verify(q) for q in range(2, 22)]
    compare(DENOM / "prescribed-audit.json", rows)
    for q in (2, 6, 7, 12, 15):
        prescribed_denominator.verify(q, extra=3)
    print(f"{count:,} pair sums across 103 even depths; {templates['templates']} compressed templates.")
    print("Physical face dimensions:", [r["dimension"] for r in examples])
    print("All 20 prescribed endpoint denominators and five extended examples passed.")


def check_lean(executable):
    path = shutil.which(executable)
    if path is None:
        raise SystemExit("Supply the Lean 4.35.0 executable with --lean.")
    lean = str(Path(path).resolve())
    version = subprocess.check_output([lean, "--version"], text=True)
    if "version 4.35.0," not in version:
        raise SystemExit(f"Unexpected Lean version: {version.strip()}")
    print(version.strip(), flush=True)
    modules = [(FACES, n) for n in ("PinnedDimension", "PinnedTreeQuota", "PinnedSecondOrder",
               "MidpointGapEquations", "PinnedForestStability", "EightSlidingPair")]
    modules += [(DENOM, n) for n in ("Extension", "PrescribedCore", "SixEndpoint",
                "FractionalLength", "FractionalSeeds", "FractionalPhysical")]
    with TemporaryDirectory() as directory:
        build = Path(directory)
        for folder, name in modules:
            shutil.copyfile(folder / (name + ".lean"), build / (name + ".lean"))
            subprocess.run([lean, "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"],
                           cwd=build, env={**os.environ, "LEAN_PATH": str(build)}, check=True)
    print(f"Rebuilt {len(modules)} Lean modules.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("exact", "lean"))
    parser.add_argument("--lean", default="lean", help="Lean 4.35.0 executable")
    args = parser.parse_args()
    if args.mode == "exact":
        replay()
    else:
        check_lean(args.lean)
