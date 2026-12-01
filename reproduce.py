"""Reproduce the exact classification or build both public Lean theorems."""
import argparse
from pathlib import Path
import subprocess
import sys

from math_agent import lean_binary

ROOT = Path(__file__).resolve().parent
CASE = ROOT / "cases" / "golomb-gap"


def run(name, *args):
    subprocess.run([sys.executable, "-X", "utf8", str(CASE/name), *args], cwd=ROOT, check=True)


def lean_replay(workers):
    # The assembler announces a directory keyed by toolchain, proofs and certificate inputs.
    command = [sys.executable, "-X", "utf8", str(CASE/"assemble_proof.py"), "--workers", str(workers)]
    directory = None
    with subprocess.Popen(command, cwd=ROOT, stdout=subprocess.PIPE, text=True, encoding="utf-8") as proc:
        for line in proc.stdout:
            print(line, end="", flush=True)
            if line.startswith("Build directory:"):
                directory = Path(line.split(":", 1)[1].strip())
        if proc.wait():
            raise subprocess.CalledProcessError(proc.returncode, command)
    if directory is None:
        raise RuntimeError("Assembler did not report a build directory")
    run("link_threshold.py", str(directory))
    import os
    env = dict(os.environ, LEAN_PATH=str(directory))
    subprocess.run([lean_binary(), "-DwarningAsError=true", "FixedLength.lean"], cwd=CASE, env=env, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("exact", "lean"))
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    if args.mode == "exact":
        for name in ("check.py", "boundary.py", "boundary_audit.py"):
            run(name)
    elif args.workers < 1:
        parser.error("workers must be positive")
    else:
        lean_replay(args.workers)
