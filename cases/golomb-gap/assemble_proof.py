"""Build and link persistent Lean modules for the complete eight-mark certificate book."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

from formal_table import HERE, ROOT, CERTS, statement

sys.path.insert(0, str(ROOT))
from math_agent import lean_binary, LEAN_PIN

MODULES = ("Cover", "Proof", "LinearCertificates", "CoverageBridge", "GapCoordinates",
           "Threshold", "VerifiedBook")


def put(path, text):
    payload = text.encode("utf-8")
    if not path.is_file() or path.read_bytes() != payload:
        path.write_bytes(payload)


def compile_module(directory, lean, module, env):
    name = module+".lean"
    command = [lean, "-DwarningAsError=true", "-o", str(directory/(module+".olean")), name]
    run = subprocess.run(command, cwd=directory, env=env, encoding="utf-8", capture_output=True)
    if run.returncode:
        raise RuntimeError(module+"\n"+(run.stderr+run.stdout)[-3500:])
    return run.stdout


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--workers", type=int, default=4)
    p.add_argument("--kernel", action="store_true",
                   help="Use kernel reduction for the final finite membership test (slower)")
    args = p.parse_args()
    lean = lean_binary()
    ver = subprocess.check_output([lean, "--version"], text=True).strip()
    if f"version {LEAN_PIN}," not in ver:
        raise ValueError(ver)
    # Separate build directories whenever any proof, generator or certificate changes.
    h = sha256(ver.encode())
    sources = {mod: (HERE/(mod+".lean")).read_text(encoding="utf-8") for mod in MODULES}
    for src in sources.values():
        h.update(src.encode())
    for name in ("assemble_proof.py", "formal_table.py", "global_check.py", "check.py", "cover.py"):
        h.update((HERE/name).read_bytes())
    h.update(CERTS.read_bytes())
    directory = ROOT/".tools"/("golomb-book-"+h.hexdigest()[:16])
    directory.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(directory))
    print("Build directory:",directory,flush=True)
    for mod, src in sources.items():
        put(directory/(mod+".lean"), src)
        if not (directory/(mod+".olean")).is_file():
            compile_module(directory, lean, mod, env)
    with gzip.open(CERTS,"rt",encoding="ascii") as f:
        records = json.load(f)
    ranges = list(range(0, len(records), 64))

    def batch(start):
        mod = f"Shard{start:05d}"
        if (directory/(mod+".olean")).is_file():
            return mod
        end = min(start+64,len(records))
        defs = [statement(i,records[i]).split("#print axioms")[0] for i in range(start,end)]
        values = ",".join(f"⟨o{i},@verdict{i}⟩" for i in range(start,end))
        src = ("import VerifiedBook\nopen RulerLP EightMark\nset_option maxRecDepth 20000\n"
               "set_option maxHeartbeats 0\n"+"\n".join(defs)+f"\ndef shard{start} : List Record := [{values}]\n")
        put(directory/(mod+".lean"),src)
        compile_module(directory,lean,mod,env)
        return mod

    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        shards = []
        for mod in pool.map(batch,ranges):
            shards.append(mod)
            if len(shards)%64 == 0:
                print("Saved proof modules:",len(shards),"/",len(ranges),flush=True)
    # Keep the two possible final trust bases visibly separate.
    tactic = "decide +kernel" if args.kernel else "decide +native"
    mod = "FinalKernel" if args.kernel else "FinalNative"
    groups = ",".join(f"shard{i}" for i in ranges)
    src = ("\n".join("import "+s for s in shards)+"\nopen EightMark RulerCover RulerLP Std Lean.Grind\n"
           "attribute [local instance] Semiring.natCast Ring.intCast\n"
           "set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n"
           f"def fullBook : Book := [{groups}].foldl (fun b g => g.foldl insertRecord b) ∅\n"
           f"theorem allLeaves : coversAll fullBook = true := by {tactic}\n"
           "theorem eightMarkThreshold {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] "
           "[IsLinearOrder R] [OrderedRing R] (x : Nat → R) (s : Separated 8 x) "
           "(zero : x 0=0) (short : x 7<40) (best : shortest x) : "
           "∀ j < 8, ∃ a : Int, x j = (a : R) :=\n"
           "  shortIntegralMarks (complete_of_covers fullBook allLeaves) x s zero short best\n"
           "#check eightMarkThreshold\n#print axioms eightMarkThreshold\n")
    put(directory/(mod+".lean"),src)
    print("Checking full search membership with",tactic,flush=True)
    output = compile_module(directory,lean,mod,env)
    if "'eightMarkThreshold' depends on axioms:" not in output or "sorryAx" in output:
        raise RuntimeError("missing or invalid final axiom report")
    put(directory/(mod+"-verification.txt"),ver+"\n"+output)
    print(output,flush=True)


if __name__ == "__main__":
    main()
