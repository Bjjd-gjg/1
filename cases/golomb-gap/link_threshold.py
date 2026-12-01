"""Link the sharpness witness with a completed finite proof book, and save the axiom report."""

import argparse
import os
from pathlib import Path
import re
import subprocess

from assemble_proof import HERE, ROOT, LEAN_PIN, compile_module, lean_binary, put


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path, help="Build directory printed by assemble_proof.py")
    p.add_argument("--kernel", action="store_true")
    args = p.parse_args()
    directory = args.directory.resolve()
    if directory.parent != (ROOT/".tools").resolve() or not directory.name.startswith("golomb-book-"):
        raise ValueError("Expected a local Golomb proof book build directory")
    mode = "Kernel" if args.kernel else "Native"
    if not (directory/("Final"+mode+".olean")).is_file():
        raise ValueError("The final book module for this mode has not been built")
    lean = lean_binary()
    ver = subprocess.check_output([lean, "--version"], text=True).strip()
    if f"version {LEAN_PIN}," not in ver:
        raise ValueError(ver)
    env = dict(os.environ, LEAN_PATH=str(directory))
    for module in ("Sharpness", "ShortFace"):
        name = module+".lean"
        put(directory/name, (HERE/name).read_text(encoding="utf-8"))
        compile_module(directory, lean, module, env)
    source = (HERE/"ExactThreshold.lean").read_text(encoding="utf-8")
    source = source.replace("import FinalNative","import Final"+mode)
    name = "ExactThreshold"+mode
    put(directory/(name+".lean"),source)
    result = compile_module(directory, lean,name,env)
    basic = {"propext", "Classical.choice", "Quot.sound"}
    for theorem in ("F8_eq_40", "short_face_unique"):
        ax = re.findall(rf"^'EightMark\.{theorem}' depends on axioms:\s*\[([^\]]*)\]", result, re.M)
        if len(ax) != 1:
            raise ValueError(f"No final axiom report for {theorem}")
        actual = {name.strip() for name in ax[0].split(",")}
        allowed = basic if args.kernel else basic | {"allLeaves._native.decide.ax_1_1"}
        if not actual <= allowed:
            raise ValueError(f"Unexpected axioms for {theorem}: {actual-allowed}")
    log = ver+"\n"+result
    put(HERE/("F8-"+mode+"-verification.txt"),log)
    print(log)


if __name__ == "__main__":
    main()
