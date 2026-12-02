# The first fractional chamber optimum for eight-mark real Golomb rulers

**高坚果 · Research preprint · 1 December 2026**

The least length of a nonintegral vertex minimizing length in its own eight-mark chamber is **40**, six above the global optimum. Up to reflection there are 596 chambers with minimum at most 40. Exactly one has an optimal segment, with endpoints differing only in the seventh mark, at 31.5 and 32. The other 595 have singleton integral optimal faces.

[Read the paper (PDF)](paper/eight-mark-golomb.pdf) · [Editable LaTeX source](paper/eight-mark-golomb.tex) · [中文形式化验证过程](docs/formal-verification.zh.md)

**Further research, 2 December 2026.** The selected research notes develop the asymptotic dimension and structure of individually pinned optimal faces, and a separate construction of unique shortest rulers with prescribed length denominators. The collection includes proofs, exact examples, Lean sources and reproduction commands. [Research notes and verification guide](research/README.md)

## What is verified

| Claim | Evidence |
|---|---|
| The threshold is exactly 40 and minimizers strictly below it are unique | [End-to-end Lean statements](cases/golomb-gap/ExactThreshold.lean) and [actual axiom report](cases/golomb-gap/F8-Native-verification.txt) |
| The exceptional chamber's entire optimal face | [Lean proof of the segment](cases/golomb-gap/Proof.lean) |
| Counts by minimum and uniqueness of the exceptional chamber at 40 | [Exact enumeration](cases/golomb-gap/boundary.py) and [reverse traversal in physical coordinates](cases/golomb-gap/boundary_audit.py), using shared integer dual certificates |

## Reproduce

Run from this directory with Python 3.10+ and the standard library.

~~~sh
python reproduce.py exact
~~~

The expected chamber counts, up to reflection, are 1, 9, 14, 45, 78, 157 and 292 at lengths 34 through 40. The two fixed-endpoint searches each produce 56,464 representatives and 15,395 distinct orders. Compare the [fixed-endpoint results](cases/golomb-gap/boundary-result.json) and [audit output](cases/golomb-gap/boundary-audit.json).

To build the Lean theorems, make Lean 4.35.0 available as `lean` on PATH. The repository has a `lean-toolchain` pin for elan. All Lean imports are from the included sources and the Lean distribution.

~~~sh
lean --version
python reproduce.py lean --workers 4
~~~

The build generates 224 modules under `.tools/` and checks the two final statements. Kernel reduction checks the 14,281 local records. Native evaluation verifies the final finite table membership. In addition to the three standard foundational axioms, Lean reports `allLeaves._native.decide.ax_1_1` for each final statement. The full count of 292 chambers at the boundary is supported by the two exact computations.

## Paper and artifacts

Compile the editable source by running `xelatex eight-mark-golomb.tex` twice in `paper/` with a TeX distribution that includes xeCJK and Fandol fonts. The paper discusses Notik's eight-mark proximity question, covers the bounded enumeration and includes the six-row certificate proving the witness is chamber-optimal. [Notik's paper, §10](https://arxiv.org/abs/2611.22656v2)

The repository includes both certificate archives and the program that seeks dual weights with SciPy. Exact replay and Lean verification require no optimization library. Original exploratory code is included in [search.py](cases/golomb-gap/search.py). Codex assisted with the arguments, search and verification code, Lean development and manuscript drafting.
