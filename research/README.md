# Optimal faces and denominators of real Golomb rulers

**高坚果 · Research notes and reproducible artifacts · 2 December 2026**

A ruler has real marks $0=x_0<\cdots<x_{n-1}$. Its positive pairwise distances are at least one and are separated from one another by at least one. Fixing the increasing order of all labelled distances defines a chamber. We minimize the last coordinate **within that chamber**. The two questions below concern different features of the resulting face of minimizers.

## How much collective motion can survive individual pinning?

Suppose two shortest rulers agree at all but one mark. If this always forces the two rulers to agree everywhere, call the optimal face *individually pinned*. An eight-mark example makes the distinction concrete. For one fixed distance order, the entire minimum face consists of

$$
(0,t,t+1,26,32,39,41,51),\qquad 3\le t\le4 .
$$

The moving pair has fixed width one. Either point fixes its partner, yet the pair can slide. The complete face and individual pinning in this example are verified in Lean. [Eight-mark example](optimal-faces/EightSlidingPair.lean)

Let $D(n)$ be the largest affine dimension of an individually pinned optimal face on $n$ marks. The main research direction is the following asymptotic formula, with absolute bounded error, for all sufficiently large $n$.

$$
D(n)=\frac{2(n-2)}3-\frac43\log_2 n+\frac23\log_2\log_2 n+O(1).
$$

The upper bound constrains positive dual certificates by the cycle space of a graph. A delayed midpoint construction matches it at every sufficiently large order. The finite check in the lower bound concerns distinct pair sums of the integer frame. The passage to every depth and the dimension bound for real competitors are mathematical arguments. All chambers attaining the maximum dimension have minimum length of order $n^2$. [Rank bound and Sidon triples](optimal-faces/PINNED-DIMENSION.md) · [Dual upper bound](optimal-faces/PINNED-LOG-COEFFICIENT.md) · [Matching construction and quadratic length](optimal-faces/PINNED-SECOND-ORDER.md)

There is also a structural consequence. At deficit $a=D(n)-d$, all but $O(\log n+a+1)$ marks can be partitioned into disjoint triples with two independent local degrees of freedom per triple. They share one pair of anchor marks at distance two whenever the decomposition has triples. In particular, at bounded deficit the **reduced length denominator** is bounded independently of $n$. [Stability argument](optimal-faces/PINNED-STABILITY.md) · [Denominator bound](optimal-faces/PINNED-ARITHMETIC.md)

## Which denominators can a unique shortest ruler have?

For each fixed $q\ge2$ and every $n\ge n_0(q)$ there is an $n$-mark chamber with a unique shortest ruler whose **total length** has reduced denominator exactly $q$. The construction first realizes an internal rational coordinate, then forces its denominator into the endpoint while preserving uniqueness. A related theorem gives exponential growth for the maximum denominator of an individual coordinate among unique chamber minimizers. The symbol $D(n)$ in the dyadic note refers to that coordinate denominator. [Prescribed endpoint theorem](denominators/PRESCRIBED-DENOMINATORS.md) · [Dyadic construction](denominators/DYADIC-DENOMINATORS.md) · [Half-integral length at every order from seven](denominators/FRACTIONAL-LENGTH.md)

Notik's published data supply the two small half-integral seeds and the thirteen-mark prefix of the sixteen-mark worked example. The notes credit these inputs and give the additional constructions and certificates. Beck, Bogart and Pham study the count of integer rulers of fixed length and its combinatorial reciprocity. The specific objects considered here are minimum faces and denominators of their minimizers. [Notik's chamber model](https://arxiv.org/abs/2611.22656v2) · [Notik's archived data](https://zenodo.org/records/24517733) · [Beck, Bogart and Pham](https://arxiv.org/abs/1110.6154)

## Reproduce the checks

From the repository root with Python 3.10 or newer, run the following commands. The second needs Lean 4.35.0 on PATH or its executable supplied with the option displayed by the script.

~~~sh
python -B research/verify.py exact
python -B research/verify.py lean
~~~

| Check | What it establishes |
|---|---|
| Integer frame and compressed equations | At 103 even depths, 822,352 unordered pair sums counted across the frames pass distinctness within each frame. The second computation rules out 94 compressed templates. |
| Four physical rulers | Full distance order and tight-row rank give dimensions 22, 50, 92 and 214. The largest example has 352 marks and 61,776 positive distances. These are dimensions in the specified chambers. |
| Prescribed denominators | Exact distance separation and reduced endpoint denominators for $q=2,\dots,21$, plus five examples with three extra marks. Uniqueness for the full family follows from the written argument. |
| Lean | The command builds the selected modules in a fresh directory and prints their declarations and reported axioms. These include the eight-mark example, the half-integral family, a denominator-six example and local ingredients of the dimension theorem. The two finite table modules report a native-evaluation axiom. |

The release build completed all twelve Lean modules. [Declarations and axiom output](lean-verification.txt)

The two general theorems are presented as research manuscripts with written proofs. Their full statements have yet to be formalized end to end. Independent assessment of the proofs and publication priority is open. Codex assisted with the arguments, implementation, formalization and preparation of this edition.
