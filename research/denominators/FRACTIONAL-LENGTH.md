# Strictly half-integral minimum chamber lengths in real Golomb rulers

高坚果 · Local research note · 1 December 2026

An anchored ruler has marks $0=x_0<\cdots<x_{n-1}$. Its positive distances must be at least one and distinct labelled distances must differ by at least one. A chamber fixes the increasing order of those labelled distances. Write $L^*(C)=\min_{x\in C}x_{n-1}$.

**Theorem.** For every $n\ge7$ there is a chamber on $n$ marks whose unique shortest ruler has length in $\mathbb Z+\tfrac12$. Seven is the first possible order. At seven marks the smallest strictly fractional chamber minimum is $105/2$. At eight marks an explicit example has length $101/2$.

This answers both parts of Q2 in Eriksson's version 1, §7, printed p. 15. The question concerns the denominator of the endpoint itself and asks for existence in every order from nine onward. The two starting tuples used here already appear in Notik's public data. The extension below preserves their endpoint denominator. The earlier single-mark extension $L\mapsto2L+1$ is in Eriksson's Theorem 1.4(a). [Eriksson, v1, pp. 5 and 15](https://airr.science/papers/ARR-2026-0AM2DRPZJN92WSR1/versions/v1/ARR-2026-0AM2DRPZJN92WSR1-v1.pdf#page=15) · [Notik, v2, §6](https://arxiv.org/pdf/2611.22656v2#page=5) · [Notik, versioned data](https://zenodo.org/records/24517733)

## Extension by two marks

Suppose $p=(0,\ldots,L)$ is the unique shortest ruler of its chamber. Append $z=2L+2$ and $w=3L+3$, in that physical order. List all old distances first, then $w-z=L+1$, then the distances $z-p_i$ in decreasing order of $i$, then the distances $w-p_i$ in the same order. These groups exhaust all pairs. The third group starts at $L+2$ and ends at $2L+2$. The fourth starts at $2L+3$. Successive entries within either group differ by an old intermark gap. This proves unit separation throughout.

For any competitor in this chamber, denote its old endpoint by $a$ and its two new marks by $u,v$. Reading the same comparisons gives
$$
 v-u\ge a+1,\qquad u-a\ge(v-u)+1.
$$
Consequently $v=a+(u-a)+(v-u)\ge3a+3\ge3L+3$. Equality requires $a=L,\ v-u=L+1,\ u-a=L+2$. The old chamber then fixes the entire prefix and these two equalities fix the appended marks. If $2L$ is an odd integer, $2w=3(2L)+6$ is odd. Thus one seed for each parity suffices.

More generally the extension takes an endpoint of reduced denominator $q$ to one of denominator $q/\gcd(q,3)$. Its iterates have lengths $3^s(L+3/2)-3/2$.

## Two public seeds and their certificates

Use doubled coordinates $P=2p$. Sort their labelled distances in increasing order, indexing them from zero. Let $A_0$ be the first distance as a linear form and $A_i$ the $i$-th distance minus its predecessor. Competitors in doubled coordinates satisfy $A_iX\ge2$ with the first mark fixed at zero. In the table each list of positive weights has common denominator two.

| Marks | Doubled coordinates $P$ | Tight row indices | Weight numerators |
|---|---|---|---|
| 7 | 0, 29, 47, 56, 63, 68, 105 | 1, 2, 5, 8, 11, 14 | 22, 25, 19, 15, 11, 13 |
| 8 | 0, 23, 48, 63, 81, 90, 94, 101 | 2, 3, 7, 9, 10, 14, 17 | 11, 21, 5, 9, 31, 13, 11 |

In each case the weighted row sum equals the last-coordinate functional. The designated rows have determinant $2$ in anchored mark coordinates and all attain equality at $P$. The lower bound therefore fixes every coordinate when attained. The seven-mark row comes from Notik's archive of nonintegral vertices. The eight-mark tuple comes from the chamber walk in the same archive. We reconstructed its certificate from its coordinates. [Seed certificates](./FractionalSeeds.lean)

For $n\le6$ Notik's exhaustive classification gives integral vertices. A nonempty optimal face is bounded because the ordered marks lie between zero and the fixed endpoint. It has a vertex, so its length is integral in these orders. Among Notik's 84 seven-mark nonintegral vertices, eight have strictly fractional length. All eight are certified unique minimizers. Their lengths are $105/2,111/2,119/2,123/2$, twice each when orientations are counted. Every chamber with fractional minimum must contain a nonintegral optimal vertex. These facts give the stated minimum $105/2$ and the lower-order exclusion. The eight-mark witness provides an upper bound on the corresponding eight-mark minimum. [Notik, §6](https://arxiv.org/pdf/2611.22656v2#page=5) · [Data v4](https://zenodo.org/records/24517733)
