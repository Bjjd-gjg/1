# Exponential coordinate denominators in unique chamber minimizers of real Golomb rulers

高坚果 · Local research note · 1 December 2026

An anchored ruler has marks $0=x_0<\cdots<x_{n-1}$. All positive labelled distances are at least one and differ from one another by at least one. Fixing their order specifies a closed polyhedron, called a chamber. Let $D(n)$ be the largest reduced denominator of an individual mark of a unique shortest ruler in an $n$-mark chamber, whenever such a chamber exists.

**Theorem.** For each integer $k\ge1$, some unique chamber minimizer on $9k+28$ marks has an interior mark of reduced denominator exactly $2^k$. For $n\ge37$,
$$
 2^{\lfloor(n-28)/9\rfloor}\le D(n)\le 2^{n-1}.
$$
Thus $\log D(n)=\Theta(n)$. The constructed rulers have integer total length. This answers the unbounded-denominator part of Eriksson's Q3. The [general construction](./PRESCRIBED-DENOMINATORS.md) treats every prescribed denominator. [Eriksson v1, §7, Q3, printed p. 15](https://airr.science/papers/ARR-2026-0AM2DRPZJN92WSR1/versions/v1/ARR-2026-0AM2DRPZJN92WSR1-v1.pdf#page=15)

## 1. A uniquely minimizing integer ruler

Use coordinates relative to a temporary origin. Start with $B_0=\{-2,-1,1\}$, of length $L_0=3$. It is rigid up to translation at its chamber minimum: the two increasing adjacent distances must be at least 1 and 2. From a unique minimizer of length $L$, appending marks at $2L+2$ and $3L+3$ measured from its left end gives a unique minimizer of length $3L+3$. This follows by ordering the old distances, the new gap $L+1$, and then the two increasing lists of distances to the new endpoints. The two comparisons at the old endpoint force the total to be at least $3L+3$, with equality fixing both appended points. Reflection gives the same operation on the left. [Full proof and Lean source](./FRACTIONAL-LENGTH.md)

Keep the rightmost mark at 1 and apply the reflected operation $t=4k+12$ times. At step $r$ append on the left the two coordinates $1-(2L_{r-1}+2)$ and $1-(3L_{r-1}+3)$. Then $L_r=(3^{r+2}-3)/2$. Write $B=B_t$, $T=3^{t+2}$, and put $Y=L_t+2=(T+1)/2$. Appending $Y$ on the right of $B$ is the single-mark extension with gap $L_t+1$. Its order places all old distances before the new ones. Thus its length is at least $2L_t+1$ with equality fixing the old frame and $Y$ up to translation. Since $t$ is even, $T\equiv1\bmod4$ and $Y$ is an odd integer. [Single-mark proof](./GENERAL.md)

## 2. Inserting the dyadic marks

Let $q_j=2^{-j}$ for $0\le j\le k$. Take
$$
 X=B\cup\{q_jY:0\le j\le k\}.
$$
All added marks exceed 1. The complete ruler has $3+2t+k+1=9k+28$ marks. We prove its separation below. Assuming separation for the moment, set $u_j=q_jY$. In the complete distance order we find
$$
 u_j-1,\qquad u_{j-1}-u_j=u_j,\qquad u_j+1 \qquad(1\le j\le k).
$$
These are distances to the old mark $+1$, to the previous mark $u_{j-1}$, and to the old mark $-1$, respectively. Any same-order competitor contains a copy of the frame constraints on the outer endpoints, so its total length is at least the frame optimum. The displayed construction reaches that length. At equality the frame is fixed after translation. If the varying inserted coordinates are $v_j$ in the centered coordinates, the two comparisons give $v_j\le v_{j-1}-v_j\le v_j$. Starting from $v_0=Y$ this forces the entire ladder. Translating the integral left endpoint to zero preserves the reduced denominator $2^k$ of $u_k$.

## 3. An integer estimate excluding near collisions

Put $D=2^k$ and $b=k+3$. For any old mark $x\in B$,
$$
 2x=c+a3^h,\qquad |c|\le5,\quad |a|\le2,\quad 0\le h\le t+2.
$$
Indeed the original doubled marks are $-4,-2,2$. At step $r\ge1$, the two added values in doubled coordinates are $4-2\cdot3^{r+1}$ and $5-3^{r+2}$.

**Sparse estimate.** If $r$ is a noninteger rational with denominator dividing $D$ and $|r|\le1$, then for at most three terms $a_\nu3^{h_\nu}$ as above,
$$
 \left|Tr+\sum_\nu a_\nu3^{h_\nu}\right|\ge21.
$$
Of the four disjoint exponent intervals $[jb,(j+1)b)$ for $j=0,1,2,3$, one is empty. Put $H=(j+1)b$. Split off the terms with $h_\nu\ge H$. After division by $3^H$ their contribution plus $Tr/3^H$ is an integer plus $3^{t+2-H}r$. The exponent is nonnegative. Multiplication by an odd integer preserves the even reduced denominator of $r$, so the absolute value of this rational is at least $1/D$. The high part therefore has absolute value at least $3^H/D$. The low terms have total absolute value at most $6\cdot3^{jb}$. Subtracting the two bounds gives at least $3^{jb}(3^b/D-6)\ge21$, since $3^{k+3}\ge27\cdot2^k$.

## 4. All pairs of distances

There are three types of positive distance. Their coefficients of $Y$ are respectively $0$ for a pair internal to $B$, $q_i$ for a mixed pair $q_iY-x$ with $x\in B$, and $q_a-q_b$ for a pair of inserted marks with $a<b$. The latter type includes pairs involving $Y=q_0Y$. We may also compare a positive distance with zero by assigning zero coefficient and zero old contribution to that reference value.

For two distances with coefficient difference $r$ nonintegral, at most three old mark occurrences contribute. Twice the distance difference is $Tr+\sum a_\nu3^{h_\nu}+e$ where $|e|\le |r|+3\cdot5\le16$. The sparse estimate gives absolute value at least $21-16=5$ in doubled coordinates.

All coefficients lie in $[0,1]$. If two distinct coefficients differ by an integer they are 0 and 1. Such comparisons (including the reference zero) involve only the already feasible frame $B\cup\{Y\}$. If the two coefficients agree, the following exhausts the possibilities.

* Two old distances are already separated. Two mixed distances with the same coefficient have the same right endpoint, so their difference in absolute value is the distance between distinct old marks.
* Distances $q_a-q_b=2^{-b}(2^{b-a}-1)$ have odd numerator in reduced form. Equal values imply the same $b$ and then the same $a$, hence the very same labelled pair.
* A mixed and a pure coefficient agree exactly when $q_a-q_b=q_i$. Reduced denominators give $i=b$ and then $a=b-1$. The actual distance difference has magnitude $|x|\ge1$, since every old mark lies in $\{\ldots,-2,-1,1\}$.

Positivity and unit spacing now hold for the entire ruler, completing the construction and the uniqueness proof.

## 5. Exponential growth bounds

The usual single-mark extension retains all the old anchored coordinates and uniqueness, hence propagates the lower bound to every intermediate order. For the upper bound take a unique chamber optimum. It is a vertex. In the $n-1$ anchored coordinates choose $n-1$ independent tight rows, each with right side 1. Every row is either one oriented edge-incidence vector or the difference of two such vectors. Expand the determinant by multilinearity into at most $2^{n-1}$ determinants of reduced incidence matrices. Each is $0$ or $\pm1$. Indeed a cycle gives dependent rows, and an acyclic choice of $n-1$ edges on $n$ vertices forms a tree whose determinant has absolute value one by deleting non-anchor leaves. A zero summand also contributes zero. Cramer's rule now bounds each reduced denominator by $2^{n-1}$. This bound also applies to chamber vertices which are not unique minimizers.
