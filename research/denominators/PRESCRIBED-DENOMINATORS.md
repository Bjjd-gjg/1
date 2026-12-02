# Every prescribed denominator occurs as a unique minimum chamber length

高坚果 · Local research manuscript · 1 December 2026

For a real ruler $0=x_0<\cdots<x_{n-1}$, require positive labelled distances to be at least one and pairwise separated by at least one. A chamber fixes their increasing order and imposes these unit inequalities. The objective is $x_{n-1}$.

**Theorem.** For every integer $q\ge2$ and every sufficiently large number of marks (depending on $q$), some chamber has a unique shortest ruler whose total length, in lowest terms, has denominator exactly $q$. An interior mark can also realize $q$ in every sufficiently large order. The starting order of the length construction is $O(a+\operatorname{ord}_m(2)+1)$ for $q=2^a m$ with $m>1$ odd, and $O(a+1)$ for $m=1$. These are existence bounds on size.

Eriksson's Q3 asks about unique minimizers with unbounded or prescribed denominators. Here the endpoint itself can realize any denominator. The earlier dyadic construction supplies a starting ruler and a bound on general coordinate denominators. [Eriksson v1, §7, Q3](https://airr.science/papers/ARR-2026-0AM2DRPZJN92WSR1/versions/v1/ARR-2026-0AM2DRPZJN92WSR1-v1.pdf#page=15) · [Dyadic construction](./DYADIC-DENOMINATORS.md) · [Notik, chamber model](https://arxiv.org/pdf/2611.22656v2)

## 1. Preparing a rigid ruler with a specified length residue

Use centered coordinates in this section, with translation allowed. The old frame contains $-1,1$, and all its marks $x$ satisfy $|x|\ge1$. Both extreme marks are integral. Denote its right end by $R$, put $C=R+1$, and write $A=L+1$ for its length plus one. A single extension on the left adds a gap $L+1$ and replaces $A$ by $2A$. Uniqueness at the minimum is preserved because the old longest distance precedes the new gap. Two successive such extensions implement $A\mapsto4A$. A second available extension appends on the left, in order away from the old left endpoint, gaps $L+1,L+2,L+3$. It implements $A\mapsto4A+3$ and preserves uniqueness provided the old left end gap is at least 3. For completeness, the internal intervals of $h$ new gaps have lengths $S_h+hj$, where $S_h=hL+h(h+1)/2$ and $0\le j\le3-h$. The other new distances to the $h$-th new mark have the form $S_h+e$ where $3\le e\le L$ is a distance from the old end. Since $h(3-h)\le2$, all these distances are separated, and consecutive groups are separated by $S_{h+1}-S_h-L=h+1$. Shortness forces equality successively in the bounds on the ordered physical gaps and on the old length. [General block lemma](./GENERAL.md)

For $a=0$ start with the uniquely minimizing centered ruler $(-2,-1,1)$, so $A=4$ and $C=2$. For $a>0$ use the dyadic construction for $k=a$ and $t=4a+12$, retaining its centered coordinates. Its distinguished mark $b=Y/2^a$ has denominator $2^a$ and at least two units of clearance on its left. Indeed, the closest smaller mark is 1 and $Y=(3^{t+2}+1)/2$. Its left endpoint is integral, its right endpoint is $Y$, and its length plus one is $3^{t+2}-1$. Apply a single right extension before fixing $R$ to be the resulting right endpoint. The updated $A$ is nonzero modulo 3 and $C$ is nonzero modulo 3, because the previous $Y\equiv2\bmod3$ and the previous $A\equiv2\bmod3$. This step keeps $-1,1$ and the clearance at $b$.

Suppose $m>1$ is odd, let $k$ be the least integer at least 3 with $2^k\equiv1\bmod m$, and put $S=2^k-1$. Thus $m\mid S$, and $k\le3\operatorname{ord}_m(2)$. Add single left extensions until $A\ge2C+3$ and the old end gap is at least 3. We tune $A$ modulo $S$ to satisfy $A-C\equiv g\bmod S$ where $g=\pm S/m$. If $3\mid S$, choose the sign so $C+g\not\equiv0\bmod3$, and if necessary double $A$ once to give the same residue mod 3. Put $d=\gcd(3,S)$. Solve
$$
 3z\equiv C+g-A\pmod S,\qquad 0\le z<S/d.
$$
Write $z=\sum_i d_i4^i$ with digits $0\le d_i\le3$; digits with $i\ge k$ vanish. Perform $3k$ operations $A\mapsto4A+3e_j$, taking $j=3k-1,\ldots,0$, and choose $e_{i+vk}=1$ for the first $d_i$ values $v\in\{0,1,2\}$, zero otherwise. Because $4^k\equiv1\bmod S$, the final $A$ is congruent to the initial $A+3z$. Every operation uses at most three added marks and maintains a sufficient left end gap. The resulting bounded seed has all marks in $[C-A,R]$, so their absolute values are at most $A$.

## 2. An odd-denominator coordinate

Fix the tuned $A$. Let $h=12k$, $P=A2^h$ and $G=P-C$. Add $h+1$ single extensions on the left and then one on the right. The added left marks are $C-A2^i$ for $1\le i\le h+1$; at $i=0$ this is the seed's original left end. In particular $-G$ is now a mark. The new right endpoint is $R+2P$. Call the extended frame $B$. All extensions preserve uniqueness and integral endpoints. Insert
$$
 u_j=\frac{2^jG}{S},\qquad 0\le j\le k .
$$
They lie strictly between $R+1$ and $R+2P$, and $u_0-R\ge2$ by the chosen $h$. Since $k\mid h$, $G\equiv g\bmod S$ and $u_0$ has reduced denominator exactly $m$.

Once separation is established, rigidity follows from actual labelled distance comparisons. At a chamber minimum the outer frame is forced, since the new marks are internal and the constructed ruler attains the frame's objective. The distances from $-G$ to $-1$ and $1$ bracket $u_k-u_0=G$ by precisely one unit on each side. Hence its value is fixed. For every $j<k$, distances from $u_j$ to $1$ and $-1$ bracket $u_{j+1}-u_j$ in the same way. In any optimal competitor with centered inserted coordinates $v_j$ this gives $v_{j+1}=2v_j$ and $v_k-v_0=G$. Thus $Sv_0=G$ and every inserted mark is fixed.

### Complete separation check

It suffices to prove separation by at least one of any two different unordered sums of two marks, allowing a repeated summand. Equality or near equality of two distinct positive distances would give such a comparison by moving terms across. Unit positivity likewise follows by cancelling a shared summand. Conversely, an already valid frame has separated pair sums: after cancelling common entries or putting the extremes on one side, either the sum difference already dominates a mark gap or it compares two distinct positive distances.

Assign a formal coefficient $0$ to each frame mark and $2^j/S$ to $u_j$. Compare the two sums and call their signed coefficient difference $r$. If $r$ is nonintegral, it has odd reduced denominator dividing $S$. There are at most three frame entries. Each contributes either a bounded seed mark or a constant of magnitude $\le A$ and a signed power $A2^i$ from the outer frame. The $2P$ in the rightmost endpoint is one such power. Thus the signed sum difference is
$$
 A\left(2^hr+\sum_{\nu=1}^{\ell}\pm2^{i_\nu}\right)+E,\qquad
 \ell\le3,\qquad |E|\le6A,
$$
since $|r|\le2(1+1/S)<3$ and $G=P-C$. Set $w=k+5$. At least one of the four exponent bands $[jw,(j+1)w)$, $0\le j<4$, is empty. Set $H=(j+1)w\le h$. The terms of exponent $\ge H$, together with $2^hr$, have absolute sum at least $2^H/S$: on division by $2^H$ they are an integer plus $2^{h-H}r$, which still has a nontrivial odd denominator. The other powers have total magnitude at most $3\cdot2^{jw}$. Since $2^w/S>32$, the parenthesized expression has magnitude greater than 29, proving separation.

For integral $r$, classify the residue of each sum by multiplying its coefficient by $S$ modulo $S$. The frame has residue zero. The inserted marks have the distinct single-bit residues $2^0,\ldots,2^{k-1}$, with one additional representative of residue 1, namely $u_k=u_0+G$. A sum of two different nonzero residues is a binary word of weight two, strictly less than $S$ because $k\ge3$, and determines the two residues. Two equal residues give the next single bit cyclically. There are three cases.

* Residue zero occurs only for frame-frame sums. Their separation is already proved by frame feasibility.
* For a weight-two residue, two different realizations differ by $G$, since only residue 1 has two representatives.
* For a single bit, a sum is either a frame mark plus a representative of that bit, or the sum of two representatives of its predecessor. The first type against itself reduces to frame spacing or separation of $G$ from all signed frame differences. The second against itself differs by at least $G$ unless the unordered pair agrees. Between the two types, subtracting the chosen representative from the predecessor sum leaves 0, $G$ or $2G$. Indeed at bit 1 (residue $2$) the predecessor pair uses $u_0,u_k$; at bit 0 the twice-predecessor sum equals $u_k$; at the other bits ordinary doubling is exact. Thus it suffices that every frame mark has distance at least 1 from $0,G,2G$.

The frame contains no mark within distance less than 1 of zero. The only mark above $R$ is $R+2P>2G+1$, so it stays clear of $G$ and $2G$. For frame distances near $G$, a distance involving the rightmost endpoint is at least $2P$. Distances within the bounded seed are at most $A-1$. Distances between two left power marks are multiples of $A$, at distance at least one from $G=P-C$ since $0<C<A$. A distance between a bounded seed mark $x$ and an added left mark is $A2^i+x-C$. Its difference from $G$ is $A(2^i-2^h)+x$. For $i=h$ this has magnitude $|x|\ge1$. Otherwise $|2^i-2^h|\ge2^{h-1}$ and $|x|\le A$. This proves the required separations even when bounded seed marks are fractional.

## 3. Transferring an internal denominator to the length

Consider an anchored $n$-mark ruler $p$ which uniquely minimizes its chamber, with length $L$. For every competitor $y$ in that chamber and each mark $i$,
$$
 |y_i-p_i|\le K(y_{n-1}-L),\qquad K=3^{n-2}.
$$
To see this, form the cone of directions satisfying the inequalities active at $p$, deleting the anchored coordinate. Every nonzero cone direction increases the last coordinate: a sufficiently short positive step preserves all remaining inequalities, and a nonpositive change would contradict unique minimality. The slice at last coordinate one is bounded (an unbounded sequence, normalized in Euclidean norm, would give a nonzero direction of last coordinate zero). Its coordinate extrema occur at vertices. At each vertex, use the endpoint equation and $n-2$ independent active rows. Cramer's rule expresses every coordinate with integer denominator of absolute value at least one and numerator a minor of $n-2$ active rows. Every row is one edge incidence vector or the difference of two, hence has norm at most $2\sqrt2<3$. Hadamard's bound gives the stated $K$. Normalizing $y-p$ proves the claim. This argument applies also to fractional $p$.

Choose an interior mark $v$ with at least two units between it and its predecessor. Append $s=2n$ ordinary right extensions, with last endpoint $M=2^s(L+1)-1$, and finally append $W=2M-v+1$. The smallest new distance $W-M=M-v+1$ is one above $M-v$ and at least one below the next larger distance to $M$, by clearance. Distances to $M$ preserve the spacing of the preceding marks. Old distances not ending at $M$ have size at most $(M-1)/2<M-v$ since $s\ge3$ and $v\le L$. All other distances ending at $W$ exceed $M$ by at least one, and their mutual spacings are old mark gaps. This proves feasibility for the entire new order.

In any competitor write $L',M',v',W'$ for the corresponding coordinates. The inherited comparisons imply $M'\ge2^s(L'+1)-1$ and $W'\ge2M'-v'+1$. In the latter comparison the relevant labelled distances are $M'-v'$ and $W'-M'$. Therefore
$$
 W'-W\ge(2^{s+1}-K)(L'-L)\ge0 .
$$
The first coefficient is strictly positive. Equality forces the original ruler to be its unique optimum. It then fixes $M'$ and forces equality at every one of the $s$ ordinary extensions, as well as at the final comparison. The resulting ruler is the unique minimizer of its chamber.

## 4. Combining coprime parts

Translate section 2's integer left endpoint to zero. For $m>1$ apply section 3 first with $v=u_0$ in translated coordinates. Its predecessor is the frame mark $R$ before translation, and the full length before extension is integral. The new unique minimum length has reduced denominator $m$. If $a>0$, the retained dyadic mark $b$ still has denominator $2^a$ and the same left clearance. Apply section 3 to $b$. The new endpoint is $2^{s+1}(L+1)-1-b$ where $L$ has reduced odd denominator $m$. The first term retains denominator $m$ and subtracting a fraction of coprime denominator $2^a$ gives denominator exactly $2^a m$. For $m=1$ apply section 3 just once, to the dyadic seed at $b$. For $a=0$ just the odd step is required. A further ordinary extension retains the endpoint as an interior marked coordinate, and further extensions preserve it in every larger order.

The initial dyadic seed has $O(a+1)$ marks. At most a constant number of preliminary left doublings is needed since $R<A$. The tuning uses at most $9k$ marks, the outer frame uses $12k+2$, and the inserted sequence has $k+1$. With the default exponent each application of section 3 replaces $n$ by $3n+1$. For the last application, **every** $s\ge2n$ works. Increasing $s$ by one adds exactly one mark. In the odd-only and dyadic-only cases the old length in this final step is integral, and in the mixed case its denominator is odd. The argument for the reduced denominator is therefore unchanged for every such $s$, giving the endpoint conclusion at every larger order. The previous determinant estimate gives the lower bound $n\ge1+\log_2 q$.

## Reproduction

Run **python prescribed_denominator.py --lean** in this directory. The script constructs all coordinates, reanchors at zero and checks every labelled positive distance using integer arithmetic on a common scale. For each $q=2,\ldots,21$ it independently recomputes the reduced denominator of the endpoint. A second run with **--extra 3 2 6 7 12 15** verifies five examples after increasing the final order by three. The argument for uniqueness for the whole family is the proof above. [Implementation](./prescribed_denominator.py) · [Local replay](./prescribed-audit.json)

## A short fully formal example

The public Notik v4 chamber-walk data contain a thirteen-mark ruler of length $554/3$ with an interior mark $733/6$. Take its first thirteen coordinates from the list below, append the two ordinary extension marks $1111/3$ and $2225/3$, and use the last comparison of §3 at $733/6$. Two extensions suffice for this specific chamber, as the following direct certificate confirms. The complete sixteen-mark ruler in coordinates multiplied by six is
$$
 (0,124,158,216,268,384,398,630,733,1022,1062,1088,1108,2222,4450,8173).
$$
In physical coordinates all 120 positive labelled distances are unit-separated. A positive weighted sum of fifteen tight rows gives $6x_{15}\ge8173$. At equality these rows uniquely determine the fifteen free coordinates. Lean 4.35.0 checks the full edge permutation, primal feasibility, the lower bound and equality against all real competitors (the formal result applies to any linearly ordered field), and $\gcd(8173,6)=1$. The thirteen-mark prefix is credited to Notik. We do not need a uniqueness claim for the published prefix to verify the sixteen-mark result. [Notik v4 data](https://zenodo.org/records/24517733) · [SixEndpoint.lean](./SixEndpoint.lean)

Lean also checks the algebraic closed-chain and endpoint-transfer lemmas for arbitrary linearly ordered fields. The all-$q$ result has the mathematical proof in §§1–4. Its full frame construction, residue and separation classification, and the geometric stability argument have not yet been combined into a single Lean theorem. The two standalone Lean modules use kernel reduction for finite checks; the log reports propext, Classical.choice and Quot.sound. The literature check used the public Q3 wording, the cited records and indexed follow-ups on 1 December 2026. Priority and independent review remain open. [General Lean lemmas](./PrescribedCore.lean) · [Verification instructions](../README.md)
