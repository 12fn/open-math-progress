# Locating colourings of projective planes

Let $n=q^2+q+1$, and let $G$ be the point-line incidence graph of a finite projective plane of order $q$. Write $G_q$ for the field plane, as on p. 7 of [Araujo-Pardo, Cordero-Michel, González-Moreno and Hernando, v1](https://arxiv.org/pdf/2612.25442v1#page=7). All logarithms below are to base two.

**Theorem.** For every prime power $q\ge7$,
```math
\chi_L(G_q)\le\chi_{NL}(G_q)\le q.
```
For $q=2,3,4,5,7$ both parameters have the respective values $5,5,6,6,7$. In particular a universal $q+1$ bound including *all* prime powers would be false. For prime powers $q\ge23$ the bound improves to $\lfloor(q+1)/2\rfloor$. The requested range $q\ge6$ starts at 7 for prime powers.

For arbitrary finite projective planes, as $q\to\infty$, with $L=\log n$,
```math
L+2-O((\log q)/q)\ \le\ \chi_L(G)\ \le\ \chi_{NL}(G)
\ \le\ \lceil L\rceil+4\lceil\sqrt{L/2}\rceil+9.
```
In particular the leading coefficient of $\log q$ is 2. We give nonasymptotic inequalities below.

## 1. Signatures

Write $S(v)$ for the set of colours on the neighbours of $v$. A proper colouring $c$ is neighbour-locating (NL) exactly when $(c(v),S(v))$ is injective. This implies locating, since membership in $S(v)$ is detected by distance one. For locating, vertices of the same colour on the **same side** necessarily have distinct sets $S$. In fact distances to other classes are one for a hit, two for a miss if the class meets one's own side, and three otherwise. This follows from the unique join and meet axioms and the fact that a nonincident point and line are at distance three. If every colour is mixed (used on both sides), the same argument works across sides too. These observations also occur in Lemma 7 and the proof of Theorem 8 of the source.

On either side the neighbourhood sets are pairwise intersecting because any two vertices have a common neighbour. Within one own colour the sets omit that colour. On $d\ge1$ available symbols there are at most $2^{d-1}$ such distinct sets by pairing complements. We may test impossibility at exactly $k$ colours when $k\le 2n$. A locating colouring with fewer can be refined, as distances to a union are the minima of distances to its parts. The analogous statement for NL follows by projecting the refined symbols back.

## 2. A uniform pencil construction

This section alone, plus the finite witnesses, proves the upper bound $q$. The construction works in any plane for $q\ge76$. Put
```math
m=\lceil\log(q+1)\rceil,\qquad t=4m+1.
```
Then $10m+6\le q$. For $m\le7$ this follows from $q\ge76$. For $m\ge8$, $q\ge2^{m-1}\ge10m+6$ by induction starting at 8. In particular $t\le q$.

Fix a point $V$ and $t$ different lines $g_i$ through it. On each $`g_i\setminus\{V\}`$ put one independent fair bit at each point. Each of the $q^2$ lines off $V$ reads a word of length $t$ at its intersections with the $g_i$. Two such lines share at most one test point. Their chance of equality is at most $2^{1-t}$, so the expected number of colliding unordered pairs is at most $`q^2(q^2-1)2^{-t}<1`$. Choose bits without collisions. This can also be done deterministically by fixing one bit at a time to minimise the conditional expected number of collisions. Each pair probability is a product over rows, with factors given by equality of the two read bits, treating a common position as automatic. Change any all-zero row to all ones. This preserves every distinction.

Use one point colour per row for its ones. For the other lines of the pencil, assign distinct $m$-bit words. Give each such line's one-bits their corresponding colours from $m$ new colours, using distinct points off $V$ on the line. There is room since $m\le q$. Give $V$ its own colour and use one filler colour for all remaining points. The off-pencil lines read distinct row words. The pencil lines alone see the colour of $V$. Within the pencil the selected lines see their own row colours and the others read their assigned words. Thus **all lines** see distinct sets. Apply the dual construction independently to colour the lines, using disjoint palettes. This proves
```math
\chi_{NL}(G)\le 2(t+m+2)=10m+6\le q.
```
Unused palette symbols can be discarded. The Lean proof in `lean/` uses an equivalent counting argument on ordered pairs, with the field coordinates of the source.

For prime powers below 76, the files `certificates/q.txt` supply the colours directly. Their verification is described in §7. In particular the largest ratio of the certified palette size to $q$ for $`7\le q<76`$ is one.

### A stronger explicit bound by combining two pencils

The following strengthens the uniform result for $q\ge81$ without needing the asymptotic threshold of §3. Put
```math
m=\lceil\log(q+1)\rceil,\quad t=3m+1,\quad h=\lceil\log(q-t)\rceil.
```
We will obtain $t+2h+6\le (q+1)/2$. Indeed for $81\le q\le86$ we have $m=7$, $h=6$. From 87 through 127 use $h\le7$. For $m\ge8$, $q\ge2^{m-1}\ge10m+13$ by induction, and $h\le m$. In all cases $`t<q`$.

Choose an incident pair $V,\ell_\infty$. Call points off $\ell_\infty$ and lines off $V$ ordinary. Use $t$ distinct axes $g_i$ through $V$ other than $\ell_\infty$, and $t$ distinct centres $P_i$ on $\ell_\infty$ other than $V$. For each $i$ there is a bijection of ordinary points $x$ on $g_i$ with ordinary lines $xP_i$ through $P_i$. For each such pair toss an independent fair coin to decide which endpoint gets colour $i$. These test colours are proper since the only incidences between the two lists for $i$ are the paired ones. All lists on a given side are disjoint.

An ordinary line reads the $t$ test bits at its axis intersections. An ordinary point reads the $t$ test bits on its lines to the centres. These are exactly the test colours they see. All estimates of word probabilities concern one side at a time. On each side any two ordinary vertices share at most one read position.

Reserve $h$ further point-only colours to code the $q-t$ unselected lines through $V$ other than $\ell_\infty$. As in §2 choose distinct binary words and put one point of each indicated colour on the corresponding line, using distinct ordinary points. Use $h$ line-only colours dually for unselected centres. Make these choices in advance. No vertex on these lists could receive a test colour.

The following simultaneous conditions have positive probability.

* Both types of endpoint are used for every test colour. Failure probability is at most $2t2^{-q}$.
* Every triple of distinct ordinary vertices on a common side has at least two different test words. Its failure probability is at most $2^{3-2t}$ per triple. In each coordinate, equality of $d$ distinct coin reads costs a factor $2^{1-d}$. Compared with three fresh reads throughout, savings in the exponent are bounded by the number of shared positions summed over the three pairs. Thus total failure probability here is at most $`2\binom{q^2}{3}2^{3-2t}<2/3`$.
* Each list for a test colour on a common side already has distinct words, even before restricting to vertices chosen by the coins. Pairs on a single axis use no common read, since their join is through $V$ and passes through no centre. Dually the same holds in a single selected pencil. Total failure probability is at most $`2t\binom q2 2^{-t}<t/(2q)`$.
* The ordinary vertices assigned a common further colour have distinct words. Each such list has size at most $q$, so failure probability is at most $`2h\binom q2 2^{1-t}<h/q`$.

The last two estimates use $2^t\ge2(q+1)^3$. Their sum is at most $(5m+1)/(2q)\le1/4$ by the same ranges as above. Also $`2t2^{-q}<1/12`$ since $`t<q`$ and $2^q>24q$ for $q\ge81$ (by induction). Thus the sum of the failure bounds is below one.

Give $V$ and $\ell_\infty$ their own two distinct colours. Give the other nonordinary points one fresh colour and the other nonordinary lines another. These **two colours can also serve as the first of two fresh ordinary colours per side**, as follows. On each side distribute the remaining ordinary vertices within each test word injectively between the first and second fresh colours. All four are side-specific and separate from the test colours, codes and two singletons. This accounts for just six symbols beyond $t+2h$.

To check separation, the neighbours of each singleton alone see its colour, so an ordinary and a nonordinary vertex on the same side are distinguished. The $q$ lines through $V$ other than $\ell_\infty$ see either a unique test index or a unique supplementary code, and dually for the corresponding points. Ordinary vertices on the same side are distinguished within their colour by the conditions or the assignment. Opposite-side vertices of the same colour must be ordinary and have a test colour. Each sees at most $t$ neighbours with test colours and therefore sees a side-specific symbol, distinguishing the two. This proves the bound.

Combining with the verified witnesses at $23\le q\le79$ gives
```math
\chi_{NL}(G_q)\le \lfloor(q+1)/2\rfloor \qquad(q\ge23\text{ a prime power}).
```

## 3. Sharing the tests between sides

We now prove the sharper asymptotic upper bound. An important precedent is the use of paired point and line sets by [Blázsik and Nagy, §3](https://arxiv.org/pdf/1611.09637#page=5). Here we use a collection of incident flags in general position. The crucial economy is to allow a small multiplicity of each word on unmarked vertices. Only marked vertices of a common colour must already be separated.

Set $u=\lceil\sqrt{L/2}\rceil$ and $t=\lceil L\rceil+2u+9$. In this section $q$ is sufficiently large. Select $t$ incident flags $(P_i,g_i)$ with the following properties.

* The centres $P_i$ are distinct with no three collinear. No point outside the centres lies on three different joins $P_iP_j$.
* The dual assertions hold for the axes $g_i$.

To see existence, take independent uniform flags. The centres are independent uniform points, and the axes are marginally independent uniform lines. The probability of a centre repetition is at most $\binom t2/n$. For each triple of distinct indices the probability of distinct collinear centres is at most $(q+1)/n$. After excluding these degeneracies, any three joins concurrent away from the centres must use six distinct indices. For a fixed ordering of six indices, expose the first five. The meet of the first two joins must be different from the fifth centre, and the sixth centre must lie on the line through these last two points. The probability of the required nondegenerate event is at most $(q+1)/n$, without conditioning on the other flags. The same bounds hold dually. Thus the failure probability is $O(t^6/q)=o(1)$.

For index $i$, make eligible the lines through $P_i$ other than $g_i$ and the joins to other centres. Dually make eligible the points of $g_i$ other than $P_i$ and its intersections with other axes. Independently mark each eligible vertex with probability $1/2$, giving it colour $i$ if marked. Eligibility lists on a given side are disjoint. A point and a line eligible for the same index cannot be incident because that line meets $g_i$ only in $P_i$. No centre or axis is eligible. Each list contains at least $q+1-t$ vertices, so the chance any list has no mark is at most $`2t\,2^{-(q+1-t)}=o(1)`$.

Use as a vertex's word the indices of its marked neighbours. We detail the estimates for points. By duality they also hold for lines.

1. If no list is empty each centre has word $`\{i\}`$ for its own index. Indeed a line through two centres is ineligible. A noncentre $x$ reads at index $i$ the bit on $xP_i$ if eligible and zero otherwise. At most two axes contain $x$ and at most two joins of centres contain it, costing at most $2+2\cdot2=6$ indices. Its available bits are independent and fair. The probability that any noncentre sees at most one index is at most $n(t+1)2^{6-t}=o(1)$.
2. Two distinct noncentres have at most two common read positions (the line joining them contains at most two centres). Expose the first word. At least $t-8$ bits of the second are still independent and fair. The chance of equal words is at most $2^{8-t}$. Among points eligible for a common index there are at most $t\binom{q+1}{2}$ pairs to test, so the probability of any such equality is $o(1)$. This estimate uses all eligible pairs, irrespective of their eventual marks.
3. We bound the probability of a word with more than $u$ noncentre occurrences. Count ordered tuples of $u+1$ distinct noncentres with equal words. For a fixed prefix of length $j$ ($1\le j\le u$), expose all bits read so far. Except on the at most $jt$ lines from previous points to centres, the next point uses entirely fresh available bits. On those lines a new point still shares at most $2j$ positions with the prefix. For each realised history in which the previous words agree, the sum over possible next points of the conditional probabilities of matching the first word is at most
```math
B=2^{6-t}\left(n+ut(q+1)2^{2u}\right).
```
Here independence is only used for unexposed bits of a fixed extension. Summing over extensions and iterating bounds the expected tuple count by $nB^u$. Since $ut(q+1)2^{2u}/n=o(1)$, for large $q$ we have $B\le 2^{7-t}n$. Hence $nB^u\le 2^{L-2u^2-2u}\le2^{-2u}=o(1)$.

The union bound gives an outcome satisfying everything on both sides. On each side, colour unmarked vertices of any one word injectively from $u$ fresh symbols, reusing the same palette for every word on that side. Centres and axes cause no difficulty by step 1. Use separate fresh palettes for the two sides. This gives properness. Unmarked vertices of a common colour are distinguished by their words. Marked vertices of a common colour on one side are distinguished by step 2. Finally a marked vertex has at most $t$ marked neighbours since it is neither a centre nor an axis. It sees some fresh symbol since $q+1>t$. The two sides see disjoint fresh palettes, distinguishing opposite-side marked vertices. The total number of symbols is at most $t+2u$, as claimed.

This proof gives a finite procedure by enumeration, or by sampling and verifying. Its asymptotic threshold is unnecessary for §2 or for any certified order.

**Corollary on partition dimension.** If classes need not be independent, a resolving partition with $k$ classes still has $n\le k2^{k-1}$. For a fixed side and own class, each other distance has at most two possibilities, by §1. Since a locating colouring is resolving, the upper bound in this section applies too. It follows that $\mathrm{pd}(G)=(2+o(1))\log q$, answering [Blázsik–Nagy, Problem 4.2](https://arxiv.org/pdf/1611.09637#page=9) with constant 2.

## 4. A lower bound with an additive constant

For a locating colouring with $k$ colours we prove
```math
n\le 2^{k-2}+64kq.\qquad\text{(1)}
```
A refinement, for $n>5000kq$, is
```math
n\le 2^{k-2}+ kq\frac{n+72kq}{n-72kq}+4q.\qquad\text{(2)}
```
The important point is that the multiplicative factor $k$ from a naive signature count no longer multiplies the exponential.

For $x$ vertices on one side let $H$ be the number of vertices hit on the other side. Their incidence multiplicities $d_v$ have sum $(q+1)x$ and sum of squares $x(q+x)$, by counting ordered pairs with a common neighbour. Cauchy–Schwarz gives
```math
H\ge \frac{(q+1)^2x}{q+x},\qquad n-H\le \frac{q(n-x)}{q+x}.\qquad\text{(3)}
```

Call a colour large on a given side if used there at least $32q$ times. Write $a,b$ for the numbers large on the point and line sides respectively, interchanging the sides so $a\ge b$. At most $32kq$ vertices on either side have nonlarge own colour there. Every large point colour is missing at fewer than $n/33$ lines, and dually.

Suppose $`T=2^{k-2}<n`$, since otherwise there is nothing to prove. First we show that if $a\ge3$ then $n\le T+64kq$. For a line $v$, write $j(v)$ for the number of the $a$ large point colours missing in its signature. We have $\sum j(v)\le an/33$.

* If $3\le a\le7$, at most $7n/33$ lines miss any of them. Among lines with a large line colour there are at most $b2^{k-1-a}\le(3/4)T$ that see all of them. Each own class has $k-1-a$ free bits unless its own colour is required, in which case no word is possible. We used $2a/2^a\le3/4$.
* If $a\ge8$, use $1\le (1-2j/a)^4+8j/a$ by convexity. For a fixed own colour take all $2^{k-1}$ potential words omitting it. The mean of $(1-2j/a)^4$ over those words equals $(3a^2-2a)/a^4$. For $a$ independent fair signs this is the fourth moment of their average, by expanding and retaining the all-equal and two-pair terms. If the own colour is one of the $a$, one sign is fixed. The mean is unchanged by symmetry under simultaneous sign reversal. Since words within a class on one side are distinct, the total fourth-power contribution over large line classes is at most $b2^{k-1}3/a^2\le(3/4)T$. The linear term summed over all lines is at most $8n/33$.

In either case $n\le32kq+(3/4)T+8n/33$. Since $`8/33<1/4`$, this gives $n\le T+(128/3)kq$. If $b=0$, then $n\le32kq$ immediately. If $b=1$ the single large line class has at most $T$ vertices by complement pairing.

The remaining case is $a=b=2$. If $n\le T+64kq$ we have (1). Otherwise each of the two large classes on either side has size at most $T/2+2n/33$ by requiring both large opposite colours, with exceptions charged to misses. The other large class on its side then has size at least
```math
n-32kq-T/2-2n/33> n/3.
```
By (3) each large colour misses at most $2q$ on the opposite side. Counting the two large classes together now gives $n\le T+32kq+4q$, a contradiction. This finishes (1).

For precision, we derive (2) by slightly strengthening the preceding case analysis. Assume $n>5000kq$ and $`T<n`$. With the $32q$ threshold the argument for $a\ge3$ in fact gives $n\le32kq+3T/4+8n/33$. This inequality is impossible since $`32/5000+3/4+8/33<1`$. Both sides have at least one large colour. If $a=2$ and $b=1$, the single large line class has size at most $T/2+2n/33$ yet must have size at least $n-32kq$, impossible. Thus $`a=b\in\{1,2\}`$. If $a=b=2$, the same lower estimate $n-32kq-T/2-2n/33$ exceeds $n/3$ under this hypothesis. If $a=b=1$, the large classes also exceed $n/3$. Hence the large colours each miss at most $2q$.

Fix a nonlarge point colour $i$. Count lines seeing $i$. Apart from at most $32kq+4q$ exceptions they have one of $a$ large line colours and see all $a$ large point colours as well. Fixing these $a+1$ hits gives at most $a2^{k-2-a}=T/2$ such lines. Again a conflict with the own colour gives zero. Thus $H\le n/2+36kq$. Inequality (3) implies $x\le qH/(n-H)$, bounding the size of this point colour by $q(n+72kq)/(n-72kq)$. The same holds on the other side. The large point classes together contain at most $a2^{k-1-a}+4q=T+4q$ points. This proves (2) in the indicated large range.

Taking $k=\chi_L(G)=O(\log q)$ from §2, (1) yields $k\ge L+2-O((\log q)/q)$ by taking logarithms. In the same regime (2) gives $n\le2^{k-2}+kq+O(q)$.

## 5. Small orders and exact values

We detail the counting arguments so that the finite checks can also be reproduced from the formulas. A simple bound for both parameters is
```math
n\le 3k2^{k-4}\quad(k\ge3).\qquad\text{(4)}
```
If every colour is mixed then for one own colour the two sides give disjoint intersecting families on $k-1$ symbols. Each family has increasing closure of density at most $1/2$, since closure preserves intersection. Two increasing families of densities $p,r$ have intersection density at least $pr$. For completeness, induct on the number of bits, conditioning on the last bit. The average of the two conditional products exceeds or equals the product of the averages since the difference is $(p_1-p_0)(r_1-r_0)/4\ge0$. The zero-bit case is immediate. Thus the union has density at most $p+r-pr\le3/4$. Sum over $k$ colours and divide by two. This recovers the source's Theorem 6 count for NL.

If $s\ge1$ colours are point-only, points see at most $k-s$ symbols, or $k-s-1$ for mixed own classes. Thus $n\le (k+s)2^{k-s-2}\le(k+1)2^{k-3}$ by §1 and monotonicity in $s$. An empty set of available symbols gives zero vertices. The dual case is identical. This implies (4) for locating too. In particular (4) excludes all pairs in this list.
```math
(3,4),\ (5,5),\ (8,6),\ (9,6),\ (13,7).
```

### How many symbols are seen in total?

For any $x$ vertices on one side use the multiplicities from (3). For every $1\le j\le q+1$ sum $(d_v-j)(d_v-j-1)\ge0$ over hit vertices. We obtain
```math
H\ge f(x)=\max_{1\le j\le q+1}
\left\lceil\frac{2j(q+1)x-x(x-1)}{j(j+1)}\right\rceil.\qquad\text{(5)}
```
Write $W_d(x)$ for the sum of the largest $x$ subset sizes on $d$ symbols, with multiplicities $\binom di$. For size profiles $(x_i)$ and $(y_i)$ of point and line classes, the total $\sum_v |S(v)|$ is at least $\sum_i(f(x_i)+f(y_i))$ by counting each symbol's hits. If all colours are mixed, signatures for each own colour are distinct across the sides. Thus the total is at most the sum of the largest $2n$ entries among $k$ copies of the subset-size list on $k-1$ symbols.

Here are the two needed tables of $f(1),\ldots,f(2^{k-2})$.

| $(q,k)$ | entries |
|---|---|
| $(4,5)$ | 5, 9, 12, 14, 15, 15, 17, 18 |
| $(7,6)$ | 8, 15, 21, 26, 30, 33, 35, 36, 36, 39, 41, 42, 44, 45, 45, 46 |

For each row minimise the sum of $k$ entries with indices adding to $n$, allowing repetition. Equivalently start with $D_0(0)=0$, other entries infinite, and compute $D_{i+1}(s)=\min_x(D_i(s-x)+f(x))$ over the listed indices.

| $(q,k)$ | $D_k(n)$ | all minimisers up to order | total upper bound |
|---|---:|---|---:|
| $(4,5)$ | 57 | 1,1,6,6,7 | 114 |
| $(7,6)$ | 188 | 1,1,9,15,15,16 | 366 |

The checker `small.py` enumerates sorted tuples directly. For $q=7$ any pure colour would give $n\le56$, so both sides must use the mixed minimum or more, contradicting $376>366$. For $q=4$ equality would be necessary in the mixed case. Each side has three colours with at least six vertices, so some colour has at least twelve vertices overall. Equality in the upper bound uses only signatures of size at least two, and there are just eleven such subsets of four symbols. This excludes equality.

At $(4,5)$ two or more point-only colours already give $n\le14$ by the formula with $s=2$, and likewise dually. One of each leaves point capacity $8+3\cdot4=20$. Up to duality only one point-only colour and four mixed colours remain. Point sizes are then $x_0\le8$ and $x_1,\ldots,x_4\le4$, all positive, with sum 21. The four positive line sizes $y_i$ are at most 8 and sum to 21. The same finite minimisation gives
```math
\begin{aligned}
\min\left(f(x_0)-W_4(x_0)+\sum_{i=1}^4(f(x_i)-W_3(x_i))\right)&=13,\\
\min\sum_{i=1}^4(f(y_i)-W_4(y_i))&=-9.
\end{aligned}
```
For replication the lists $f-W_4$ and $f-W_3$ on the relevant ranges are respectively $(1,2,2,1,-1,-3,-3,-4)$ and $(2,4,5,5)$. The two displayed minima sum to a positive number, contradicting that the hit lower bound cannot exceed the sum of the per-side signature upper bounds. This proves both exclusions.

**A shorter calculation for 7.** This also lets the reader bypass the finite minimisation for the exact result within the requested range. For $1\le x\le16$ let $e=1$ if $x\ge9$ and zero otherwise. Using only $j=1,2$ in (5) gives
```math
H+22e\ge4x+4,\qquad 2H\ge3x+13+31e.
```
These follow entry by entry in the order-7 row above. Summing for the six point colours gives at least $4\cdot57+24-22\cdot3=186$ line signature entries if at most three point colours have $e=1$. If at least four do, the second inequality gives at least $(3\cdot57+78+124)/2>186$. Likewise points contribute at least 186, contradicting the combined 366 bound. The Lean verification uses this calculation.

For $q=2$ the small checker also includes an exhaustive verification of the source's lower bound. Use nonzero binary triples as points and line normals and zero dot product for incidence. Traverse vertices in alternating order of the two sides, taking each side in increasing binary order. At each step permit all existing colours and just the next unused colour up to four, omitting conflicts with assigned neighbours. This represents every proper colouring up to first-use renaming. At a leaf compute distances by breadth-first search and take minima for each class (unused slots constant). No leaf gives distinct codes. This finite check is included to delimit precisely the scope of the $q+1$ question.

## 6. A weighted test valid at any order

Fix $k\ge3$ and nonnegative integer weights $w_1\ge\cdots\ge w_k$. For each $i$ let $U_i(b)$ be the sum of the $b$ largest subset weights after deleting index $i$, including the empty subset in the list. Equal weights on different subsets give separate entries. Define
```math
D(z)=\sum_{i=1}^k \left[w_i f(z_i)-U_{k+1-i}(z_i)\right],
\quad 2^{k-2}\ge z_1\ge\cdots\ge z_k\ge0,\quad\sum_i z_i=n.\qquad\text{(6)}
```
A locating colouring requires $\min D\le0$.

Indeed, sort point counts $x_i$ in decreasing order, attaching weight $w_i$ to the corresponding symbol. By (5) the sum of weights of line signatures is at least $\sum w_i f(x_i)$. For lines of colour $i$ the upper bound is $U_i$ of their count by §1. For $`i<j`$, the $r$-th largest entry for $U_i$ is at most that for $U_j$ for every $r$, by the bijection replacing $j$ by $i$ when present. Consequently $U_j-U_i$ is nondecreasing. Exchanging two counts if necessary shows the largest possible total pairs the largest line counts with the last indices. Denote the independently sorted line counts by $y_i$. Thus $\sum w_i f(x_i)\le\sum U_{k+1-i}(y_i)$. Interchange the sides and reassign weights by line rank. Adding gives $D(x)+D(y)\le0$. Missing colours on either side cause no problem.

The file `certificates/rank.txt` specifies weights with strictly positive minima. For example, at order 11 the weights $(1,1,1,1,0,0,0)$ give minimum 13 and rule out seven colours. Each minimum is computed exactly by `rank.cpp`. For the last $r$ ranks, keep the minimum cost $B_r(b,s)$ for entries at most $b$ summing to $s$. Initialise $B_0(b,0)=0$ and other sums to infinity. For $i=k-r+1$ use
```math
B_r(b,s)=\min\left(B_r(b-1,s),\ B_{r-1}(b,s-b)+w_i f(b)-U_r(b)\right).
```
Invalid indices have infinite cost. This splits according to whether $z_i=b$, and includes $b=0$. Take $B_k(2^{k-2},n)$. The independent implementation computes (5) via balancing the degrees. With mass $M=(q+1)x$ on $b$ slots the least possible square sum is $(b-r)d^2+r(d+1)^2$ where $M=bd+r$, $`0\le r<b`$, by smoothing unequal entries. This equals the maximum of $(2j+1)M-j(j+1)b$ over integers $j\ge0$, attained at $j=d$. The least $b$ passing the comparison with $x(q+x)$ gives (5). Indeed for $x>0$, $j=q+1$ forces $b\ge x$ since $2(q+1)^2-x+1\ge(q+1)(q+2)$ for $x\le n$. Hence $d\le q+1$ at a candidate passing that constraint. The case $j=0$ contributes no constraint. For $x=0$ take zero.

## 7. Finite verification

Each field is represented by base-$`p`$ coefficient vectors, constant term first. The header $q,k,f$ specifies $q=p^d$, $k$ colours numbered from 0, and the polynomial $X^d+f(X)$ with $f(X)$ encoded by the integer $f$. The two rows list points and lines. Use position $qx+y$ for $(x,y)$, then directions in slope order and the vertical direction last. Use $qm+b$ for $y=mx+b$, then vertical lines in abscissa order and the line at infinity last.

The search used affine arithmetic. The separate verifier `check.py` computes multiplication by convolution and polynomial reduction. It checks every nonzero residue has an inverse, sufficient because this quotient is a commutative ring of order $q$. It normalises the homogeneous points $(x,y,1),(1,m,0),(0,1,0)$ and line covectors $(m,-1,b),(1,0,-x),(0,0,1)$, checking distinctness. For each covector it solves its kernel equation in the first nonzero coordinate, taking the other two coordinates to be $(1,t)$ for all $t$ and $(0,1)$. This exhausts projective solutions exactly once. It builds both adjacency lists, checks degrees, properness, colour range and injectivity using actual sets. The loop factors every integer in the finite range to ensure coverage. See [README.md](README.md) for the bounds, commands and trust boundary.
