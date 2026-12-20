# Proofs for the even number of copies and odd matching size

Throughout, $a\ge2$ is even, $b\ge3$ is odd and $m\ge2$.
Put $N=ab$, $q=N(2m+1)$. A copy has a matching of size $b$, with
endpoints $u_i,v_i$, and $m$ additional vertices $x_j$, each joined to
all endpoints. We call the latter edges spokes. We use the convention of
Lau and Shiu, [arXiv:2410.17674](https://arxiv.org/abs/2410.17674),
including their application to disjoint unions. Label all edges of all
copies bijectively from $1$ through $q$. The sum at a vertex is its
colour and adjacent colours must differ. Write $\chi$ for the minimum
number of colours. A triangle gives $\chi\ge3$.

The [classification table](RESULT.md) lists the ranges proved
below. Use Sections 1–2 for the exclusions and four-colour upper
bound. For three colours use Sections 3, 5 and 6 when $m$ is even,
and Section 4 or the templates of Sections 7, 9, 11 and 12 when
$m$ is odd. Section 8 characterizes the aggregate relaxation and
Section 10 gives structural restrictions and an exponential exact
test. The optional appendix in Section 13 treats $b=1$ separately.

## 1. Obstructions

The type argument and the case $m=b$ come from [the earlier report](../REPORT.md),
section 3. Suppose three colours suffice. In each copy all $x_j$ have the
same colour $t$, the type, since they see both ends of a matching edge.
Each matching edge sees the other two colours on its ends. If the three
colours sum to $T$ and the mean matching label in this copy is $p_t$,
the spokes sum to $mt$ and counting at the matching endpoints gives
$$2bp_t=bT-(b+m)t.$$
In particular the sum of labels of the copy is $(bT+(m-b)t)/2$.
Its average over copies is $b(2m+1)(q+1)/2$, a strict half-integer.
Consequently there are at least two types and $m=b$ is impossible.

For odd $m$, $T$ is even by the first identity. Thus with $t_i$ the
individual copy types,
$$(m-b)\sum_i t_i=ab((2m+1)(q+1)-T).$$
The factor in parentheses is odd. Hence the largest power of two dividing
$m-b$ must divide $a$ (assuming $m\ne b$). This already excludes
$(a,b,m)=(2,3,7)$. For even $m$, the first identity forces all types
to have the parity of $T$.

### A bound using all copies

Write $p,X$ for the mean matching label and mean type over the graph,
$L,H$ for the least and greatest types, and $c=2b/(b+m)$. Then
$$X=b(q+1)-\frac bm\left(p-\frac{q+1}2\right),\qquad
 L\ge X-c(q-p),\quad H\le X+c(p-1).$$
The equality counts the labels once and the inequalities follow by
subtracting the first identity above from its average and using
$1\le p_t\le q$. In each copy choose one endpoint of each matching edge
whose colour is a type of some other copy. This is possible even when
all three colours occur as types. The $N$ selected vertices have disjoint
sets of incident edges, so their mean colour $Y$ satisfies
$$L\le Y\le H,\qquad
 Y_-:=\frac{(m+1)(N(m+1)+1)}2\le Y\le
 Y_+:=\frac{(m+1)(2q+1-N(m+1))}2.$$

If $m<b$, then $c\le b/m$ and
$$L\ge b(q+1)-b(q-1)/(2m) > 3(m+1)q/4.$$
But $Y_+/(m+1)=3q/4+1/2-N/4<3q/4$.

For $m>b$, put $d=c-b/m>0$. The possible range of $p$ is contained in
$[p_-,p_+]=[(N+1)/2,q-(N-1)/2]$. Let $X(p)$ denote the affine function above.
It follows that
$$L\ge X(p_+)-c(N-1)/2-dq,\qquad
 H\le X(p_-)+c(N-1)/2+dq.$$
The two margins before these errors are
$$X(p_+)-Y_+=\frac{N((4b-3m-4)m-1)+2b-m-1}2,$$
$$Y_--X(p_-)=\frac{N(m+1)(m+1-4b)+m+1-2b}2.$$
If $4b-3m\ge5$, then $m\ge9$, $b/m>3/4$ and
$d=(b/m)(m-b)/(m+b)<1/7$. The first margin exceeds $N(m-1)/2$,
which exceeds $N(1/2+(2m+1)/7)$. Thus $L>Y_+$.
If $m\ge4b$, then $c\le2/5$ and $d\le3/20$ since
$x(1-x)/(1+x)$ increases on $[0,1/4]$. The second margin exceeds
$N(m+1)/2>N(1/5+3(2m+1)/20)$, so $H<Y_-$.
All these cases are impossible.

When $a=2$, the two types must be different. Choosing the exchanged
type in each copy gives $Y=X$. Thus $m=4b-1$ is also impossible in
this case since $Y_- - X(p_-)=b>0$.

## 2. Four colours always suffice

We give the labelling first and then prove the required permutation
lemma. Rows correspond to matching edges, in groups of $b$ for copies.
Ranks are zero based. The centred value of rank $t$ in a list of length
$N$ is $t^*=t-(N-1)/2$. A block of $N$ consecutive integers indexed
by a permutation of the ranks gives labels equal to the block mean
plus the centred ranks.

Use matching labels $1+t$ where $t$ runs over all ranks. Put
$K=(2m+2)N+1$. Pair the remaining blocks of length $N$ from outside in.
In column $j=0,\ldots,m-1$ the lower block starts at $(j+1)N+1$ and
the upper at $(2m-j)N+1$. Their means sum to $K$.
Initially give the lower block to $u$, the upper to $v$.

**Odd $m$.** Arrange the path ranks so each group has centred sum
$\pm1/2$. To see how, for any $h$ form triples of ranks
$$i,\quad (i+\lfloor h/2\rfloor)\bmod h,\quad
 h-1-(2i\bmod h)-[h\text{ even and }i\ge h/2],\quad 0\le i<h.$$
Each position is a permutation. For even $h$ the last position lists
the odds descending then the evens descending. Splitting at the wrap
of the second position shows the centred sum is zero for odd $h$
and $\pm1/2$ for even $h$. Use $h=a$ and add $0,a,2a$ respectively.
For the remaining $b-3$ positions take successive pairs of blocks of
size $a$ in opposite orders. This preserves the claimed centred sum
since the block means average to $(N-1)/2$.

On both sides use centred ranks $-t^*,t^*,-t^*,\ldots,-t^*$.
Thus each matching endpoint has zero total rank deviation including
its matching label. Every column sum in each copy is $bK\pm1$.

**Even $m$.** The lemma below supplies permutations $t,R,S$, in groups
of size $b$, satisfying
$$\sum_{\rm group}(t^*+R^*)=\sum_{\rm group}(R^*-S^*)=0,
\qquad t+R-2S=\pm D,$$
where $D=1$ or $3$ is fixed. In column 0 use ranks $t,R$ at $u,v$.
In columns 1 through $m-2$ use alternately $(t,N-1-t)$ and its
reverse. Split the last two blocks into odds and evens instead, using
$$mN+1+2(N-1-t),\qquad mN+2+2(N-1-S).$$
These have deviations $-2t^*,-2S^*$ from their respective means.
All column sums in each copy are $bK$ by the two group conditions.
The total deviations including the matching edge are zero at $u$ and
$\pm D$ at $v$.

**Separation.** In both constructions let $U,V$ be the endpoint means,
so $U+V=N+1+mK$. Initially
$$2U=(m+1)^2N+m+1+[m\text{ even}]\,(N-1).$$
If either mean lies within 3 of $bK$, exchange the two blocks of
column $m-2$ keeping the rank assignments (add $3N$ on the lower
side and subtract it on the upper). For $m=2$ this step is never
needed since $b\ge3$ and $V=(16N+4)/2$ while $bK\ge18N+3$.
For $m\ge3$ the original gap $V-U=m^2N-[m\text{ even}]\,(N-1)$
is at least $9N$. Hence after the possible exchange both means are
more than 3 from $bK$ and their gap exceeds 3. All adjacencies are
proper and there are exactly four colours. Both signs occur since
the deviations sum to zero. Every label is used once by the block
and permutation descriptions.

### Permutation lemma for even $m$

We prove the assertion about $t,R,S$ used above. The finite arrays
in [ranks.py](ranks.py) are part of this proof. Their entries are
small enough to check by hand. The independent test in
[test.py](test.py) also checks them directly.

If $a/2$ is odd, use the triple construction for odd $h=a/2$ above
with the same extension by pairs. It partitions the ranks of length
$N/2$ into $h$ groups of size $b$ with zero centred sum. For each
group make two copies, indexed by $s=0,1$. Replace a rank $x$ with
$(2x+s,2x+1-s,2x+1-s)$. These are permutations in each position,
$t+R-2S=2s-1$, and $t^*+R^*$ is four times the old centred rank.
This gives $D=1$.

Suppose $4\mid a$. We use $D=3$. First construct groups of three for
$3a$ ranks. To extend to $b$, insert these ranks in the middle of the
$N$ ranks, translating all three entries equally. The unused lower
ranks are a multiple of four in number. On each successive four use
the list of triples
$$B=((0,1,2),(1,2,3),(2,3,1),(3,0,0))$$
translated to the block. Give each group $(b-3)/2$ such triples and
the reflections of those triples in the centre of all $N$ ranks.
Each position in $B$ is a permutation and $|t+R-2S|=3$. Translation
and reflection preserve this absolute value and the reflected pairs
cancel in both group equations.

Here is the construction of groups of three. A template of width $w$
has $w$ groups, each with one triple from each of three intervals of
length $w$. In local ranks $0,\ldots,w-1$ the following properties
are checked by substitution.

* In each interval, each of the three coordinates is a permutation.
* Every triple has $|t+R-2S|=3$.
* Within each group the sums of $t+R$ and of $R-S$ are $3(w-1)$
  and zero respectively.

Use the following finite tables, specified by their literal arrays and
index rules in ranks.py. For $w=4$ take `four(0,0,0)`, i.e. the three
cyclic shifts of the first three entries of $B$, then three copies
of the fourth. For $w=8,16$ take `base8()` and `base16()`.
When translating to actual ranks, it suffices that the three interval
centres sum to three times the centre of the entire list, by the
last property. In particular, if $a=wh$ for odd $h$, split the ranks
into three successive bands of $h$ intervals each. Use the odd
triple construction of order $h$ to select one interval from each
band, numbering within each band from zero. Their indices have
constant sum, giving exactly the required centres.

It remains to give the groups when $32\mid a$. Put $M=3a$ and
$n=a/8-1$, odd and at least 3. Reserve the first six ranks, the
middle twelve and the last six. For these use the first eight groups
in `split(a)` in ranks.py. The first six groups take one triple per
interval, the last two use only the middle. For the direct check one
may take $M=24$, since increasing $M$ just moves the first and last
intervals symmetrically apart relative to the middle. At $M=24$ each
coordinate exhausts the 24 ranks, each group has sums $69,0$ for
$t+R,R-S$, and each triple gives absolute difference 3.

The remaining ranks are intervals of length four whose centres, after
subtracting the overall centre and dividing by four, are
$$\pm2,\pm3,\ldots,\pm(3n+1).$$
Partition these indices into triples of sum zero and use the width
four template on each. For this partition take a permutation $v$ of
$0,\ldots,2n-1$ with displacements exactly
$\pm2,\ldots,\pm(n+1)$. The triples
$$(v(u)-u,\ n+2+u,\ -n-2-v(u))$$
do the job.

For completeness, here is a direct interval check of the permutation
in `runs(n)`. For $n=3$ use displacements $(4,2,3,-2,-4,-3)$.
Otherwise write $n=4t+1$ or $4t+3$, $t\ge1$. The triples $(x,y,k)$
of that function, numbered from zero, send $x+i$ to $y+k-1-i$ for
$0\le i<k$. Their displacement lists run in steps of two from
$y-x-k+1$ to $y-x+k-1$ when sorted. Zero lengths are allowed.

* For $4t+1$ the source intervals in order
  $(0,8,1,2,9,3,4,5,6,7)$ and target intervals in order
  $(1,9,0,5,8,6,3,2,7,4)$ abut from 0 to $2n$ exclusive.
  In increasing absolute value, the positive evens come from
  $(0,8,2)$, positive odds from $(3,4)$, negative evens from
  $(1,6)$ and negative odds from $(7,9,5)$. Substitution gives
  $2,4,\ldots,4t+2$ and $3,5,\ldots,4t+1$ in each sign.
* For $4t+3$ the last seven runs reverse the directions of the
  first seven. The source order is
  $(0,4,1,5,6,8,7,13,2,11,3,12,10,9)$, giving the same tiling
  for source and target. The positive evens come from $(3,0,5)$
  and the positive odds from $(1,6,2,4)$, giving
  $2,4,\ldots,4t+4$ and $3,5,\ldots,4t+3$. Reversing gives
  the negative lists.

This proves the permutation lemma, and thus the unconditional
upper bound $\chi\le4$.

## 3. Three sums for even $m$ and $b\ge31$

Suppose $4b-4\le3m$ and $m\le4b-2$. The construction is in
[even.py](even.py). We first label in coordinates with the $N$
smallest labels on the matching. When $m<2b$, complement every
label at the end by subtracting it from $q+1$.

In these coordinates write
$$K=(2m+2)N+1,\quad p=(N+1)/2,\quad P=(b+m)/2,$$
and put $\gamma=(m+1-2b)(q+1)$ if complementing, zero otherwise.
Use $a/2$ pairs of copies with signs $s=+1,-1$.
Our targets at $x,u,v$ respectively are
$$bK+s,\qquad bK+\gamma-s,\qquad
2p+mK-bK-\gamma.$$
Complementing changes a sum $y$ at degree $d$ to $d(q+1)-y$.
Thus after the optional complement the first two sums exchange roles
between copies. The third differs from both. Indeed in final coordinates
let $K_f$ be $K$ or $2mN+1$ and $p_f$ be $p$ or $q+1-p$, according as
we keep or complement. The difference of the third sum from $bK_f$
is $2p_f+(m-2b)K_f$. This exceeds 1 when $m\ge2b$.
For $m=2b-2$ it equals $N-1$, and for $m\le2b-4$ it is less than $-1$.

Use the pairs of blocks of Section 2, now numbered from the middle
outwards by $j=0,\ldots,m-1$. Moving the upper block to $u$ instead
of the lower increases the $u$ mean by $(2j+1)N$. The required
increase $F$ from the all-lower choice, including the matching, satisfies
$$2F=\begin{cases}
 N((3m+4-4b)m+1)+m+1-2b & (m<2b),\\
 N(m+1)(4b-m-1)+2b-m-1 & (m\ge2b).
\end{cases}$$
Write $F=JN+w$, $0\le w<N$. Here $w=(N-|m+1-2b|)/2$
is a strict half-integer between $1/2$ and $(N-1)/2$ inclusive.
Indeed the coefficient of $N$ in $2F$ is odd, and the constant term
is negative and has absolute value at most $2b-1\le N-1$.
For $m<2b$,
$J=m(3m+4-4b)/2$, either zero or at least $m$, and at most
$m(m+2)/2$. For $m\ge2b$, $m/2\le J\le(m^2-2)/2$.
Thus $J$ is a sum of distinct members of $3,5,\ldots,2m-1$.
Indeed $3,5,\ldots,13$ cover the interval $[7,41]$ by subset sums
and adding successive odds extends the upper end by each new term
since the two intervals overlap. Flip the corresponding whole blocks.

### Fifteen columns with a prescribed total

In the central pair of blocks use local ranks $0,\ldots,2N-1$.
Start with complementary pairs $(i,2N-1-i)$ at $u,v$, for $0\le i<N$.
Swap within some rows for an increase $Nw$ in total at $u$. This is
possible using a set of odd differences forming at most two runs of
consecutive odds. In detail, take the smallest nonnegative $k$ of
parity $Nw$ such that $k(2N-k)\ge Nw$. To prove $k^2\le Nw$, note that
$k\le N/2+2$ by the upper bound on $w$ and
$(k-2)(2N-k+2)\ge k^2$ for $4\le k\le N/2+2$, $N\ge62$
(the quadratic difference is concave with positive endpoint values).
Smaller $k$ work since $Nw\ge N/2$. Raise the first $k$ positive odds uniformly
by the largest even increment that fits, then raise the largest few
by 2 to reach $Nw$. The maximum is at most $2N-1$ by the choice of $k$.

The resulting $u$ deviations from their new mean form a zero-sum
integer vector $g$ of length $N$. In fourteen other columns use centred
rank permutations on the $u$ side summing to $-g$, and their negatives
on the $v$ side. To justify this, subtract from $-g$ a centred
permutation in the same sorted order. Since the entries were distinct
with span at most $2N-1$, the residual has span at most $N$.
Repeat to obtain an integer residual $z$ of span at most $N-1$
(the two sorted entries at distance $i\ge1$ now differ by a value
between $-i$ and $N-i$). Order $z$ with partial sums kept between
$\min z$ and $\max z$ by taking the opposite sign to the current
sum. On the cyclic list, the successive partial sums on outgoing
edges, with a common integer subtracted, lie in $[-N/2,N/2]$.
Their outgoing minus incoming differences give $z$. Split the
even cycle into two matchings and each matching into three parts of
size at most $\lceil N/6\rceil$. For each part use the difference
of two permutations, transposing on each edge a pair of ranks at
the required absolute distance with the appropriate orientation.
Zero transfers need no transposition. When choosing a pair for
distance $d>0$ fewer than $N/3$ ranks have been used in this part.
There are $N-d$ candidate pairs. If $d\le N/3$ fewer than $2N/3$
are ruled out since a rank is in at most two pairs. If $d>N/3$,
only $N-2d$ ranks belong to two pairs, so fewer than $N/3+N-2d<N-d$
pairs are ruled out. Thus greedy placement works. Unused ranks
cancel. A difference is a sum of two centred permutations since
negation preserves the centred list. This gives the remaining twelve
permutations.

Each of these fifteen columns has row totals $K$. In each column
choose $a/2$ disjoint pairs of rows with consecutive $u$ labels,
using new rows for every column. Start with the central column.
Its $u$ set has at most five intervals by the two-run construction,
so it supplies enough pairs. Later at most $14a$ rows have been
used, ruling out at most $28a$ of the $N-1$ consecutive pairs in
the current block. A greedy choice of a pair removes at most three.
Assign the lower row of each pair to a positive copy and the higher
to its negative partner, one pair per pair of copies per column.
Make these the corresponding first fifteen rows of each copy.
Fill the other row positions arbitrarily. Exchange the two $u$
labels of each chosen pair. Thus each column now sums to $bK+s$
within a copy. Over these fifteen columns the deviations from the
block means (including the new means for the central pair) sum to
$s$ at the first fifteen $u$ positions and zero everywhere else.

### A grouped permutation

We next construct a centred permutation of length $N$ with prescribed
group sums.
The required sums are $s x$, $x$ a strict half-integer.
We may mark $d=0,2$ or $4$ row positions per group, requiring at
each marked position that the positive copy have a rank one less
than its negative partner. Assume $|x+d/2|\le P$.

Use the outer $ad$ ranks for the marks. For each two marks of a
copy pair use two adjacent low ranks and their two reflections.
Give the smaller in each adjacent pair to the positive copy, for
a total deviation of $-1$. This leaves $ah$ central ranks with
$h=b-d$, target $y=x+d/2$. For $a=2$ choose $h$ out of $2h$ with
centred sum $y$, possible since $|y|\le P\le h^2/2$ and the sums
range by units between the extremes. To attain any increase from
the smallest $h$ ranks, divide it by $h$, shift all by the quotient
and the largest ranks by one more according to the remainder.

For $a=2r\ge4$ use the middle $3a$ ranks in the triple construction
of Section 2 with parameter $a$. Assign groups so that the positive
copies have sum $e=\pm1/2$ with $y-e$ even, the negatives the opposite.
There are $r(h-3)$ low ranks left and their reflections. Use $2r$
disjoint pairs of low ranks with directed difference $(y-e)/2$,
two per copy pair. For $(i,j)$ give $j$ and the reflection of $i$
to the positive copy and $i$ and the reflection of $j$ to the negative.
This adds $y-e$ in total to each positive group. For a nonzero
distance, the number of candidates is at least
$r(b-7)-(5b+1)/4\ge4r$ for $b\ge31$, $r\ge2$. At any fixed distance
the pairs form paths so we can take at least half disjoint.
For zero correction skip this step. Fill remaining slots by
complementary pairs.

### The remaining columns

Choose a matching rank permutation $t$ with centred group sums
$-sP$ by the auxiliary construction. In the $l=m-15$ remaining
columns start with $-t^*$ on the $u$ side of the first and finish
with $-t^*$ on the $v$ side of the last. The still empty positions
are links between successive columns, on side $v$ between 1 and 2,
on $u$ between 2 and 3, and so on. Each link uses opposite centred
permutations, with an optional change on the $u$ links.

Make a list of all $b$ positions followed by the first fifteen once
more. Distribute this list in consecutive chunks of four, with a final
two if needed, on successive $u$ links. No chunk repeats a position
and there is room since $2(m-16)\ge b+15$. All other links have
empty chunks. If the link from column $j$ has $d$ marks in its
chunk and $e$ marks in earlier chunks, use the grouped permutation
with $x=j+e-P$ at its first end and these marks. Here
$0\le j+e+d/2\le m+b=2P$. At the second end use its negative
and exchange the ranks between paired copies at the marks. The
two entries on a link now sum to $-s$ at each mark in centred
coordinates, and zero elsewhere.

The first incoming group sum is $sP$ and each outgoing group sum
is $s(j+e-P)$. Thus each column has total deviation $s$, including
the last since $l+b+15=2P$. At each endpoint the matching deviation
cancels. The links and the fifteen earlier columns together give
$-s$ at every $u$ and zero at every $v$. This verifies the three
targets and completes the construction.

## 4. Odd $m$ for sufficiently large matching size

Use the following sufficient thresholds and constants. The two
rows with $m=4b-1$ form the boundary. The first row is the interior. All three rows assume the candidate conditions given below.

| Range | Lower bound on $b$ | $L$ | $C$ | $Z$ |
|---|---:|---:|---:|---:|
| $m\le4b-3$ | 900 | 8 | 14 | unused |
| $m=4b-1,\ a\ge6$ | 900 | 32 | 34 | 4 |
| $m=4b-1,\ a=4$ | 2900 | 128 | 130 | 17 |

The auxiliary [arithmetic checker](constantcheck.py) checks the
numerical margins with rational arithmetic. We use the following rearrangement twice. If equal-size
groups need small changes to their sums with zero total change, order
the groups so that partial sums of the changes stay small. A transfer
across each successive boundary equal to the partial sum, from the
next group to the previous one (with sign), effects the changes.
As in Section 3 choose a nonpositive next change when the sum is
positive, a nonnegative one otherwise.

Assume
$$m>b,\qquad 3m\ge4b-4,\qquad m\le4b-1,\qquad
 D=2^{v_2(m-b)}\mid a,$$
and exclude $a=2,m=4b-1$. Throughout this section we assume
$m$ is odd, so $D\ge2$. We use the same complement convention and
$K,\gamma$ as in Section 3. All sums until the final complement
refer to the preliminary labelling.

### 4.1. Targets

Let $p_0=(N+1)/2$. Choose $z$ and two distinct integer types $t_i$
(one for each copy $i$, with repetitions) of mean $X=bK-bz$,
and put $p=p_0+mz$. We require mean matching label
$$p_i=p-\frac{b+m}{2b}(t_i-X)$$
in copy $i$. Write $T_2$ for the sum of the two different types.
At $u,v$ respectively require the sums
$$U_i=\gamma+T_2-t_i,\qquad V=2p+mX/b-(\gamma+T_2-X).$$
Then $b(U_i+V)-2bp_i=mt_i$.

For $m\le4b-3$ take $z=1/D$, splitting the types between
$\lfloor X\rfloor$ and $\lceil X\rceil$ to attain the mean.
Both are needed since $b$ is odd. This is possible since $aX$ is
integral. For $m=4b-1$ take $f=1/a\le1/4$ and
$$z=Z+\lceil4a/b\rceil+1/D.$$
Set $\epsilon=0.10$ for $a\ge6$ and $\epsilon=0.05$ for $a=4$.
Let $\delta$ be the least integer congruent to $aX$ modulo $a$ with
$(1-2f)\delta\ge b(z+1+\epsilon)$. Give one copy type $X+(1-f)\delta$
and all others $X-f\delta$. These are integers since $f=1/a$.
Here $bz\le(Z+1.5)b+4a$, and $\delta<b(z+1+\epsilon)/(1-2f)+a$.
At the boundary $p_i\ge p_0$ even at the high type. Indeed
$$\frac{b+m}{2b}(1-f)\delta
 < 2.5\frac{1-f}{1-2f}b(z+1+\epsilon)+2.5a < (4b-1)z.$$
For $a=4$ use $(1-f)/(1-2f)=1.5$ and $z\ge17$, and for $a\ge6$
use $(1-f)/(1-2f)\le1.25$ and $z\ge4+4a/b$.
For later estimates the following entries are upper bounds
in the same order as the first table. In the interior use $mz\le N$
and $|p_i-p|<2.5$. At the boundary use the bounds just given
and $p_i\le p+2.5f\delta$.

| Range | $bz/N$ | $mz/N$ | $\delta/N$ | $(p_i-p_0)/N$ |
|---|---:|---:|---:|---:|
| Interior | 0.25 | 1 | unused | $1+2.5/N$ |
| Boundary $a\ge6$ | 0.93 | 3.7 | 1.67 | 4.5 |
| Boundary $a=4$ | 4.63 | 19 | 10 | 27 |

The target $V$ is integral because $(m-b)z$ is an odd integer.
Indeed $V=2p_0+(m+b)K+(m-b)z-\gamma-T_2$.
Likewise $2bp_i=2bp_0+b(m-b)z-(b+m)(t_i-bK)$ is even.
After the optional complement the $u$ sums are the exchanged types.
To check separation, in final coordinates put $K_f,p_f$ as in
Section 3, with $p_f$ based on $p_0$ before the displacement $mz$.
With $z=0$ and both types hypothetically equal to $bK$, the third
sum minus the common final type is
$2p_f+(m-2b)K_f$. For $m\ge2b+1$ the value exceeds $mN$
since $K_f>mN$. For $m=2b-1$ the difference
is $(2m+1)N$, and for $m\le2b-3$ it is at most $(-2m+1)N-2$.
The actual types move by less than $18N$ and $V$ moves by less
than $100N$ by its formula. This leaves the three colours distinct.

### 4.2. Setting the totals of blocks

Use the initial matching block $1,\ldots,N$ and the $m$ lower and
$m$ upper spoke blocks paired as before. Number the matching block 0
and the lower blocks $1,\ldots,m$ in increasing order of labels.
An original block centre always means its original arithmetic mean.
Put $W=CN$.
Every label in a block after the following operations will be within
$W$ of the original centre of that block. We will keep more than
$0.60N$ original labels there, and many columns will keep more
than $0.993N$ on both sides.

Increase the matching total by $Nmz$ and decrease each lower total
by $Nz$. For the boundary between blocks $j-1,j$ the required
amount moving left is $E_j=(m-j+1)Nz$, an integer.
Extend the list by zeros to a multiple of $L$. At scale $L$
partition it into consecutive chunks of $L$ boundaries. Then
repeatedly bisect all chunks until reaching scale 1. Process
the scales in descending order. For a chunk of $l$ boundaries
ending at $j$, let $E$ be the smallest amount still required
in it. Plan $\lfloor E/(lN)\rfloor$ swaps of equal local ranks
between blocks $j-l,j$. Each contributes $lN$ across every
boundary in the chunk. If the chunk includes a boundary beyond
$m$, its minimum is zero and no swap is planned there.

Here are the counts. At the largest scale a block participates
in at most $2mz/L$ swaps. Within a parent chunk of length $2l$
the minimum remaining amount after processing it is below $2lN$
and successive amounts differ by at most $Nz$ since all earlier
subtractions were uniform within the parent. Each half-chunk
therefore needs at most $2+2z$ swaps at the new scale. At most
two such chunks use any particular block. Finally each boundary
has an integer remainder $0\le r<N$. If $r>0$ realize this by
swapping rank $N-1$ on the left with rank $r-1$ on the right.
Execute these remainder swaps first. They never conflict.

Counting all scales, fewer than $0.40N$ entries in any block
are used, since
$$2mz/L+2(2+2z)\log_2 L+2 < 0.40N.$$
Here and below substitute the tables in 4.1 and
$z\le Z+1.5+4a/b$ on the boundary. In an odd-numbered block
only length-one swaps occur, costing at most $2(2+2z)+2<0.007N$
entries.

Protect the quadruples
$$r,\quad N/2-1-r,\quad N/2+r,\quad N-1-r,
\qquad 0\le r<\lfloor N/8\rfloor$$
of local ranks from all operations except the remainder swaps.
The two unprotected intervals each have length at least $N/4$.
In each interval give each scale its own band of consecutive ranks
of length $\lceil mz/L\rceil+6$ at the largest scale and
$\lceil2+2z\rceil+6$ at each smaller one. These lengths fit by
$$mz/L+(2+2z)\log_2 L+7(1+\log_2 L)<N/4.$$
For a fixed scale alternate the two intervals on successive chunks,
starting with the lower. In the band omit ranks used by remainder
swaps at either end, and at block 0 also omit reflections of ranks
used there by a remainder swap. These omissions cost at most six
places. Choose the required equal-rank swaps from the rest.
All swaps are disjoint by construction. All changes in the matching
block other than the possible remainder use ranks below $N/2$,
so the original reflection of every changed rank in that block
stays in place.

The total of each column pair is now $aX$. Start with the lower
blocks at $u$. The increase needed in the mean of the $u$ sums is
$$F=F_0+T_2-2X-bz,$$
where $F_0$ is given by the formula for $F$ in Section 3, now
evaluated at odd $m$. Indeed the changes to the lower blocks and
the matching cancel in this mean. In the interior $|T_2-2X|<1$.
At the boundary $F_0=-b$ and
$$F=(1-2f)\delta-bz-b,$$
so $b\epsilon\le F<b\epsilon+a$ by the choice of $\delta$.

The original differences of block means are $GN$ for odd $G$
from 1 through $2m-1$. Designate a tuning column, choosing
$G$ from $11,13$ in the interior or $3,5$ at the boundary.
In each case choose one whose lower block number is odd, possible since the two choices are consecutive blocks.
In the interior put $J=\lfloor F/N-1.25\rfloor$.
To see that $m/3<J<0.7m^2$ by the displayed margin formula,
for $m<2b$ use $1\le3m+4-4b\le m+2$,
and for $m>2b$ use $2\le4b-m-1\le m-2$.
Write $J$ as a sum of distinct positive odds through $2m-1$
omitting $G$. For example the first four positive odds cover
$[3,13]$ by subset sums, and each further permitted odd extends
the interval to three below the new total, by overlap, even at
the skipped odd. Exchange whole sides of the chosen columns.
Each contributes its odd weight times $N$ plus $z$ to the mean.
Since the number exchanged is at most $\sqrt J<0.84m$,
the remaining increase $R$ is between $0.41N$ and $2.25N$ in the
interior, using $mz\le N$ there. At the boundary exchange no
whole blocks and put $R=F$.

In the tuning column exchange labels between the two sides for
a total increase $NR$ on the lower side. This is integral by the
integer targets. Use $k$ swaps where $k$ is nearest to $R/G$.
Use differences $GN+d_i$ with $\sum_i d_i=NR-kGN$, distributing
this signed remainder as evenly as possible. Hence
$|d_i|\le GN/(2k)+1$.
In the interior $0.41N/13-1/2\le k<0.205N$. This gives
$|d_i|<0.117N$, improving to $0.031N$ when $k\ge0.12N$.
At the boundary $b\epsilon/5-1/2\le k<0.01N$ and $|d_i|<0.19N$.
Here use $b\ge900$ with $\epsilon=0.10$ and $b\ge2900$ with
$\epsilon=0.05$, respectively.

For each $d_i$ choose two original ranks, in the same unprotected
interval, at that signed offset. There are at least $N/2-2|d_i|$
choices over the two intervals. Fewer than $0.007N+2k$ are ruled
out by missing or already selected ranks. The displayed bounds give
strict room in each of the two interior cases and at the boundary.
This proves the block assertions including the $W$ bound. In
particular in every column the combined total remains $aX$ and the
global $u$ total is correct.

### 4.3. Required sums within copies

For each column $j$ let $M_j$ be the total in the block assigned
to side $u$. We prescribe integer totals $A_{ij}$ for the $b$ labels
of this block in copy $i$. Require column totals $M_j$ and row
totals $b(U_i-p_i)$. Start with
$$A'_{ij}=M_j/a+\frac{b}{m}(U_i-p_i-\operatorname{mean}_h(U_h-p_h)).$$
These margins agree by construction. Round every entry to its floor
or ceiling preserving margins. To justify this, draw a bipartite
edge for each fractional entry between its row and column. Nonisolated
vertices have degree at least two by integrality of the margins.
On an even cycle increase and decrease alternately until a floor
or ceiling is hit. Repeat until all entries are integral.
Prescribe $t_i-A_{ij}$ on the other side. These have the correct
totals in every block and at the $v$ side of each copy by 4.1.

In each spoke block the copy targets differ from their block's
mean copy total by less than $12N$. Indeed before rounding the two
deviations are $(m-b)(t_i-X)/(2m)$ and $(m+b)(t_i-X)/(2m)$.
Add at most 1 for rounding. In the interior $|t_i-X|<1$ and at
the boundary it is less than $12N$, with $(m+b)/(2m)<0.7$ there.
Outside the tuning column every copy target also differs from
$bc$ by less than $18N$, where $c$ is the original block centre,
since the change in mean copy total is at most $bz<5.5N$.
This $18N$ bound can be replaced by $N$ in the interior and by
$3N$ when $a\ge6$ on the boundary, by the same formulas and the
table in 4.1.
In the tuning column the partial exchange changes mean copy
totals by $\pm bR$, and we use only the bound relative to the
actual mean there.

### 4.4. Partitioning blocks between copies

Within each copy split its $b$ rows into three classes of odd
sizes differing by at most two. Let $K'=3C/2$ and $P=3K'+31$.
For each unordered pair of classes reserve $P$ disjoint pairs of
columns, all from columns with odd-numbered lower block, excluding
the tuning column. Use the same schedule in all copies and on both
sides. There is room since $6P=27C+186\le(m-1)/2$ in all three
ranges by $3m\ge4b-4$ and the two boundary rows of the first table.
In each designated pair of columns the rows of the corresponding
two classes will be filled later. Call these the reserved rows.
Their count $h$ per copy is even, $0.665b<h<0.669b$ since $|h-2b/3|\le4/3$.
Other columns have $h=0$.

There are two kinds of designated pairs of columns per pair
of classes. Use $3K'$ for full steps and 31 for remainders as
explained in 4.5. On each side of each designated pair set
aside the same symmetric set of $ah$ original local ranks in
both blocks, all still present. Symmetry refers to
$x\mapsto N-1-x$. Write $I$ for an interval of
$\lfloor0.135N\rfloor$ ranks in the lower half. Avoid $I$ and
its reflection in the set-aside ranks, as follows.

* For full steps let $I$ end at $N/2-1$. Include all available
  symmetric pairs in the first and last $\lfloor0.33N\rfloor$
  positions.
* For remainders let $I$ start at 0. Include all available symmetric
  pairs in the middle $2\lfloor0.325N\rfloor$ positions.

These requirements fit since $ah>0.665N$, and the symmetric set
can be completed since at most $0.27N$ positions are in the
forbidden intervals and fewer than $0.028N$ are excluded by the
two blocks and reflection. In each copy the reserved slots will
be filled by $h/2$ complementary pairs, contributing exactly $hc$
for a block with original centre $c$. We can thus allocate these
ranks to copies after filling all the other slots.

We use the following elementary procedure. Keep a stock of $as$
still available original ranks in complementary pairs, $s$ even.
Initially budget $s$ entries summing to $sc$ per copy. Distribute
other available labels in batches of $a$, one per copy in reverse
order of the current partial sums. Each batch maintains spread at
most the largest batch range, by adding oppositely ordered lists.
The corrections needed relative to this budget sum to zero. Order
the copies by the partial sum rule at the start of this section.
Thus the required transfers across boundaries are bounded in magnitude
by the maximum correction. Split each transfer into small signed
integer transfers, of the same sign. For each nonzero small transfer
take two ranks at the desired distance in the stock, from distinct
complementary pairs. Give one pair to each copy involved, then
exchange the two selected ranks in the appropriate direction.
Finally fill the rest of the stock by complementary pairs.
With at most $k$ small transfers per boundary, we use at most
$4k$ slots in any copy and at most $4ka$ stock ranks altogether.

* For spoke blocks without reservations take $0.488b\le s\le0.492b$.
  Include $\lfloor0.119N\rfloor$ intact protected quadruples in
  the stock. Also include the first rank $r$ and its reflection
  for every other intact protected quadruple. This takes at most
  $2(0.125+0.119)N=0.488N$ ranks. At most two quadruples have
  lost an entry to remainder swaps, so both requirements fit.
  Complete the stock with further protected complementary pairs
  since $4(\lfloor N/8\rfloor-2)>0.492N$.

  Sort the nonstock labels before taking batches. Each batch has
  range at most $W$. Indeed at least $(0.60-0.492)N>a$ untouched
  labels remain outside the stock. No batch can contain labels
  both above and below the original block. The furthest block of
  origin is at distance at most $C-1$ blocks, including tuning.
  Thus each correction has magnitude at most $W+12N$ by 4.3.
  Split each transfer into at most $2C+24$ steps of length $N/2$
  and a remainder smaller than $N/2$. On the boundary with $a\ge6$,
  use the sharper bound $2C+3$ on full steps. Indeed the deviation
  from the mean copy total in 4.3 is at most $0.63\delta+1<1.1N$
  there, so each transfer is at most $W+1.1N$.

  Do the remainders first, each in at most eight
  steps of size at most $\lfloor0.064N\rfloor$. Use rank pairs
  in the first $\lfloor N/8\rfloor$ positions. For any positive
  required distance there are at least $0.061N-1$ candidates before
  losses. At most two positions there are unavailable due to damaged
  quadruples. At most $16a$ have been used so far, with each loss
  precluding at most two candidate pairs. There is strict room,
  and these pairs cannot be complementary. The long steps can now
  each use one intact quadruple since
  $\lfloor0.119N\rfloor-32a>Ja$, with $J=2C+3$ on the boundary
  for $a\ge6$ and $J=2C+24$ otherwise. Also
  $4(2C+32)<s$ in each range.
* For spoke blocks with reservations take $0.28b\le s\le0.29b$.
  For each complementary pair still present with a member in $I$,
  include the entire pair. This fits since
  at least $(1-0.014-0.669)N$ symmetric ranks are available.
  Sort as before. The batch range is at most $2N$ since only
  adjacent swaps affected the block and
  $(0.993-0.669-0.29)N>a$. Each correction is at most
  $2N+2$ in the interior, $3.1N$ at the boundary for $a\ge6$,
  and $7N$ at the boundary for $a=4$. Indeed the deviation from
  the block mean at the boundary is at most
  $0.63(1-f)\delta+1$ by 4.3. Use steps of length
  $d=\lfloor\lambda N\rfloor$ plus one shorter remainder, using
  $\lambda=0.067$ on the boundary for $a\ge6$ and $0.06$ otherwise. The upper
  bounds $J$ for the number of full steps per boundary are
  34, 47 and 118 respectively.
  We have $4(J+1)<0.28b$. The first two consecutive subintervals
  of length $d$ in $I$ provide $d$ disjoint pairs at that distance.
  Do the shorter remainders first, taking any available pair in
  $I$. Let $\rho=0.011$ on the boundary for $a\ge6$ and $0.014$
  otherwise. Fewer than $\rho N$ ranks in $I$ are missing when
  requiring both members of a complementary pair. Indeed the
  bound $2(2+2z)+2$ in 4.2 is below $0.0055N$ in the first case.
  Each shorter remainder uses only two ranks in $I$ since their
  reflections lie outside it. Thus at most $2a$ further ranks there
  have been used. There are at least $(0.135-\lambda)N-1$
  initial candidates for each shorter distance. This exceeds
  $2(\rho N+2a)$, enough since each loss forbids at most two pairs.
  There remain at least $d-\rho N-2a>Ja$ disjoint pairs of
  distance $d$ for the full steps. Their reflections remain
  available as well.

For the matching block, first use each changed label together with
the unaltered reflection of its original rank. These pairs have
increases over their old totals summing to $Nmz$. At the boundary
assign them to copies in proportion to
$$B_i=b(p_i-p_0)\ge0,\qquad \sum_i B_i=Nmz.$$
In the interior assign them equally up to rounding. In either case
make a list of the different increases in decreasing order, including
any single smaller remainder. Each is at most $LN$. Form a table
of the desired fractional counts, copies by increases. Each column
gives the count of that increase times the vector of allotted
proportions. Round each entry up or down preserving column totals
and also rounding each row prefix sum up or down.

Here is a proof of this rounding rule. Use a node per column with
supply equal to its integer total. Send each entry from that node to
the corresponding position of a chain of nodes for its row. Direct
the chain left to right toward a common sink. The chain edges carry
the desired prefix totals, including the last edge to the sink.
Constrain every flow to stay between its original floor and ceiling.
Whenever there are fractional edges they form an undirected subgraph
with every nonisolated degree at least two by flow conservation and
integer supplies. Push along a cycle with the appropriate signs to
reach at least one new integer value. Repetition gives the desired
integer table. By summation by parts with decreasing weights the error
in the weighted total of each row is at most $LN$, since every
prefix count has error below one. Relative to $B_i$ add $3b$ in the
interior by 4.1.

The proportion in any one copy is at most $1/a$ in the interior
and $1/(a-1)\le4/(3a)$ at the boundary, where the high-type copy
receives a smaller share. Block 0 participates at just one end per
scale. Thus by rounding the last prefix, the number of assigned
pairs in a copy is at most
$$1+\frac{4}{3a}\left(\frac{mz}{L}+(2+2z)\log_2 L+1\right)
 <0.24b,$$
by substitution in all three ranges.

On the unaltered complementary pairs use the same protected stock
as for unreserved spokes. Even the reflections retained to go
with changed ranks leave all intact protected quadruples alone.
Outside the stock
take $a/2$ intact pairs, giving one single label to each copy to
account for odd $b$. Fill other nonstock slots by intact pairs.
Thus the residual errors have magnitude at most $LN+N/2+3b$,
at most $W$ since $a\ge2$. All remaining slot counts and the stock are
sufficient as above. This gives the matching sums exactly.

### 4.5. Arranging the individual endpoint sums

Fix the set of matching labels in each copy, deferring the order. Work
independently on the $u$ side and the $v$ side. Subtract the original
block centre from each label during this balancing step.
Start with the reserved columns, treating the reserved slots as
zero. In each such column just one class is active. Put the labels
of each copy in reverse order of the current row totals in that
class. The spread within each class stays at most $3N$.
In any of its $2P$ active columns, the class mean moves by at most
$EN/(b/3-2)$ where $E$ denotes the respective constant
$1,3,18$ from the three bounds at the end of 4.3. Since
$2PE/(b/3-2)<C/2$ in all cases, the total movement is below $W/2$.
Thus the overall spread is at most
$W+6N<2W$. In each copy add the
matching labels on the $u$ side in reverse order of row totals.
Independently order them this way on the $v$ side,
then match up rows having equal matching labels. This only permutes
the $v$ rows within a copy and preserves all their column totals
and reservations in their own row order.
Add each of the other unreserved columns in reverse order of row
totals within each copy. The spread always stays at most $2W$.

The reserved slots in a row of a designated pair of columns
will initially receive opposite centred ranks. This justifies
the temporary zeros for the final totals. The changes still
needed to get the common target in a copy sum to zero by 4.3.
They are integers since paired block centres sum to an integer.
Their span is at most $2W$. Order them by the partial sum rule,
including a final partial sum zero. All partial sums lie between
the smallest and largest corrections. On the **cycle** of rows
use these as the signed transfers, from each subsequent row to
the preceding one including the closing edge. Subtract a common
integer so every transfer lies in $[-W,W]$. This preserves the
net change at each row. Split each signed transfer using the
nearest integer multiple of $d=\lceil0.67N\rceil$, with a signed
remainder of magnitude at most $d/2$. There are at most $K'=3C/2$
full steps since $K'd\ge W$. Assign each cycle edge to a pair of
classes covering its rows, choosing either possible second class
when both are in one class.

Allocate column pairs separately for each side. In every column
pair use each row at most once.

* For full steps use $3K'$ column pairs per pair of classes.
  At each round retain those cycle edges assigned to these classes
  still needing a full step. In one copy these edges form a union
  of paths since the third class is nonempty. List the edges in
  path order, concatenating the lists, and split by position modulo
  three. Each part is a matching of at most $\lceil h/3\rceil$
  edges. Use the three corresponding column pairs, combining like
  parts across all copies.

  Pair the first $N-d$ ranks with the last $N-d$ at distance $d$,
  grouping with reflections. This supplies at least
  $\lfloor (N-d)/2\rfloor-0.028N$ intact quadruples in the
  reserved set of 4.4. Within each copy use one quadruple for every
  two transfers, one extra for a possible unpaired transfer.
  Indeed both pairs in a quadruple have the same absolute
  difference, so assign them in the required directions to the
  two disjoint pairs of rows. The total needed is at most
  $a(h/6+1)<(0.669/6+1/b)N$, below the supply, and
  $4(h/6+1)<h$ ensures room for all four ranks in the copy.
* For remainders use the other 31 pairs of columns for these
  classes. Allow at most $\lfloor N/32\rfloor$ transfers overall
  per pair of columns and at most $\lfloor h/4\rfloor$ in each
  copy. Greedy allocation works. The two rows exclude
  at most four choices by their two incident boundaries each.
  There are at most $h$ edges with both endpoints in the given
  classes per copy. Thus at most $ah/\lfloor N/32\rfloor<22$
  pairs can be full overall and $h/\lfloor h/4\rfloor<4.1$ full
  in the copy. Choose the ranks greedily in the middle
  $2\lfloor0.325N\rfloor$ positions, avoiding used ranks and
  reflections and avoiding a complementary pair. There are initially
  at least $0.315N-3$ candidate pairs at each positive distance
  in question. Fewer than $0.028N$ ranks are missing and at most
  $4\lfloor N/32\rfloor$ more are used including reflections.
  Twice their sum plus one forbidden complementary pair is less
  than $0.315N-3$.

Give the selected ranks to the two designated rows in the first
column, ordering them for the desired transfer. Include any unused
reflections elsewhere in the same copy and fill remaining slots
with complementary pairs. In the second column reflect the first
column's ranks row by row. This uses every set-aside rank once per
block and completes every prescribed copy sum. Finally exchange
the two designated ranks in the first column for each transfer.
These exchanges within copies preserve the column totals and give
exactly the required row corrections. This proves the construction.

### 4.6. Implementation of the rounding steps

The [stream generator](large.cpp) uses two shortcuts that avoid
building large flow networks. Here are the justifications.

* In 4.3, rows within each of the two types are identical before
  rounding. Start with the floors. In a column with deficit $d$,
  let $h,l$ be the numbers of fractional entries of the high and
  low type. The number of high entries to round up can be any
  integer from $\max(0,d-l)$ through $\min(h,d)$. The desired
  total over the columns is integral and lies between the sums
  of these endpoints, as witnessed by the fractional entries.
  Start with the lower endpoints and add as much as possible in
  each successive column until reaching that total. Within each
  type assign the round-ups cyclically, continuing the cycle from
  one column to the next. Each row has the same deficit within
  its type, so this gives every row its prescribed sum, without
  ever rounding up an integral entry.
* In 4.4 we only need the prefix error bound and the count at
  the last prefix. Order changed labels by decreasing increase.
  In the interior distribute them cyclically to all copies.
  On the boundary let $\beta=B_{\rm high}/(Nmz)$. At prefix
  length $k$ assign the high copy $\lfloor k\beta\rfloor$ of
  the labels. This count increases by zero or one at each step.
  Assign all others cyclically to the $a-1$ low copies. With
  $t=k(1-\beta)/(a-1)$ there are $\lceil(a-1)t\rceil$ labels
  for these copies, so each receives between $\lfloor t\rfloor$
  and $\lceil t\rceil$. This proves the prefix bound directly.
  Individual counts for one size of increase need no separate
  rounding guarantee.

The proof has no upper limit on parameters. The C++ version uses
fixed-width integers and explicit memory limits. See
[RESULT.md](RESULT.md) for the stream format and tests.

## 5. Even $m$ for $9\le b\le29$, $b$ odd

Here we shorten Section 3's fifteen columns to five. We use small
arrays as certificates, checked independently by `test.py`. This
section includes the proof that only finite checks are needed. The
separation and whole-block calculations of Section 3 still apply.
Now $m\ge12$ and the nonzero $J$ in the second range is at least 9.

### Five columns

Write $N=2n$ and $d=|2b-m-1|$, so $w=(N-d)/2$. The first column
again uses local labels $0,\ldots,2N-1$. We need a list $Y$ choosing
one label from every complementary pair, and four permutations of
$0,\ldots,N-1$ summing pointwise with $Y$ to $3N-(d+5)/2$.
This makes the mean of $Y$ exactly $(N-1)/2+w$. Use these five lists
at $u$, taking complements on the other side, before the adjacent
exchanges of Section 3.

When $n$ is odd and $n\ge d$, take one part of length $n$.
When $n$ is even and $n\ge2d$, take two parts of lengths $d,n-d$.
Each part has odd length $l\ge d$. Write $t$ for the total length
of earlier parts and $e=(l-d)/2$. Take the triples $(i,j,k)$
for odd $l$ of Section 2. For each triple use two rows in the table
below, adding the offsets in the corresponding line of the second table.
Here $B=N-t-l$.

| $Y$ | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| $2t+e+i$ | $l-1-i$ | $i$ | $j$ | $k$ |
| $2N-1-2t-i-l[i\ge e]$ | $l-1-j$ | $l-1-k$ | $i$ | $(e-1-i)\bmod l$ |

| offset of $Y$ | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| 0 | $B$ | $B$ | $t$ | $B$ |
| 0 | $t$ | $t$ | $B$ | $t$ |

Within the part, $Y$ takes the subinterval of length $l$ starting
at $2t+e$ in $[2t,2t+2l)$, and the reflections of the rest.
The other columns each use both rank intervals of length $l$
starting at $t$ and $B$. Thus the coverage is exact. Both totals
follow by $i+j+k=3(l-1)/2$ and
$(e-1-i)\bmod l=e-1-i+l[i\ge e]$.

In the remaining cases $n=rb$, $r=a/2$, and $d\le2b-1$.
Only $r=1,2$ can fail the length tests. The arrays in
`lab/tunes.jsonl` have records $[n,d,[Y,P_1,P_2,P_3,P_4]]$
verified directly for all required pairs.

Start the adjacent exchanges with $Y$. For the formula above there
are at most six intervals in $Y$, so it contains at least
$(N-6)/2\ge a/2$ disjoint adjacent pairs. The checker tests this
availability on the finite arrays too. In each later column there
are at least $N-1-8a\ge a-1$ consecutive pairs on unused rows.
They form disjoint paths so the increasing greedy matching takes at
least $a/2$. Proceed as before to get five marked positions per copy.

### Closing the columns

Use the same chain, with $l=m-5$ columns and a work list of the
$b$ positions followed by the first five. The $t=(m-6)/2$ links
on side $u$ receive consecutive chunks of even lengths. Take the
first $i$ chunks together to have length
$$2\left\lfloor\frac{i(b+5)/2+\lfloor t/2\rfloor}{t}\right\rfloor.$$
Their lengths are at most 6, so no chunk has a repeated position.
The verification using $l+b+5=2P$ is unchanged.

It remains to supply the grouped permutations. With $d'$ marks in
the link (zero for the matching), remove the outer ranks for those
marks exactly as in Section 3. This leaves $h=b-d'$ positions per
group and a required absolute doubled centred sum
$y=|2x+d'|$. Here $x=j+e-P$ for link $j$ with $e$ earlier marks,
and $x=-P$ for the matching. Use alternating doubled sums $y,-y$,
exchanging the groups of each pair when the opposite is needed.
The following bounds are finite arithmetic checks over $b,m$ and
the links, included in `test.py`. We have $h\ge3$, $1\le y\le h^2$
odd, $y=1$ for $h=3$, $y\le17$ for $h=5$, and
$(y-1)/2\le 56(h-5)$ for $h\ge7$.

For $r=1$ the two-group interval rule of Section 3 works.
Otherwise put $D'=(y-1)/2$. Reserve the middle $3a$ ranks for the
triple construction of Section 2 with parameter $a$. If $D'=0$
fill the rest by complementary pairs. For $D'>0$ seek $r$ disjoint
pairs in the lower flank of length $r(h-3)$, each of distance $D'$
or $D'+1$. Give each pair of groups one such pair and the
reflections, as in Section 3. Choose the sign of the middle triple
independently for each pair of groups so the positive group gets
$D'+1/2=y/2$ in total. The remaining ranks cancel in pairs.

* For $h\ge7$ and $r(h-5)\ge D'$ use just distance $D'$.
  There are at least $2r$ available pairs, so the path argument applies.
* For $h=5$ and $r\bmod D'\le\lfloor r/D'\rfloor$ express $r$
  as a sum of $\lfloor r/D'\rfloor$ integers of sizes $D'$ and $D'+1$. For each summand $s$ pair the two
  halves of an interval of length $2s$ in order. The condition
  holds for $r\ge56$ since $D'\le8$.
* All leftover requests have $r\le56$. For each, `lab/groups.jsonl`
  supplies a record $[h,y,r,\text{list}]$. Read the list in groups
  of $h$. The checker verifies the permutation and the alternating
  doubled sums, and independently enumerates the requests.

Thus all $a$ are covered. The tables supply construction data only.
No infeasibility result from a search is used.

## 6. Even $m$ for $b=3,5,7$

Here we complete the even case. As in Section 3 let
$J=\lfloor F/N\rfloor$, $d=|2b-m-1|$, so $F-JN=(N-d)/2$.
Use columns $j=0,\ldots,m-1$ numbered from the middle out.
Keep the middle $2N$ labels as one block in column zero. Elsewhere
orient the blocks by a subset of $3,5,\ldots,2m-1$ summing to $J$.
The small subset-sum checks are included in `liftcheck.py`.
For the one exceptional layout $(b,m)=(5,6)$ see below.

A rank in a block of width $l$ contributes deviation $x-(l-1)/2$
from its block centre. In the new arrangement the unadjusted
mean at $u$ has increased from the all-lower choice by $JN+N/2$.
Thus the rank deviations required, including the matching rank at
each endpoint, are
$$u:\ -d/2-s,\qquad v:\ d/2,\qquad x_j:\ s,$$
where $s=\pm1$ labels the copies as before. This gives exactly the
targets of Section 3.

### The five-by-six layout

For $b=5,m=6$ we have $J=6$. Give each ordinary block a signed odd
number $g$ so its first label is $(m+(g+1)/2)N+1$. In column 1
use $-3$ at $u$ and 3 at $v$. For columns 2 through 5 use
$(-5,5,-9,-11)$ on side $u$, rotated left by the row index
$0,\ldots,4$. On side $v$ use the five rows
$$
\begin{pmatrix}
-7&7&9&11\\
7&-7&9&11\\
7&-7&11&9\\
9&11&-7&7\\
9&11&7&-7
\end{pmatrix}.
$$
All ten signed blocks occur once per row. The signed numbers sum
to zero in each column, so the column centres still contribute $bK$.
The $u$ signed sum in each row is $-23$, increasing the all-lower
sum $-35$ by 12 and hence increasing the mean by $6N$ as needed.

### Templates and enlargement

Factor $a=Ah$. Take $A=2$ if $a/2$ is odd, $A=4$ otherwise, except
take $A=8$ for $(b,m)=(3,10)$ with $8\mid a$.
Postpone $(b,m)=(3,8),(3,10)$ with $A=2$.
Use the record $[A,b,m,e,Z]$ in `lab/lift.jsonl`, where $e=1$
for even $h$ and 0 otherwise. Put $n=Ab$. The $A$ template copies
are indexed from 0. In copy $c$ put $s=(-1)^c$ and
$w=e(-1)^{\lfloor c/2\rfloor}$.

The array $Z$ gives local ranks in successive blocks. First comes
the matching block, then the double block of column 0 ($u$ entries
then $v$ entries), then two blocks in $u,v$ order for each
subsequent column. For the special layout, after column 1 list
blocks from the ordered $u$ list and the first $v$ row alternately,
using the specified layout to place them. Within each ordinary
block list positions in copy order then row order. The independent
checker verifies these finite facts.

1. The ranks in each block are a permutation, of length $n$ or $2n$.
2. The endpoint rank deviations are the required ones. The column
   deviations are $s$ except in column 1 where they are $s+nw$.
3. When $e=1$, in the matching block, for each of row indices
   0 and 1 separately, adding $wn/2$ to each of these ranks preserves
   their multiset over copies. In the two blocks of column 1 the
   same holds for subtracting $wn/2$.

Make $h$ copies of each template copy, indexed by $l=0,\ldots,h-1$.
Let $z_0,z_1,z_2$ be the triple from Section 2 at $l$ of order $h$.
If $w=-1$ replace it by the componentwise reflection of
$(z_1,z_0,z_2)$ in $[0,h-1]$. For further row positions use pairs
$(l,h-1-l)$. Thus each $z_i$ is a permutation in $l$ and
$$\sum_{i=0}^{b-1}(z_i-(h-1)/2)=\eta w/2,$$
where $\eta=-1$ in the second half for even $h$ and $+1$ otherwise.

In the second half for even $h$ apply the rank adjustments of fact 3.
This changes the column 1 deviation to $s-nw$ and leaves endpoint
deviations unchanged. Enlarge every original rank $x$ of width $p$
to $x+pk$, with $k=z_i$ for a plus and $k=h-1-z_i$ for a minus,
as follows.

| Slot | Sign |
|---|---|
| matching | $+$ |
| column 0 | $+$ at $u$, $-$ at $v$ |
| column 1 | $-$ at both |
| columns 2 and 3 | $-$ at $u$, $+$ at $v$ |
| columns from 4 onwards | $+$ at $u$ and $-$ at $v$ for even column indices, reversed for odd |

The enlarged ranks exhaust their blocks. Without adjustments this
follows per old rank from the permutations in $l$. For the adjusted
positions, $z_0$ runs through the lower half in the first half of
$l$ and the upper half in the second, independently of $w$. For
$z_1$ the roles reverse. Thus fact 3 suffices for each half separately.
Each centred deviation gains $\pm p(z_i-(h-1)/2)$. At either endpoint
the coefficients cancel (column 0 has double width). In each column
they cancel row by row except column 1, where their sum per copy is
$-n\eta w$. This cancels the extra $n\eta w$ there. All desired
sums follow.

### The two remaining cases

Let $b=3$, $m=8$ or 10 and $a=2r$ with $r$ odd. For $r=1$ use the
direct certificates in `lab/grid.jsonl`. For $r\ge3$, start with
the record indexed by $m$ in `lab/reduced.jsonl`. It has $A=2$
and only six spoke columns, with the same $d$ as the final problem.
It satisfies facts 1 and 2 for these six columns with $e=0$.
Enlarge by $h=r$ as before. The matching permutation now has centred
sum $-9s/2$ per copy by adding the endpoint deviations and subtracting
the six column deviations.

To add two ordinary columns, replace the old matching permutation
$P$ by $Q$ whose centred sum in each copy is lower by $s$.
Write the centred ranks of the two new columns on sides $(u,v)$ as
$(-Q^*,P^*)$ and $(P^*,-Q^*)$. Then both columns have total deviation
$s$, and each endpoint has zero net change. The actual block
orientations are always those of the final problem. This requires
permutations on $6r$ ranks with centred group sums $-s(t+1/2)$
for $t=5$ and, when $m=10$, also $t=6$.

For $3\le r<19$ odd the records in `lab/end.jsonl` give these
permutations, in the format of Section 5. For $r\ge19$ use three
intervals of length $2r$. In each of the following triples add
$0,2r,4r$ to the respective local entries when converting to global
ranks. Take every triple and also its componentwise reflection
in $[0,2r-1]$, assigning the one with negative deviation to $s=+1$.
Use
$$(i, r+i, 2r-1-(2i-t)),\qquad t\le i<r-t.$$
For each $(s',i,j,z)$ in the short table `PATCH[t]` of
[lifting.py](lifting.py), also use $(i,r+j,2r-1-z)$, interchanging
the first two entries if $s'=1$. The following local checks of the
table are in `liftcheck.py`. For each $s'$ the $i$ and
$\max(j,-1-j)$ lists are permutations of $0,\ldots,t-1$.
Thus positions one and two are completed on the outer $t$ ranks
at either end and the central $2t$ ranks. The $z$ entries over
both values of $s'$ exhaust $[0,3t]\setminus\{t,t+2,\ldots,3t\}$.
These and their reflections are exactly the omissions in the third
position, since the main run uses $t,t+2,\ldots,2r-2-3t$ and
their reflections. Finally $|2(i+j-z)+1|=2t+1$ throughout the
patch, proving the sum claim. This finishes the even case.

## 7. Further infinite families for odd $m$

For every pair $(b,m)$ indexed by [slab.jsonl](lab/slab.jsonl),
three sums suffice for **every** even $a$ divisible by
$D=2^{v_2(m-b)}$. The two finite arrays per pair are checked by
[oddcheck.py](oddcheck.py). We give the proof of enlargement here.

Let $a=hD$, $n=D(2m+1)$, and $k=\lfloor b/D\rfloor$.
There are $D$ template copies $c=0,\ldots,D-1$. Put
$z_c=k+[c<b\bmod D]$ and $w_c=0$ for odd $h$, $(-1)^c$ for even $h$.
The target at $x$ is $b(q+1)-z_c$ and the target at $u$ uses
$2k+1-z_c$ instead, so these are the two different types.
The target at $v$ is
$$(m+1-b)(q+1)+(m-b)/D+2k+1.$$
The latter differs from either of the others. For $m+1=2b$ the
offsets have opposite signs or one is zero. Otherwise the difference
of the leading terms is at least $q+1$, larger than the sum of the
absolute offsets.

Partition the labels into $b$ successive blocks of width $hn$,
indexed by $g=-(b-1)/2,\ldots,(b-1)/2$. Their centres are
$(q+1)/2+g hn$. Each record has the form $[b,m,D,e,[G,R]]$, using
$e=h\bmod2$ **reversed** (1 for even $h$). In each copy list the
matching edges first, then the columns in order with $u$ entries
followed by $v$ entries. $G$ lists block indices for one copy, used
for all copies. $R$ lists twice the centred local ranks, at width
$n$, for all $D$ copies concatenated. Here are the finite checks.

* At $u,v,x$ the sums of block indices are $H,-H,0$ respectively,
  with $H=b(2b-m-1)/2$.
* Each block uses all $n$ local ranks once. With
  $U=b-(m+1)/2-(2k+1-z_c)$ and
  $V=(m-b)/D+2k+1-b+(m+1)/2$,
  the centred rank sums at $u,v$ are $U,V$, and at $x$ are
  $-z_c$ except that the first column has the extra $nw_c$.
* For each of the first two rows separately, add $w_cn/2$ to
  the matching rank and subtract it from both spoke ranks in
  the first column. At each of these six positions separately
  the multiset of ranks across copies is unchanged.

Replicate each copy $h$ times with the same $z_i$ rank permutations
of Section 6 (there $i$ is the row index, not the copy index),
using $w_c$ for $w$. In the second half for even $h$ apply the
six-position adjustments. Enlarge ranks as in Section 6 with
$p=n$, signs positive for the matching and negative on both sides
of the first column. In the remaining even number of columns
alternate opposite signs across the two sides, starting with
minus at $u$ and plus at $v$. The same half-interval argument
proves bijectivity. As before the deviations added at the endpoints
cancel, while the first column's extra term, now $\eta nw_c$, is
cancelled by the enlargement. All other columns already balance.
Adding the block centres to the rank sums gives exactly the three
targets since $q=bhn$.

## 8. Exact limit of the aggregate test

Here is a further result for the remaining open range. It explains
why the atom tests from [the original work](../code/atoms2.py)
cannot extend the exclusions of Section 1. Call the following
conditions the **candidate range**.
$$
4b-3m\le4,\quad b<m\le4b-1,\quad
2^{v_2(m-b)}\mid a,\quad (a,m)\ne(2,4b-1).
$$

In this entire range there are three different positive integer
targets with the required type pattern for which the following
relaxation is feasible. Permit a convex combination of bijections
as the edge vector, impose the target sums on this vector and require
integer totals in each of the three classes of edges of every copy
(matching, $u$ spokes, $v$ spokes). Equivalently the usual three
atom totals can pass **every** distinct-label sum bound for unions
of atoms. Outside the range this relaxation is impossible by
Section 1, whose inequalities still apply and whose parity arguments
use only integrality of the colours and atom totals.

To see the equivalence, give every edge in an atom the atom mean.
The required vertex sums follow since each $x$ sees exactly a
$1/m$ fraction of each spoke atom. Sort the edge vector increasingly.
The necessary and sufficient inequalities are that its first $k$
entries sum to at least $k(k+1)/2$, with equality for $k=q$. It
suffices to check at ends of constant runs by convexity of the
quadratic. These prefixes are unions of atoms. Sufficiency for
membership in the convex hull follows directly. For any linear
functional, pair its coefficients in increasing order with the
increasing edge vector to bound the functional above by rearrangement.
Summation by parts using the prefix bounds then bounds it by the
same functional on a permutation of $1,\ldots,q$. A point outside
the hull would violate such a bound, by projecting to a nearest
point of that compact convex set and using the difference as the
coefficient vector.

**Strengthening to integer edge entries.** In fact the edge vector
can be required to have integer entries as well, while retaining
membership in the same convex hull. This still allows repeated
labels. The argument works for any feasible choice of targets and
atom totals, orienting each matching edge by its endpoint targets.

In one copy let the atom means be $p,u,v$ for the matching and
the two sets of spokes. Write the endpoint targets as $U=p+mu$,
$V=p+mv$ and the column target as $t=b(u+v)$. Use the integer
total $bp$ to round the $b$ matching entries up or down from $p$,
giving integers $p_i$ of that total. Start the $b$ by $m$ array of
$u$ spokes with every entry $\lfloor u\rfloor$. Row $i$ needs
$$U-p_i-m\lfloor u\rfloor$$
unit increments. This is a floor or ceiling of $m(u-\lfloor u\rfloor)$,
hence lies in $[0,m]$. Give the increments to successive columns
cyclically, continuing from one row to the next. No entry receives
two increments. Column sums are floors or ceilings of $bu$.
Do the same on the other side. The multiset of column sums
on that side is uniquely determined by their total and the two
allowed values $\lfloor bv\rfloor,\lceil bv\rceil$. It is precisely
the multiset of complements of the $u$ column sums with respect
to $t$. Permute the second array's columns accordingly. All the
required vertex sums and atom totals are now exact.

Finally, group atoms by the floor of their original mean and order
these groups increasingly. In each group sort the new entries.
They are globally nondecreasing, since entries of a group with
floor $j$ belong to $\{j,j+1\}$. At group boundaries the prefix
bounds hold by the original union tests. Within any one group the
surplus of the prefix sum over $k(k+1)/2$ is discretely concave,
since its first differences are the sorted entries minus their
one-based indices. Thus every prefix bound holds. This proves the
strengthening, including the distinct-label sum bounds for every
edge subset even though the entries may repeat.

**Constructing the targets.** For even $m$ this follows already from Sections 3, 5 and 6.
For odd $m$ use the preliminary coordinates of Section 4.1, with
its complement convention (which preserves the convex hull).
Write
$$M=mN,\quad A=N+(M+1)/2,\quad B=A+M.$$
Here $A,B$ are the means of the lower and upper spoke halves after
giving the matching $1,\ldots,N$.

**Interior.** For $m\le4b-3$ use exactly the targets of 4.1 with
$z=1/D$. The integrality proof there needs no lower bound on $b$
beyond 3. For separation, the reference gap has magnitude over
$mN$ as in 4.1. The types move by at most $b/2+1$ and $V$ moves
by at most $(m-b)/2+b+1$ since $|T_2-2X|<1$. Their combined change
is smaller than $mN$. Positivity also follows from the positive
atom means below. The path means are within $\alpha=(b+m)/(2b)<5/2$
of $p_0+mz$. If the smaller path mean occurs in fraction $f$ of
the copies it is $p_0+mz-\alpha(1-f)\ge(fN+1)/2$ as $N/2>\alpha$.
The full matching total is at least $Np_0$. Thus the matching
prefixes pass, and the path means are below $A$.

All individual spoke atom means lie in $[A,B]$. In fact with
$F_0$ as in 4.2 and $e=T_2-2X$, the means over copies of the two
kinds are
$$A+(F_0+e-(m+b)z)/m,\qquad B-(F_0+e-bz)/m.$$
Individual deviations have magnitude below $5/(2m)$ by subtracting
$p_i$ from $U_i,V$ (the type coefficient in $U_i-p_i$ is
$\alpha-1$). To check the margins, $m\ge5$,
$Nm/2-b\le F_0\le N (m+1)^2/2+b$ by the formula in Section 3,
$N\ge2b$ and $z\le1/2$. In particular $F_0>(m+b)/2+7/2$
and $Nm^2-F_0>7/2$. This proves the claimed interval. Up to $M$
spokes following the matching we can bound below using $A$, and
for the last $M$ bound above using $B$. The prefix inequalities
follow.

**Upper boundary.** Suppose $m=4b-1$ and put $f=1/a\le1/4$.
For $b\ge17$ take $z=14+1/D$. For $b<17$ and $a\ge100$ take
$z=\lceil2a/b\rceil+1/D$. Use the two types and definitions of
4.1, now taking $\delta$ to be the **least** integer
congruent to $aX$ modulo $a$ with
$$(1-2f)\delta\ge b(1+z).$$
Put $F=(1-2f)\delta-b(1+z)$, so $0\le F<a$. The previous
integrality argument applies. The matching means are
$p_H=p_0+mz-\alpha(1-f)\delta$ and
$p_L=p_0+mz+\alpha f\delta$. We record the estimates
$$p_H\ge(b+1)/2,\qquad p_L<A-M/8,\qquad
 \alpha\delta/m<M/16,\qquad z+a/m<M/16.$$

For clarity, here are the numerical details.

* If $b\ge17$, then $\delta<2b(1+z)+a\le31b+a$.
  A lower bound on $p_H-(b+1)/2$ is
  $$(a-1)(b/2-\alpha)+(4b-1)z-
       \alpha\frac{a-1}{a-2}b(1+z).$$
  This increases with $a$, and at $a=4$ equals
  $(b-1)z/4-9b/4-27/4+3/(2b)$, positive for $z\ge14$.
  Also $p_L-p_0<78b+3$ while $A-M/8-p_0=N(3m/8+1/2)>100b$.
  The last two bounds follow on substituting $a\ge4$,
  $m=4b-1$, $z\le14.5$ and $\delta<31b+a$.
* Otherwise $a\ge100$, $b\le15$, $2a\le bz\le2.225a$,
  $\delta<3.5a$. Thus $mz\ge22a/3$ and
  $p_0-(b+1)/2\ge1.485a$, together exceeding $\alpha\delta$.
  Also $p_L-p_0<9a$, $A-M/8-p_0\ge13.875a$, and
  $\alpha\delta/m<0.8a$, $z+a/m<0.84a$, $M\ge33a$.

The means of the $u,v$ spokes are now $A+F/m-z,B-F/m$,
respectively, with individual atom deviations below
$\alpha\delta/m$. These estimates separate all matching means
below all $u$ means, and those below all $v$ means. They also
give positive targets. The third colour exceeds the types since
$V-X=2p+(m-2b)(K-z)-(1-2f)\delta>\delta$ by the bounds above.

The matching prefixes pass by the estimate on $p_H$ and the mean.
At the end of all $u$ spokes the surplus over the required minimum
is $NF\ge0$. The final surplus is zero. Between either pair of
successive endpoints of the two spoke runs of length $M$, at
distance $k$ from the earlier endpoint, the straight line joining
the two required minima exceeds the required quadratic by
$k(M-k)/2$. The actual prefix can fall below the chord of the actual
endpoint sums by at most $\min(k,M-k)M/16$ by the deviation bounds.
This proves all the inequalities.

The remaining boundary parameters $b<17,a<100$ use the 207 records
in [bound.jsonl](lab/bound.jsonl). Each gives $a,b,L,H,V$ with
one high type $H$ and the remaining types $L$. The independent
[checker](boundcheck.py) verifies the coverage, integrality and total
and checks every subset of the six classes obtained by merging
equal atoms across copies of each type. The argument for constant runs
at the beginning of this section justifies this merge. This
finishes the proof for the relaxation. Turning the rounded integer
vector into a bijection while keeping the vertex sums is still required.

## 9. Varying the block indices between copies

This refinement of Section 7 reaches, in particular, $(b,m)=(9,11)$,
$(15,19)$ and $(21,27)$ for every permitted $a$. The construction and independent
checks are [mixed.py](mixed.py) and [mixedcheck.py](mixedcheck.py).
We describe it in a way in which no particular formulas for the
three target sums are needed.

Each record $[b,m,A,L,e,G,R]$ in [mixed.jsonl](lab/mixed.jsonl)
gives a construction for $a=Ah$, where $e=1$ for even $h$ and 0
otherwise. Write $p=b(2m+1)$, $n=Ap/L$. In the slot order of
Section 7, for **all** $A$ copies in succession, the tables give a
zero-based block index $G$ and twice a centred rank $R$. First
check that the pairs exhaust
$$\{0,\ldots,L-1\}\times\{1-n,3-n,\ldots,n-1\}.$$

Use exactly the rank permutations and signs of Section 7, enlarging
to blocks of width $hn$. With $w_c=e(-1)^c$ make the same adjustments
in the second half for even $h$, replacing $n/2$ by
$\lfloor n/2\rfloor$ in row 0 and $\lceil n/2\rceil$ in row 1.
Check preservation of the multisets of **pairs** $(G,R)$ at each of
the six positions separately, doubling the adjustments for $R$.
Since the two sizes sum to $n$, the proof of bijectivity and
cancellation in Sections 6 and 7 works without change. In particular
the constant contribution from these adjustments to the first column
in the second half is $-2nw_c$ in actual sums. Together with the
enlargement that column receives a net $-nw_c$ in both halves.

Thus twice a vertex sum is affine in $h$. Sum the edge contributions
$$(2G+1)nh+1+R$$
and subtract $2nw_c$ at the first column of each copy. For $m<2b$
complement at the end as in Section 3, i.e. subtract the resulting
affine function from $2\deg(v)(Aph+1)$ at vertex $v$. Check that
there are exactly three distinct coefficient pairs, that each
triangle has three different pairs, and that no two different
functions coincide at any positive integer $h$ of the specified
parity. The last check is just integer division. These are all finite
tests implemented in mixedcheck.py.

For the three pairs above $A=2,4,2$ respectively and both parity
records are supplied. Together with the 216 pairs in Section 7,
this settles all odd $m\le4b-3$ for $3\le b\le25$ in our family.
The test of coverage in [test.py](test.py) enumerates the pairs
independently.

## 10. Exact decision formula and recovery of witnesses

Here is an alternative finite test for any individual triple, including
the gaps in the range results. It uses a sum over subsets of labels
and reuses a single-copy polynomial. Its exponential cost is a serious
limitation. It does not establish that every remaining candidate is
attainable.

First, in the odd candidate range **exactly two types occur** unless
$m=2b-1$, in the sense that any three-colour solution outside that
exception must have exactly two types. Indeed, if all three occur,
summing $2bp_t=bT-(b+m)t$ once per colour gives
$$\sum_t p_t=(2b-m)T/(2b).$$
Hence $m<2b$. Also $X\le b(q+1)+bN$ by Section 1. Consequently
$$T=(2m+1)(q+1)-(m-b)X/b
 \ge (m+b+1)(q+1)-(m-b)N>2bq.$$
If $m\le2b-3$ the three means sum to more than $3q$, impossible.
At $m=4b-1$ the higher type must even be in a strict minority. For
two types with difference $\delta>0$ and fraction $f$ of the higher
type, select the exchanged type as in Section 1. The disjoint
endpoint bound gives
$$ (1-2f)\delta=Y-X\ge Y_- -X
    = b+ b(p-p_-)/m>0.$$

**The exception is genuine.** At $(4,3,5)$ the witness in
[regular.jsonl](lab/regular.jsonl) has colours $394,396,406$
and types $406,406,396,394$ in order. Both facts are checked
independently by [test.py](test.py). This gives examples with
all three types for every odd multiple of four copies at $(3,5)$.

Indeed in the regular case $m=2b-1$ any labelling can be replicated
an odd number $h$ of times while preserving all equalities and
inequalities between vertex sums. For each old edge of label $x$
use the block $(x-1)h+1,\ldots,xh$ on its replicas. Give the matching
rows the levels $z_i$ from Section 6, without adjustments. Their
centred sum in a copy is zero. On both sides of column zero use
$h-1-z_i$. In every other column use $z_i$ and its reflection on
opposite sides, reversing sides on alternate columns. As in
Section 7 the level deviations cancel at every vertex. Each
old sum $y$ transforms to $hy-b(h-1)$ since all degrees are $2b$.
Every level at each old edge occurs exactly once. See
[regular.py](regular.py).

There is a useful extra restriction when two types occur and $m$ is odd. If $c$
copies have the higher type and $L$ denotes the lower one, then
$\sum_i t_i=aL+c\delta$. By the identity of Section 1 the exact
2-adic valuation of this sum is $v_2(a)-v_2(m-b)$, strictly below
$v_2(a)$ in the odd range. Hence
$$v_2(c)+v_2(\delta)=v_2(a)-v_2(m-b),\qquad
 \frac{a}{\gcd(a,m-b)}\mid c\delta.$$
The divisibility follows from $a\mid (m-b)\sum_i t_i$.
For example, at $m=4b-1$ and $a=2p$ with $p$ an odd prime
not dividing $3b-1$, any solution has $c<p$, $c$ and $\delta$
odd, and $p\mid\delta$. This also explains one limitation of
replication. At a fixed $b$ with $v_2(3b-1)=1$, a finite list of
templates with even base orders, each replicating all its copies
equally and preserving their types as two classes, cannot cover
all candidate copy counts. Choose $p$ larger than all the base
orders and $3b-1$. Only base order two could divide $2p$, and
its two classes would be equally numerous.

For the general decision formula take an unordered set $B$ of three
different integers in $[1,q(q+1)/2]$. Let $S\subseteq[1,q]$ and
use variables $z_1,\ldots,z_m$ for the sums at $x_1,\ldots,x_m$.
For one matching edge with chosen endpoint sums $u<v$, define
$$
 R_{uv}(S)= [y^u w^v]\left(\sum_{i\in S}(yw)^i\right)
 \prod_{j=1}^m\left(\sum_{i\in S}(y z_j)^i\right)
                \left(\sum_{i\in S}(w z_j)^i\right).
$$
For $t\in B$ let $u<v$ be the other two members of $B$ and put
$$
 P_{B,t}(S)=[z_1^t\cdots z_m^t] R_{uv}(S)^b .
$$
The following integer is nonnegative.
$$
 Z=\sum_B\sum_{S\subseteq[1,q]}(-1)^{q-|S|}
        \left(\sum_{t\in B}P_{B,t}(S)\right)^a .
$$
Then the exact value is $4-\min(1,Z)$.

Indeed, orient the matching by always labelling the first endpoint
with the smaller of its two target sums. This convention preserves
existence by independent vertex interchanges. For given $B,S$, each
monomial choice counts an assignment of labels from $S$ allowing
repetition. The coefficient extractions impose exactly the endpoint
and column conditions. The two powers count the independently
ordered rows and copies. A particular assignment using label set
$J$ survives with weight $\sum_{S\supseteq J}(-1)^{q-|S|}$, equal
to 1 for $J=[1,q]$ and 0 otherwise. Using all labels forces a
bijection. Each triangle has all three colours so every surviving
assignment uses exactly the stated colour set. This proves the
formula using the four-colour construction. In the odd cases covered
by the two-type observation, one may drop all multinomial terms
except those with precisely two types. At the upper boundary one
can drop terms violating the strict minority rule too.

For a witness when $Z>0$, fix one edge at a time, trying the unused
labels in order and keeping the first with positive restricted
count. To compute this count replace the corresponding sum for each
fixed edge by its chosen monomial if the label is in $S$ and by
zero otherwise, expanding the powers into products as necessary.
The same proof applies. The sum of the extension counts is the
current count, proving that this procedure terminates with a
witness. For fixed $b,m$ the calculation, including recovery, takes
$2^q$ times a polynomial in $q$, with polynomial space. One may
truncate all $m+2$ variables at $q(q+1)/2$, iterate through the
subsets sequentially and use integer coefficients of polynomial
bit length, since even unrestricted assignments number at most
$q^q$ per specification of the targets. The exponent in the
polynomial time bound depends on $m$. This test is a paper result.
The data files use direct labellings and do not rely on evaluating
an alternating sum.

## 11. Explicit certificates for the small grid

The arrays [grid](lab/grid.jsonl), [extra](lab/extra.jsonl),
[top](lab/top.jsonl), [more](lab/more.jsonl) and
[twentyfive](lab/twentyfive.jsonl) contain 339 records in all.
The [extra three-edge matching data](lab/three.jsonl) give six
more records for larger copy counts. A record
$[a,b,m,W]$ has $ab$ rows in copy order. Each row lists a matching
edge, then the two spokes to each $x_j$ in order, first from $u$
and then from $v$. The [graph checker](check.py) reconstructs every
edge and both of its incidences. It requires the correct shape and
a permutation of $1,\ldots,q$, checks the two sums on every edge
and tests that exactly three different sums occur. These checks
prove existence in the listed cases. The triangle lower bound
proves optimality.

For $2\le a\le32$ even and $3\le b\le25$ odd, [test.py](test.py)
enumerates all $2\le m<4b$ satisfying the candidate conditions.
Of these, 3648 have even $m$, 2357 have odd $m<4b-1$, and 123 are
on the upper boundary. For each of these 6128 triples it checks
that either a direct certificate is present, the even theorem
applies, or a checked template is available with the required
divisibility and parity. The 123 upper-boundary triples use
either a direct certificate or a template from Section 9. All other triples in the grid, and
all $m\ge4b$, have value four by Sections 1 and 2.

At $b=3$ this extends to every even $a\le128$ and every $m$.
Only the boundary $m=11$ needs extra work. Its candidate copy
counts are multiples of 8. Section 12 covers the odd multiples
and the extra six witnesses have $a=48,64,80,96,112,128$.

For clarity, the additional rules from the mixed tables on the
upper boundary are given below. The middle column lists the base
orders $A$ with **both** parities of $a/A$ present. The last
column only requires an **odd** multiple. Either column suffices.

| $b$ | Any multiple of | Odd multiple of |
|---|---|---|
| 5 | | 8 |
| 7 | 16, 20, 24 | 12 |
| 9 | | 12, 20 |
| 11 | 32 | |
| 13 | 16 | 8 |
| 15 | 8 | 4 |
| 17 | 6, 8 | 4 |
| 19 | 8 | |
| 21 | 6 | 8 |
| 23 | 8 | 4 |
| 25 | | 6, 8, 12 |

An odd multiple of $A$ or any multiple of $2A$ covers all
multiples of $A$. This simplifies the conditions as recorded in
[RESULT.md](RESULT.md). In particular the values of $2^{v_2(3b-1)}$
at $b=11,15,19,23$ are $32,4,8,4$ respectively, so the entire
family is decided at those matching sizes. No negative search
results are used.

## 12. Unequal block widths at the upper boundary

For $b=3,m=11$ we obtain three colours whenever $a=8h$ and $h$
is odd. In particular this goes beyond the direct certificates
in Section 11. The code is [variable.py](variable.py), with one
[finite array](lab/widths.jsonl) and a separate
[checker](variablecheck.py). Here are all the identities to check.

Use $A=8$ copies in the template and the same order of slots as
Section 7, giving 69 slots per copy. In the array $[A,0,W,G,R,S]$,
$W$ lists the base widths, each 8 or 24, summing to 552. The pairs
$(G,R)$ specifying blocks and twice the local centred ranks exhaust
$$\{(g,r):0\le g<|W|,\ r=1-W_g,3-W_g,\ldots,W_g-1\}.$$
The matching always uses width 24 and the first three columns use
width 8. On the remaining eight columns $S$ gives a sign $\pm1$ per
slot in the same order, omitting the first 21 slots of each copy.
At every vertex the sum of signed widths on these eight columns
is zero.

Put $o_g=\sum_{i<g}W_i$. Replicate each copy $h$ times. A slot in
block $g$ with centred rank $R/2$ uses the label
$$o_g h + W_g y + (R+W_g+1)/2.$$
Here $y$ runs through a permutation of $0,\ldots,h-1$ for each
slot. For replica $l$ let $z_0,z_1,z_2$ be the three ranks in
Section 2 at index $l$ and order $h$. On matching edge $i$ use
$y=z_i$. On both sides of row $i$ in the first three columns use
$y=h-1-z_i$. On the remaining slots use $l$ or $h-1-l$ according
as the sign is positive or negative.

This gives a bijection since the positions within each block run
through all residues and levels. Centring $y$ about $(h-1)/2$,
the contributions from these centred levels vanish. At each endpoint
the first three spokes cancel the matching since $3\cdot8=24$.
At each of the first three columns the triple has zero centred sum.
For the other slots this is exactly the signed width condition.
The remaining contribution of a slot is
$$(o_g+W_g/2)h+(1+R)/2.$$
Summing its two coefficients separately gives the following array
identities. Each entry holds for all the vertices indicated in a copy.

| Copy index | $x$ | $u$ | $v$ |
|---|---|---|---|
| 0 | $1752h+6$ | $1656h+3$ | $4840h+5$ |
| 1 through 7 | $1656h+3$ | $1752h+6$ | $4840h+5$ |

These are distinct for $h\ge1$ and every triangle uses all three.

## 13. Appendix on the literal odd case $b=1$

This section is separate from the positive-$s$ problem. Here $q=a(2m+1)$.
There are no three-colour solutions for even $a$. Indeed the type
identity in Section 1 now determines the single matching label in
each copy from its type. Distinct copies have distinct types. Thus $a=2$
is necessary. The exclusions $m\ge4b$ and $a=2,m=4b-1$ in Section 1
work verbatim for $b=1$, leaving only $m=2$.

In that case write $x<y$ for the two matching labels, $X$ for the
mean type. The type identity gives a difference of $2(y-x)/3$
between the types, the larger on the copy with label $x$. Thus
$3\mid y-x$, $X$ is an integer, $4X=55-x-y$ by counting spokes,
and the common third colour is $55-3X$. The divisibilities with
$1\le x<y\le10$ leave only $(1,10),(2,5),(4,7),(6,9)$.

* At $(1,10)$ the third colour 22 exceeds $1+9+8$.
* At $(2,5)$ the copy with label 2 has type 13, so 1 must be used
  on the other copy, paired with 10 for type 11. That forces the
  type-13 pairs to be $(4,9),(6,7)$. The endpoint of colour 11
  would need a sum of 9 from these two pairs, which is impossible.
* At $(4,7)$ the type-12 pairs must be $(2,10),(3,9)$. They cannot
  supply the sum 6 needed at the endpoint of colour 10.
* At $(6,9)$ the endpoint of colour 9 in the copy with label 6
  needs spoke sum 3, while in the copy with label 9 the endpoint
  of colour 11 needs spoke sum 2, already impossible.

This argument is cross-checked by independent enumeration in
[bookcheck.py](bookcheck.py).

**Four-colour subfamilies.** For $a=2$ and even $m$ use Section 2
with $N=2$, $t=0,1$, $R=S=1-t$, $D=1$ and no exchange of blocks.
The group equations hold in each single row. For $m=2$ the sums
are $13,11,17,19$. For $m\ge4$ the formula of Section 2 gives
$U>K$ and $V-1>U$.

For $a=2r$ with $r$ odd and $m\ge\max(3,a-1)$ odd use the same
spoke blocks of size $a$ as in Section 2. The matching labels are
$1+t$, $0\le t<a$. Pair $t=i$ with $t=a-1-i$ for $0\le i<r$.
In each column assign a rank $c$ from $0$ through $r-1$ to each
pair, permuting these ranks. Use the three permutations of Section 2
at order $r$, then pairs of opposite permutations. Thus for each
pair of rows the $c$'s have centred sum zero over the columns.

In each column choose complementary bits $e$ for the two rows in
a pair. In row $t$ use exactly $(m+a-1-2t)/2$ ones, possible by
the hypothesis on $m$. Give the two sides ranks $2c+e$ and
$a-1-(2c+1-e)$ respectively. Both are permutations in each column,
so every label occurs once. Writing $K=(2m+2)a+1$, the independent
vertices have sums $K+2e-1$. Both sides have centred rank total
$(a-1)/2-t$ along every row. Hence the endpoint sums are the two
means from Section 2. For $m\ge5$ these satisfy $V>U>K+1$.
At $m=3$ exchange the blocks in column 1 as in Section 2, raising
$U$ by $3a$ and lowering $V$ by $3a$, so both exceed $K+1$ and
remain distinct. This proves four in all the stated subfamilies.
The implementation is [book.py](book.py).

**Unboundedness and an exact finite test.** With $k$ colours
an unordered pair of endpoint colours and a multiset of $m$ other
colours determine the matching label by subtraction and division by
two. Consequently
$$a\le {k\choose2}{m+k-3\choose k-3}.$$
In particular four is impossible if $a>6(m+1)$. As a crude upper
bound, assign each copy a translated interval of $2m+1$ labels,
with matching label $2m+1$ and pairs $(i,2m+1-i)$, $1\le i\le m$,
before translation. The two endpoint sums are different and both
strictly exceed the common column sum, even after translation.
This gives at most $3a$ colours.

For completeness an exact test in the style of Section 10 is as
follows. For $k$ from 4 through $3a$, sum over $k$-subsets $B$
of $[1,q(q+1)/2]$ and $S\subseteq[1,q]$. Compute
$$
\sum_B\sum_S(-1)^{q-|S|}
\left(\sum_{u<v\ \mathrm{in}\ B}
[y^u w^v]\left(\sum_{i\in S}(yw)^i\right)
\left(\sum_{j,l\in S:\ j+l\in B\setminus\{u,v\}} y^j w^l\right)^m
\right)^a.
$$
The least $k$ giving a positive result is the exact answer. The
inner power chooses the two spokes at each independent vertex,
with their sum in the allowed set and different from the two
endpoint sums. The two coefficient conditions enforce those
endpoint sums. Inclusion-exclusion imposes bijectivity exactly as
in Section 10. Each labelling with at most $k$ colours is counted
for at least one $B$ after orienting each matching edge. We have
no uniform classification of the remaining single-edge cases.
