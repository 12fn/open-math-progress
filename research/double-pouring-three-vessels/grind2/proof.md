# A reduction to prime odd parts for double pouring

This continues `research/double-pouring-three-vessels/` at
`4b4bab0f0285435e5f7a6cb89e4187e816a97a47`. Write [P] for
[`../proof.md`](../proof.md) and [A] for
[`../lemmaX/proof.md`](../lemmaX/proof.md). The problem is Conjecture 17
of Jäger and Lehtilä, arXiv:2504.03039. We use the definitions of [P].
The arguments below concern the remaining lower bounds on pouring distance.
For the consequences for $h$ we invoke [P] Theorems 1 and 4 and [A]
Theorem A.

Put $U=2^M$, $\nu=n/U$, $5<\nu<28/5$, and let $q$ be the odd part of $n$.
A pour on positive contents $x\le y$ replaces them by $2x,y-x$.
We seek a positive triple for which no pair can become equal within
$M$ steps (including zero steps). This is equivalent to failure of
$(M+1)$-pourability, by considering the first zero.

Call such a triple $M$-safe. The earlier results give the lower bound
$h(M+1,3)\ge5U$ and supply witnesses for all $n>5U$ except possibly
in this band when the residual test in Section 6 holds.

**Guide to the partial result.** Write $n=2^e q$. Theorem 1
deals with every composite $q$. Corollary 4 together with Theorems 2, 7, 9,
12, 14, 16, 18, 20 and 23 leaves only primes with $e\ge10$,
and either $q=688650664411$ or $q>2^{40}$.
For $e=10$, Theorem 25 leaves only five exponent classes on two
affine families, all with $M>2^{82}$.
Corollary 6 bounds the number of unresolved sums. Corollary 26 gives
the exact values of $h$ through $N=49$ and uses Theorem 22 to
improve the upper bound by an additive constant. The prime case in general remains open.

All constructions track a distinguished vessel $x$ until it first
loses liquid. Before then we can follow one other entry by (1).
Afterwards we can pull a potential equality back through the
remaining pours. For composite odd parts a divisor forces almost
maximal growth of the pulled-back coefficients, so counting suffices.
For primes we use actual equality segments, arithmetic modulo odd
integers, and in Sections 8, 9, 11–14, 17 and 18 the order constraints imposed
by powers of two. Each finite verification uses the files listed in
[RESULT.md](RESULT.md).

### Changes after referee

The [audit](audit-astra/AUDIT.md) identified two gaps. Section 8 now
handles the nonresidual sum 88 separately. Section 11.3 proves that
intersecting the coefficient sets preserves all simultaneous failures,
with an exact separation check before the intersection. These repairs
leave the earlier theorem statements and certificate data unchanged.
Sections 12–18 extend the valuation results, the prime range and
the endpoint bound beyond the audit.

The [second audit](audit-astra2/AUDIT.md) supplied the correction
to the depth estimate in Section 18.1 and the extra exclusion in
Section 18.3. Section 19 verifies the second referee's
[witness](audit-astra2/N49.md) for the last sum at $N=49$.

**Theorem 1.** If $q$ is composite then such a triple exists.

The proof is uniform in the size of the prime factors. Section 5 uses
a finite integer calculation, specified in full and implemented by
`check_divisor.cpp`.

## 1. Tracking up to the first subtraction from a distinguished vessel

Take the initial triple $(a,b,n-a-b)$, with
$\beta n-a\le b\le\beta n$, $0<\beta<1$.
Track the first vessel $x$ until just before the first step that subtracts
a smaller vessel from it. Call such a step a reversal. Stop earlier if
there is an equality. Label the other two vessels consistently, and
call either one $y$. Write $c=\beta$, $b_0=b$ for the second vessel,
or $c=1-\beta$, $b_0=n-a-b$ for the third.

After $j$ doublings of $x$ and $k$ pours between the other two vessels,
put $T=2^k$. For some integer $0\le m<T$ and $0\le\theta\le1$,
$$
 x=a2^j,\qquad y=Tc n-m(n-x)-Tx\theta,\qquad
 y\equiv T b_0-mn\pmod a.                                      \tag{1}
$$
Indeed this starts with $m=0$. A doubling of $x$ which subtracts $d x$
from $y$, $d=0$ or $1$, averages $\theta$ with $(m+d)/T$.
A pour on the other pair gives $2y-\epsilon(n-x)$ with $\epsilon=0$
or $1$, doubling $T$ and replacing $m$ by $2m+\epsilon$, leaving
$\theta$ unchanged. These rules also give the congruence.

Write $l=M-j-k$, $H=2^l$ and $\lambda=a/H$, so $x=\lambda U/T$.
At a reversal with $0<y<x$ we must have
$$
 -m/T < (Tc-m)\nu/\lambda < 1+(1-m)/T.                          \tag{2}
$$
This follows from $\theta=(Tc-m)\nu/\lambda+(m-y/x)/T$.
More generally, a necessary condition for a line $ux+vy=wn$ with $v>0$
is
$$
 0\le (Tc-m-w/v)\nu H/a+(m+u/v)/T\le1.                         \tag{3}
$$

## 2. The proper divisor and the possible reversal times

Fix a prime $p\mid q$, $p<q$, and use $a=p$. Thus $n\ge3p$.
We will take $1/3\le\beta\le2/5$ and choose the residue of $b$ from
the $p-1$ nonzero residues. Each is represented in
$(\beta n-p,\beta n]$ with all three vessels positive.
Before a reversal the residues modulo $p$ are $0,r,-r$ with $r\ne0$
by (1), so no equality occurs. This is the invariant of [A] Lemma Z.

Suppose there is a first equality by step $M$. Consider the prefix
ending just before the first reversal and take $y$ to be the vessel
about to double. Pull back the equality through the suffix, of length
at most $l$ including that reversal. Starting from some permutation
of $(0,1,-1)$, a pour doubling vessel $i$ and subtracting it from
vessel $j$ acts on a row of coefficients by
$$
 C_i\leftarrow 2C_i-C_j.                                      \tag{4}
$$
Other coefficients stay fixed. The width (maximum minus minimum)
at most doubles each time. With the row now in order $x,y,z$,
put $u=C_x-C_z$, $v=C_y-C_z$, $w=-C_z$ so the equation is
$ux+vy=wn$. Its reduction modulo $p$ gives $p\mid v$.

Here and later the following observation rules out $v=0$ whenever
$q\nmid a$. In the real simplex of sum 1 the equality set is a segment
whose endpoints have denominator dividing 2. Each inverse pour halves
one coordinate and adds that half to another. Thus the preimage segment
for a fixed suffix has endpoints with denominator dividing $2^{l+1}$.
The maps are invertible, so the segment has positive length, and the row
is nonconstant (the transformations preserve constant rows in both
directions). If $v=0$, the first coordinate is constant on that segment.
Then $a2^j/n$ is dyadic, implying $q\mid a$.

Put $t=\lfloor\log_2 p\rfloor$ and $P=p/2^t\in(1,2)$.
Since $0<|v|\le 2^{l+1}$, we have $l\ge t$ and $\lambda\le P$.
We now arrange that $l=t$ is the only possibility. Thus the suffix must
use all $t$ steps, and after choosing the sign, $v=p$. For each
$(c,k,m)$ and suffix row the equation then forces
$$
 y=w(n/p)-u2^j, \qquad T b_0\equiv w(n/p)-u2^j\pmod p.         \tag{5}
$$
It excludes at most one residue of $b$, since $j=M-t-k$ is fixed.
Impossible negative $j$ can simply be dropped.

### Case 1. $P\le5/3$ and $p\ne3$

Take $\beta=1/3$. In (2), $\nu/\lambda>3$ and the fractional part
of $Tc$ is $1/3$ or $2/3$. A negative difference $Tc-m$ is impossible.
A positive difference must be $1/3$ and $m=0$ since the right side
is at most 2 and is at most 1 for $m\ge1$. This gives only
$(c,k,m)=(1/3,0,0)$ and $l=t$, as $l>t$ doubles the lower bound
on $\nu/\lambda$.

### Case 2. $P>5/3$

Set $R=4\lceil t/4\rceil$ and
$$
 \beta=2/5-1/(15\cdot2^R).
$$
Thus $19/48\le\beta<2/5$. We claim that $l=t$ and the number of
possible triples $(c,k,m)$ is at most
$L_t=3+2\lceil t/4\rceil$.

Here are details of the estimates. Always $\nu/\lambda>5/2$, so (2)
allows only the floor or ceiling of $Tc$. For $k=0$ either label may
work with $m=0$, but $l>t$ would require $5\beta<P$,
impossible since $P\le2-2^{-t}$. For $k\ge1$ define $f=\{Tc\}$
and $m_0=\lfloor Tc\rfloor$. The floor requires
$f\nu/\lambda<1+(1-m_0)/T$ and the ceiling requires
$(1-f)\nu/\lambda<(m_0+1)/T$, with $m_0+1<T$ in the latter case.

* At $k=1$ the only possibility is $c=1-\beta$, $m=1$,
  $f=1-2\beta\ge1/5$, hence $l=t$. For $c=\beta$ the floor fails
  since $2\beta\cdot5/2>3/2$, and the ceiling fails since
  $(1-2\beta)5/2\ge1/2$.
* For $2\le k<R$, put $e=2^{k-R}/15\le1/30$. For $c=\beta$,
  the fractional parts in phases $k\equiv0,1,2,3\pmod4$ are respectively
  $2/5-e,4/5-e,3/5-e,1/5-e$. The other label has the complementary
  fractional part.
  In phases 0 and 2 both distances to the endpoints are at least
  $2/5-1/120$ (here $k\le R-2$, so $e\le1/60$,
  with phase 2 having smaller distance $2/5+e$, and phase 0
  having $e\le1/240$). At $k=2$ the floor with $c=\beta$ has
  $f\ge 3/5-1/60$ and $m_0=1$, and the other floor has $m_0=2$.
  Both ceilings have $(m_0+1)/T\le3/4$. For $k\ge4$ the two right
  sides are at most $1-19/48+2/16$ and $29/48+1/16$ respectively.
  These bounds exclude both phases.
  In phase 1, $T\ge32$. The small fraction $1/5+e$ for
  $c=1-\beta$ cannot give the floor because
  $1+(1-m_0)/T\le2/5+2/32<1/2$. For the complementary fraction the
  ceiling fails because $(m_0+1)/T\le2/5+1/32<1/2$.
  The other two tests fail immediately since $4/5-e>3/4$.
  In phase 3, $T\ge8$ and the smaller fraction is $1/5-e\ge1/6$.
  Only its floor and the other label's ceiling can work. Neither
  works for $l>t$ since then $\nu/\lambda>5$,
  $m_0\ge3T/8$ for $c=\beta$ (use $T\beta=2T/5-e$ and
  $f=1/5-e$), and the larger label's ceiling divided by $T$ is
  at most $29/48+1/8$.
* For $k\ge R$ the fractions are $1/3,2/3$, since
  $\{2^R\beta\}=1/3$. The bounds just given for $k\ge4$ exclude
  both tests.

This proves the count, two labels at $k=0$, one at $k=1$ and at
most two for each phase 3 before $R$.

### Three small primes

For $p=3$ take $\beta=2/5$. The phase estimates above apply with
$e=0$ for all phases, without a transition at $R$. At $k=0$ only
$c=2/5$ is possible because $P=3/2$. At phase 3 the ceiling is
excluded by $(m_0+1)/T=3/5+1/(5T)<2/3$ and the floor requires
$2/3<3/5+6/(5T)$, hence $T=8$ (the next such $T$ is 128).
The only possible $l$ is 1. After that reversal equality requires
$y=x/3$ or $y=(n-x)/3$ or $2x=n$ (already excluded). At $k=0,1,3$
the lower bounds for $y/U$ from (1) are strictly greater than
$1/2,1/4,1/16$ respectively, which are $x/(3U)$.
At $k=1,3$ we have $4x<n$, excluding $(n-x)/3$ too. Only one
residue can be lost.

**Example giving witnesses with no computation.** For $M\ge5$ every
multiple of 24 in the open band is residual by the test with $k=2$.
Its odd part is a multiple of 3 greater than 3, since no power of
two times 3 lies in the band. In the $p=3$ argument just given,
the only possible loss has $k=0$, $x=3U/2$, $y=(n-x)/3$.
Choose the unique $b$ in $(2n/5-3,2n/5]$ in residue class 1
modulo 3, using class 2 instead if $n/3-U/2\equiv1\pmod3$.
Then $(3,b,n-3-b)$ works. For instance $n=5U+64$ has these
properties for every even $M\ge8$.

For $p=5,7$ the rows at one step before completing the pullback have
sorted gaps $(1,3),(3,1),(1,2),(2,1)$ if the width exceeds 2
(from (4) on the initial row). The final update is $C_y\gets2C_y-C_x$.
For $v>4$ the old $C_y$ must be the largest. For $p=5$ the possible
$(u,w)$ are $(-3,0),(3,3),(-1,0),(1,1)$. At $k=0$, $y/U>5/3-5/4>1/4$ excludes $(-1,0)$,
so at most three residues are lost.

For $p=7$ the possibilities are $(-1,0),(1,1)$. At $k=0$ the
larger label has $y/U>5(29/48)-7/4>1$, while the two target values
$x/7,(n-x)/7$ are below $U$. At $k=1$ only the second target can
work since $y/U>5(5/24)-7/8>1/8$. At $k=3$ only the first can work
since $8x<n$. Thus at most $2+1+2=5$ residues are lost.

## 3. Counting the suffixes

We now assume $p\ge11$. We may ignore all pouring inequalities in
the suffix. Fix the labels $x,y,z$ with the first step doubling $y$
and subtracting it from $x$. Count words together with an ordered final
equality such that the coefficient difference $v=p$. We will show
that this count, times the phase count from Section 2, is less than
$p-1$. The sign convention costs no further factor, as both orientations
of the equality are available.

The following elementary process will be used in both directions.
Apply (4) to a permutation of $(-1,0,1)$. Disregard common translations,
sort, and encode a row as $(0,X,W)$ with width $W$.
At depth $d$ retain only
$$
 W>2^d,\quad (X,W)\not\equiv(0,0)\pmod 2.
$$
The normalized width $W/2^{d+1}$ never increases. The gcd of differences
can acquire only factors of 2, by inverting (4), and never loses a
factor. Thus retained pairs have $\gcd(X,W)=1$, and all entries are
distinct (a tie would force $W=1$). The retained transitions on
$(X,W)$ are the following six, dropping any output failing the tests.
$$
 (2X,W+X),\quad(W+X,2W),\quad(X,2W-X),\quad(X,2W),\quad
 (W,2X),\quad(W-2X,2W-2X).                                  \tag{6}
$$
These are obtained by updating the minimum with the middle or the
maximum as the subtracted entry, the maximum with the middle or the
minimum, or the middle with the minimum or the maximum. In the last
two cases only an update outside the old interval can pass the width test. For
instance $2X\le W$ cannot pass since the old $W$ is at most $2^{d+1}$.
Count transitions with multiplicity. A sorted history and the assignment
of the three labels **at its end** determine all prior labels, since
each transition records the two ranks used and the new order.
Consequently the number of such histories ending at a particular
$(X,W)$ also bounds histories to any fixed ordered endpoint up to
translation, with arbitrary initial permutation.

For $3\le t\le16$ enumerate this process to depth $t-1$. All needed
rows survive, since their width must still grow to at least $p>2^t$
and their differences must have gcd dividing the odd $p$. At that
point $W\le2^t$. To have $2C_y-C_x-C_z=p>2^t$ the old $C_y$ must
be largest, so $2W-X=p$. Count two ways to label the other entries.
The first test of Section 5 verifies the claimed bound.

### Splitting longer words

Let $t\ge17$, $h=\lceil t/2\rceil$, $g=t-1-h$.
Pull the final equality back through the last $h$ moves to get a row
$C$. In the other direction pass the variation $(0,1,-1)$ in the
initial $x,y,z$ through the first reversal, getting $(-1,2,-1)$,
then through the next $g$ moves, obtaining $D$. Here a variation is
just a column vector to which we apply the same linear pouring maps.
The total coefficient of this variation in the final equality is
$$
                         C\cdot D=p.                            \tag{7}
$$

The column calculation uses exactly the same process (4). Indeed write
a zero-sum column as $(B_2-B_3,B_3-B_1,B_1-B_2)$. The initial
$(-1,2,-1)$ comes from $B=(0,1,2)$.
Doubling the first entry of the column and subtracting it from the
second replaces $B_3$ by $2B_3-B_2$. Permutations give all six
possibilities bijectively (an odd permutation of the coordinates also
changes the sign in the cyclic-difference convention, which commutes
with (4)). In particular $V=\max |D_i|$ is the width for $B$.
The sum of positive entries of a nonzero zero-sum triple is its maximum
absolute entry. It follows that, with $W$ the width of $C$,
$$
  p\le WV,\qquad W\le2^{h+1},\quad V\le2^{g+1}.
$$
In particular the two normalized widths have product at least $P/2$.
Both exceed $1/2$, and when $P>5/3$ both exceed $5/6$.
The parity test is necessary on each side of the split by (7).
All intermediate rows therefore survive on both sides.

For one sorted row history of length $h$, relabel the coordinates
at the split by increasing $C$, so (7) is $X D_2+W D_3=p$.
The possible integer values of $D_2$ are spaced by $W$, since
$\gcd(X,W)=1$. Each determines all of $D$. Since $|D_2|\le2^{g+1}$
and $W>2^h$, there are at most two choices if $t$ is even, one if
$t$ is odd.

For each choice of $D$, count sorted histories of length $g$ to its
associated $B$ up to translation, as in (6). This is an upper bound
even though we relabelled the column at the split, since its starting
column in the new order is some permutation of $(-1,2,-1)$.
For each history the ordering of $B$ at the end is fixed by $D$.
Reconstruction gives the whole labelled column word in these coordinates,
including the starting column after the reversal. Its entry 2 identifies
$y$, leaving at most two ways to assign $x,z$. The row history now
determines the other part of the word and the ordered final equality.
In summary the multiplier for the column choices and labels together is
4 for even $t$, 2 for odd $t$.

## 4. Bounding arbitrary lengths by finite calculations

We detail the integer bounds to make the computation independently
reproducible. Use two modes $i=0,1$ for $P\le5/3$ and $P>5/3$.
Put $s_0=1/2$, $s_1=5/6$. At depth $d$ use coordinates
$$
 (x',w')=120(X,W)/2^{d+1}.
$$
A bin is given by their two floors $b,j$, with $60\le j\le120$,
$0\le b\le j$. Forward bins also record the nonzero pair
$(X,W)\bmod 2$. Inverse bins need no parity. All maxima of empty
sets below are taken as zero.

**Forward bounds.** For the number of continuations of length zero,
use the indicator of $j\ge120s_i$. To extend this table one step, for
each map in (6) divide its linear output by 2 in the scaled coordinates.
Use the largest previous bound in any bin possibly hit, with the output
parity given by the corresponding unscaled integer map. Use zero for
vanishing parity. Sum the six maxima. This bounds the number of ways to
continue while ending above the required width.

**Inverse bounds.** For a fixed exact endpoint, the pair of coordinates
that have equal parity is unique, since parity is nonconstant.
One of this pair was just updated using the other. Undoing (4)
replaces the updated entry by their average. For an adjacent pair, the choice
which leaves both extremes unchanged is impossible, since doubling the
normalized width would exceed 1. Thus for the two possible adjacent
pairs there is at most one choice each, with maps in scaled coordinates
$$
 (x',2w'-x'),\qquad(2x',w'+x').
$$
For the two extremes both choices must be allowed. If $2x'<w'$ the
two maps are
$$
 (w'-2x',2w'-2x'),\qquad(2x',w'),
$$
and if $2x'>w'$ they are
$$
 (2x'-w',w'),\qquad(w',2x').
$$
A tie after averaging is impossible for a retained predecessor.
These formulas follow by sorting after averaging and multiplying the
scale by 2. Take a maximum of the previous table over bins possibly
reached for each map. The new bound is the maximum of the first two
individual maxima and the two sums for the extremes. This is valid
because the exact endpoint fixes which pair has equal parity and which
side of the midpoint contains the middle coordinate. These bounds
apply to the number of histories reaching one exact endpoint, not the
sum of multiplicities within a bin.

**Bin convention.** Use the full half-open unit square at the input.
For a linear output component $(A x'+C w')/d$ with $d=1$ or 2,
take the minimum floor using numerator
$A b+C j+\min(A,0)+\min(C,0)$.
For the maximum floor use
$A b+C j+\max(A,0)+\max(C,0)$, subtracting 1 from the numerator
if either coefficient is positive because the upper endpoint is
then excluded. Take the rectangular product of the two ranges, ignoring
bins outside the indicated domain or violating monotonicity of the width
bin (nonincreasing forward, nondecreasing inverse). This deliberately
overcounts. It does not require independence between the components.

**Initialization and combination.** Enumerate (6) from $(1,2)$
through depth 13 exactly. In each forward bin record counts of histories
and in each inverse bin record the maximum multiplicity of any one
exact pair. For $h>13$ let $F_i(h)$ be the sum of depth 13 counts
weighted by the forward bounds for $h-13$ remaining steps. For $g>13$
apply $g-13$ inverse iterations to the depth 13 maximum multiplicities
and take the largest output in bins $j\ge120s_i$ to get $I_i(g)$.
For $g\le13$ take this largest multiplicity directly at depth $g$.

For $h>13$ an upper bound for suffixes, **including** the phase count,
is therefore
$$
 B_i(t)=(4\text{ if }t\text{ even, else }2)\,
 (1\text{ if }i=0,\text{ else }L_t)\,F_i(h) I_i(g).          \tag{8}
$$
For $h\le13$ use the exact depth $h$ counts grouped by width bin $j$.
For each $j$ multiply the count by the maximum depth $g$ multiplicity
over bins of width index $r$ satisfying
$6(j+1)(r+1)>(3+2i)120^2$. Sum and use this in place of the product
in (8). This restriction uses the lower bound on the product of
normalized widths in Section 3.

Finally use 30 forward and inverse iterations, each starting from the
constant 1 table with the same bin rules, and take the global maxima
$A_+,A_-$. They bound arbitrary blocks of 30 retained steps, forward
from one row and backward from one exact endpoint, respectively.
For $t= t_0+60m$ with $30\le t_0\le89$ and $m\ge0$, the two half
lengths increase by $30m$. Truncate the last $30m$ row steps, and
undo $30m$ column steps before using the shorter bound for a fixed
endpoint. The shorter normalized widths are at least as large.
Hence a valid bound is
$$
 B_i(t_0)(A_+ A_-)^m\,3^m .
$$
Here $L_{t+60}=L_t+30\le3 L_t$ for $t\ge30$. This argument bounds
the actual counts and needs no submultiplicativity assumption about
the rounded tables.

## 5. Finite inequalities and conclusion for composite odd parts

The standalone calculation is [check_divisor.cpp](check_divisor.cpp).
It verifies the following and compares the bounds with
[divisor.txt](divisor.txt).

* At $3\le t\le16$, for every odd $2^t<p<2^{t+1}$, the direct count in
  Section 3 times the applicable phase count is less than $p-1$.
* At $17\le t\le89$ both bounds satisfy $2B_i(t)<(2+i)2^t$.
* $A_+=29825571934460$, $A_-=6924$, and $3A_+A_-<2^{60}$.

All computations are integral. The direct counts fit in signed 64 bits
by the bound $2\sum_{d=0}^{15}6^d$. At depth at most 13 the enumeration
guards its vector size before storing any multiplicity as an int.
The forward table entries are bounded by $6^{33}$, the inverse entries
by $10^8\cdot2^{33}$, and the depth 13 count sum is below $10^8$.
Before forming products the program also checks bounds $2^{86}$ and
$2^{25}$ for the sums and maxima, so signed 128 bits suffice even with
the multipliers of (8). Grid arithmetic uses numbers below $10^7$
in absolute value.

The block estimate extends the second inequality to every $t\ge17$.
For $i=0$ we have $p-1\ge2^t$, and for $i=1$ and $t\ge17$,
$p-1\ge(3/2)2^t$. Thus fewer than $p-1$ nonzero choices of $b\bmod p$
can be excluded. Choosing a remaining residue proves Theorem 1.

## 6. Families along prime chains

**Theorem 2.** For every $M\ge3$, Lemma X holds in the open band
$5<\nu<28/5$ whenever $q<2^{32}$.

For $3\le M<12$ we use [small.txt](small.txt) and
[check_small.py](check_small.py). The latter enumerates every even
$n$ in the band and keeps it if, for at least one $k=2,6,10,\ldots<M$,
$$
                 n-2^{M-k}<6U,\qquad 2^{k+1}\mid n-2^{M-k}.
$$
This is exactly the residual criterion in [P]. For each such $n$ the
row $n,a,b$ gives a witness $(a,b,n-a-b)$. The checker tests positivity
and pairwise inequality at the root and after every sequence of at
most $M$ steps, branching on all three pairs, always doubling the
smaller and replacing the larger by the difference. This verifies 307
sums. The witnesses were obtained using [A]'s
[`mina.cpp`](../lemmaX/scripts/mina.cpp). Verification is independent
of the search.

Assume henceforth $M\ge12$. In fact the rest of this argument covers
the whole open band at these $M$ for prime $q<2^{32}$, without a
residual restriction. Together with Theorem 1 this suffices since
$5<\nu<28/5$ excludes powers of two.

Write $n=q2^e$, $B=2^{M-e}$, so $\nu=q/B$. Here $e\le M$ since a
larger $e$ would make $\nu$ an even integer. The following construction
handles all $e$ compatible with the given $q$ simultaneously.

### 6.1. A sufficient condition for one family

A row $(L,J,a,p,d)$ of [chains.txt](chains.txt) specifies the closed
band $L/S\le\nu\le J/S$, $S=10000$, and an odd integer $a$ coprime
to $n$ (we check $q\nmid a$ when applying a row). The symbol $p$
is now just a numerator. Put
$$
 \alpha=p/d,\qquad r=-\lfloor a\alpha\rfloor,\qquad
 \beta=a\alpha+r,\qquad b=a\lfloor\alpha n\rfloor+rn.
$$
We require $3\le a\le255$, $0<\beta\le1/2$ and
$5\cdot4096\beta>a$. Hence $\beta n-a<b\le\beta n$ and both
$b$ and $n-a-b$ are positive. Use (1) with the two choices of
$(c,r_0)$ equal to $(\beta,r)$ and $(1-\beta,1-r)$ respectively.
In either case $b_0\equiv r_0 n\pmod a$.

First consider an equality between the two other vessels before any
reversal. It has $(u,v,w)=(1,2,1)$. Necessarily
$$
  2(Tr_0-m)\equiv1\pmod a.
$$
For testing (3) we may put $l=0$, since the resulting expression for
$\theta$ is the convex combination of the original one with weight
$1/H$ and $(m+1/2)/T\in[0,1]$ with weight $1-1/H$. We reject a row
if this congruence and the relaxed test (3) are simultaneously possible.

The remaining cases are a direct equality $x=y$ before a reversal or a
first reversal doubling $y$ at the expense of $x$, followed by equality
within the remaining steps. Both require $0<y\le x$. Thus, by (1),
$$
 -m/T\le (Tc-m)\nu H/a \le 1+(1-m)/T.                         \tag{9}
$$
In particular $-1\le (Tc-m)\nu H/a\le2$. If (9) holds for
$l\ge11$ it holds at $l=11$ with the same $k,m$, since the interval
contains 0. We reject any row allowing (9) there. For $0\le l\le10$
we use the following list of segments.

### 6.2. Enumeration of possible equalities

Project the simplex to the first two coordinates, labelled $x,y$,
and divide by the total sum. Include $x=y$ at every $l$, giving
$(-1,1,0)$ with first coordinate in $[0,1/2]$. For $l\ge1$ also
pull back the three equality segments through every word of at most
$l-1$ pours and then through the first reversal. With denominator 2
the initial segments have integer endpoint pairs
$$
 ((0,0),(1,1)),\quad ((2,0),(0,1)),\quad ((0,2),(1,0)).
$$
At each preliminary stage double the denominator, keeping the old
segments as well as applying each inverse pour to both endpoints of
each segment. At an endpoint $(x,y,z)$ in numerator units an inverse
pour that had doubled the first vessel and subtracted it from the
second gives $(x,2y+x,2z)$ at the doubled denominator. Permuting
gives all six rules. This constructs the claimed list by induction.
Coincident segments may be stored once.

Before the final inverse step the denominator is $H$. That inverse
step sends $(x,y)$ to $(2x+y,y)$ with denominator $2H$.
If the resulting endpoints are $(i,y),(j,Y)$ in numerator units,
the line has coefficients
$$
        (2H(y-Y),\ 2H(j-i),\ jy-iY).
$$
Ignore $i=j$ by the dyadic argument of Section 2. Divide through by
the gcd with sign chosen to give $v>0$. For a candidate on the segment
we require
$$
          \min(i,j)\nu T\le 2a\le\max(i,j)\nu T.               \tag{10}
$$
This uses $x/n=a/(TH\nu)$. For the direct equality use endpoints 0
and $H$ for this test. We can also discard $x\ge n$.
Each primitive line with $v>0$ has $v\le2H$ by the width bound on
(4), since an equality was pulled back through at most $l$ pours.

For every surviving line test (3). Also put $R=Tr_0-m$. Equation (1)
and the line equation give
$$
        (w-vR)n-ux\equiv0\pmod{av}.
$$
As $x=a2^j$ and $\gcd(n,a)=1$, we need $a\mid w-vR$.
Put $z=(w-vR)/a$ and let $h$ be the odd part of $v$. Reducing
$zn-u2^j$ modulo $h$, multiplying by $TH$, and cancelling $2^e$
gives
$$
                     zTH q\equiv uB\pmod h.                    \tag{11}
$$
Only $R\bmod a$ is needed to find $z\bmod h$, as a change by $a$
changes $z$ by $-v$. A common prime of $z$ and $h$ would divide
$w$ and, by (11), $u$, violating primitivity. Thus either the line
is impossible or (11) excludes a single residue of $q/B\bmod h$
from the family. If $h=1$ this excludes everything. We keep the
union of all excluded classes. A prime $q$ lying in the indicated
band, coprime to $a$ and outside this union admits the witness just
specified. This follows by taking a first equality and splitting the
word as in Section 2, with the direct cases included above.

### 6.3. Finite tests for all phases

Here are details justifying the loop bounds and interval arithmetic in
[check_chains.cpp](check_chains.cpp). Write $d=2^b d_0$ with $d_0$
odd, $K=\max(9,b)$, and let $P$ be the least positive integer for
which $d_0\mid2^P-1$. The checker requires $b\le16$, $P\le10$,
$0<p<d\le2^{22}$ and $50000\le L<J\le56000$.

* Test $0\le k<K$ individually. Each $K\le k<K+P$ represents all
  $k'=k+sP$ for $s\ge0$. Take $m=\lfloor Tc\rfloor+\delta$ where
  $|\delta|\le\lfloor 2aS/(LH)\rfloor+2$. This suffices by (9).
  For the other pair test at $H=1$ it suffices too, since
  $|Tc-m-1/2|\le aS/L$. In individual phases require $0\le m<T$.
  For a group retain all offsets in range.
* In a group the same $\delta$ gives the same $Tc-m$ and the same
  $R\bmod a$ at every $k'$. Indeed $d\mid 2^{k'}-2^k$ and
  $c-r_0=\pm ap/d$. For the range test (10), $T\ge512$ and
  $2a\le510$ force the smaller endpoint to be zero and then any
  positive larger endpoint suffices. Thus (10) is independent of the
  representative chosen within this group.
* Test (3) over the closed band by enclosing its left-hand
  expression between the smallest and largest values obtained at the
  two band endpoints. For a group include the values at the infinite
  limit of the group as well, replacing $(m+u/v)/T$ by $c$.
  This is valid since $(m+u/v)/T=c+(u/v-(Tc-m))/T$.
  Test (9) in the same manner, asking if the interval of values of
  $(Tc-m)\nu H/a+[m-1,m]/T$ meets $[0,1]$. It suffices that the
  lower bound is at most 1 and the upper bound at least 0.
  For individual phases one may skip (9) and the lines when
  $aS\ge JTH$, since then $x\ge n$ even at the upper endpoint.
  This never skips the depth cutoff $l=11$.
* When recording (11) in a group, include the orbit of the residue
  under multiplication by $2^{-P}$ modulo $h$, stopping on return.
  This is a permutation since $h$ is odd. It accounts for every
  possible $T$ in that group.

All these tests are necessary conditions for a failure of the witness,
so widening an interval or adding a residue to the excluded set is
safe. The checker uses signed 128-bit arithmetic in the interval
calculations. More explicitly $T\le2^{25}$, $|m|<2^{26}$,
$H\le2^{11}$, and $|Tc-m|<2^7$ by the offset restriction.
The line coefficients in absolute value are at most $2^{22}$
by the endpoint formulas, with $v\le2^{11}$.
Thus even $( (Tc-m)v-w)d H$ times a band numerator and $T$ has
absolute value below $2^{100}$. The same bound holds for the offset
and denominator terms. Array indices and small integer operations
fit signed 32 bits, and the sieve products and band comparisons use
64 bits where necessary.

### 6.4. Prime coverage

The finite claim verified is as follows. For each power $B$ of
two starting at 1 with $5B<2^{32}$, sieve the interval
$$
      5B+1\le q\le\min(2^{32}-1,\lfloor(28B-1)/5\rfloor).
$$
The checker sieves primes below $2^{16}$ first. For each such prime
$i$ it strikes out multiples in the interval starting at the larger
of $i^2$ and the first multiple there. This suffices because a
composite in the interval has a prime factor below $2^{16}$.
For each prime left, at least one row of [chains.txt](chains.txt)
satisfies the sufficient condition in Section 6.2, with the excluded
classes computed as above. To speed up the search the checker indexes
each row by all possible values of $\lfloor 10000q/B\rfloor$ in
$[L,J]$, still checking both band inequalities. The 3,097 rows cover
all 30,641,907 such pairs. The band inequality allows at most one $B$ per $q$.
This completes Theorem 2. In particular the entire prime chains with
$q=11,41,43$ in the residual set are included.

## 7. A second hand construction and consequences


When writing $s=n/U$ modulo an odd integer we use the inverse of $U$
in that ring. We first isolate an elementary result that handles prime
odd parts of unbounded size, with no finite search.

**Proposition 3.** Suppose $M\ge3$, $21/4<\nu<28/5$,
$s\equiv2\pmod3$ and $s\not\equiv0,1\pmod5$. Use $a=5$ and the
unique integer $b$ in $(n/3-5,n/3]$ with $3b\equiv n\pmod5$.
Then $(5,b,n-5-b)$ is an $M$-safe state.

The entries are positive. Apply (1) with $\beta=1/3$, and put
$D=3(Tc-m)$. Thus $D$ is an integer prime to 3 and
$3y\equiv Dn\pmod5$. Consider a first equality.

For an equality of the other pair before any reversal one has
$2D\equiv3\pmod5$, since $5\nmid n$. By (3) it requires
$$
             0\le (2D-3)\nu H/30+(m+1/2)/T\le1.
$$
The nonzero odd multiple $2D-3$ of 5 must be $5$ or $-5$, as
$\nu>21/4$. Hence $D=4$ or $-1$. In either case
$(m+1/2)/T=c\mp5/(6T)$ lies in $[1/8,7/8]$ when $T\ge4$,
and in $[1/4,3/4]$ when $T\le2$ by the range of $m$. This is
impossible since $\nu/6>7/8$. A direct $x=y$ would require
$5\mid D$ and $0\le D\nu H/15+(m-1)/T\le1$.
Negative $D$ is impossible. For positive $D$ the first term
exceeds $7/4$, forcing $T=1$, where $D=1$ or $2$.

It remains to consider a reversal. By (2),
$$
                 -m/T<D\nu H/15<1+(1-m)/T.
$$
For $l\ge3$ the absolute value of the middle term exceeds 2.
At $l=1$ only $D=-1,1,2$ are possible. The only step left is the
reversal, after which equality requires $2x=n$, $3y=x$, or
$3y=n-x$. The first is impossible since $2x\le5U<n$. The second
would require $D\equiv0\pmod5$. The third needs $4x>n$, so
$T=1$ and integrality requires $s\equiv5/2\equiv1\pmod3$.

At $l=2$ the displayed inequality forces $D=1$ and $m=0$.
Thus $T=1$, $c=1/3$, $x=5U/4$ and
$y\ge n/3-x>U/2$. After the reversal write
$$
              X=x-y,\qquad Y=2y,\qquad Z=n-x-y.
$$
We have $X<3U/4$, $Y>U$, $Z>5U/2$ and $Z>X+Y$ because $y<x$.
Thus the three are already distinct. There is at most one further move.

* On $X,Y$, the only possible equality requires $Y=3X$,
  giving $5y=3x$ and $y=3U/4$. But $3y\equiv n\pmod5$ would
  give $s\equiv9/4\equiv1\pmod5$.
* On $X,Z$ we have $Z>3X$ and $Z-X>Y$, so equality needs
  $2X=Y$, or $2y=x$. This contradicts $3y\equiv n\not\equiv0\pmod5$.
* On $Y,Z$ we have $2Y>X$ and $Z-Y>X$, so equality needs $Z=3Y$,
  or $7y=n-x$. Modulo 5 this contradicts $3y\equiv n\not\equiv0$.

These contradictions prove the proposition.

**Corollary 4.** Every residual sum in the open band with $8\nmid n$
has a witness. This also holds without using Sections 3–6.

Indeed $2^{k+1}\mid n-2^{M-k}$ with $k\ge2$ requires
$M-k=1$ or $2$. In the first case $M\equiv3\pmod4$, $n=5U+2$.
In the second $M\equiv0\pmod4$, $n=5U+4$ or $11U/2+4$.
In the first two formulas the odd part is $5\cdot 2^k+1$, a multiple
of 3 greater than 3. The $p=3$ proof of Section 2 applies. In the
last formula $U\equiv1\pmod{15}$ and $s\equiv11/2+4\equiv2\pmod{15}$.
This is in the range of Proposition 3 whenever in the open band.

**Corollary 5.** $h(N,3)=5\cdot 2^{N-1}$ for $1\le N\le33$.

By [P] and [A] it suffices to handle residual sums in the open band
with $M=N-1\le32$. For $M<3$ the residual criterion is empty.
If $8\mid n$ the odd part is at most $n/8<(28/5)2^{29}<2^{32}$.
Theorem 2 and Corollary 4 suffice.

**Corollary 6.** The number of unresolved sums is $O(2^M/M)$
as $M\to\infty$. Their proportion among residual sums in the open
band tends to zero.

To see this, the product of the primes in $(m,2m]$ divides
$\binom{2m}{m}\le4^m$. Thus there are at most $2m/\log_2 m$ such
primes when $m\ge2$. For each $e\le M/2$ the possible odd parts lie
in $(4\cdot2^{M-e},8\cdot2^{M-e}]$. Summing the displayed estimate
over these $e$ gives $O(2^M/M)$. For $e>M/2$ even the sum of the
trivial counts is $O(2^{M/2})$. The denominator for the proportion
is of order $2^M$ since all multiples of 8 in the band are residual
for $M\ge5$, using $k=2$.

## 8. Exactly three factors of two

**Theorem 7.** For $n\equiv8\pmod{16}$ in the open band there is an
$M$-safe state for every $M\ge3$.

At $M=3$ there is no such integer in $(40,44.8)$. At $M=4$ the
only one in $(80,89.6)$ is $88$. The only candidate $k=2$ gives
$88-2^{4-2}=84$, which is not divisible by 8. Thus $88$ is
nonresidual and [P] Theorem 4 gives the 4-safe witness $(1,35,52)$.
[check_small.py](check_small.py) also verifies it directly, separately
from the 307 residual sums. For $5\le M\le11$, take $k=2$.
Both $n$ and $2^{M-2}$ are divisible by 8 and $n-2^{M-2}<6U$,
so every such sum is residual and covered by Section 6.

We give a hand argument for $M\ge12$. It develops the size-2
construction studied numerically in [P] Section 7.4 and [A] Section 5.3.

Write $n=8q$ with $q$ odd, and $\Delta=n-5U\ge8$.
If $5\mid q$ we can use Section 2 with $p=5$.
Otherwise choose $h$ and $b$ by
$$
\begin{array}{c|rrrr}
 q\bmod 5&1&2&3&4\\\hline
 h&3&-9&-1&-3
\end{array}
\qquad 5b=3n/2+h.
$$
Then $b$ is an odd integer. Start from $(2,b,n-2-b)$.
We will show it works except possibly in the following three cases,
each having another witness.
$$
\begin{array}{c|c}
 n&\text{condition}\\\hline
 5U+8&M\text{ odd}\\
 11U/2+8&M\text{ odd}\\
 21U/4+8&4\mid M
\end{array}                                                     \tag{12}
$$

### 8.1. Tracking the second vessel

Use Section 1 with $a=2$ and $c=\beta=3/10$, tracking $y$ initially
equal to $b$. The initial $\theta_0=-h/10$ may be negative, but the
recurrences of (1) still apply. Number the doublings of $x$ starting
at $i=0$, and let $r_i$ be the number of other-pair steps before that
doubling. If $m_r=\lfloor m/2^{k-r}\rfloor$ is the prefix of the
$k$ binary digits of $m$, then
$$
 d_i=(m_{r_i}+\epsilon_i)/2^{r_i},\quad \epsilon_i\in\{0,1\},
 \qquad
 \theta=2^{-j}\left(\theta_0+\sum_{i<j}2^i d_i\right),\quad
 -0.3/2^j\le\theta\le1.                                        \tag{13}
$$
All decimals here denote exact rationals. The $r_i$ are
nondecreasing. The important additional information is
$$
 W=T\sum_{i<j}2^i d_i=\frac{Tb-m(n-x)-y}{2}.                   \tag{14}
$$
This follows by substituting (13) in (1), or tracking the individual
subtractions. Each summand on the left is divisible by
$2^{k-r_i+i}$. Thus if $W$ has 2-adic valuation $s$, some $i\le s$
with $i<j$ has $r_i\ge k-s$. This forces the remaining doublings to
occur with most of the digits of $m$ already fixed.

Consider a first equality in at most $M$ steps and stop as in Section 1.
If $k=0$, there can be no direct equality. Both $y,z$ are odd,
$x$ is even, and for $j\ge1$ the sum $n-x$ is a multiple of 4.
At $j=0$ the two odd entries are distinct by their sizes.
A reversal would have $l\ge1$, so $x\le U$ and
$y\ge0.3n-x>U/2$, $z\ge0.7n-x-0.6>U$. This leaves only
$l=1$ and a reversal doubling $y$. None of $3y=x$, $3y=n-x$,
$2x=n$ is possible, since $4x<n$ and $3y>x$.

For $k\ge1$ an equality with $x$ or a reversal needs one of the
other vessels at most $x$. From (1) this requires
$$
 \theta=0.3+D(\nu H/2-1/T)+\rho/T,\quad
 D=0.3T-m',\qquad |\rho|\le1,                                  \tag{15}
$$
where $m'=m$ and $\rho=-y/x$ if $y\le x$, or $m'=m+1$ and
$\rho=z/x$ if $z\le x$. Equality $y=z$ instead requires the same
formula with $m'=m+1/2$ and $\rho=0$.

Here is the complete reduction of (15). For $k\equiv1,2,3,0\pmod4$
the fractional parts of $0.3T$ are $0.6,0.2,0.4,0.8$, respectively.

* For integral $m'$, at $T\ge8$ we can discard $|D|\ge0.4$
  by (13), since $0.4(2.5-1/8)-1/8>0.7$.
  At $T=4$ the alternatives to $D=0.2$ have $|D|\ge0.8$ and
  also fail. At $T=2$, $D\ge0.6$ gives $\theta>1$, while
  $D\le-0.4$ gives $\theta\le1-\nu H/5$. This fails when $H\ge2$
  and when $H=1$ it is at most $-8/(5U)<-0.3/2^j$.
  For $|D|=0.2$ even $H=2$ is impossible, since
  $0.2(5-1/4)-1/4=0.7$ and $\nu>5$.
  At $H=1$, $D=-0.2$ implies $T\ge16$ and
  $\theta< -0.2+1.2/T\le-0.125$, impossible for $j\ge2$.
  For $j\le1$ we have $T\ge2048$, giving
  $-0.27<\theta<-0.19$. This is below the lower bound for $j=1$
  and misses all four $\theta_0$ for $j=0$.
* For half-integral $m'$ the nearest possible $D$ in the four
  phases is respectively $0.1,-0.3,-0.1,0.3$. The farther choices
  have $|D|\ge0.7$ and fail. For $-0.3$ we have $T\ge4$ and
  $\theta<-0.3$. For $0.3$ we have $T\ge16$ and $\theta>1$.
  For $0.1$ we need $H\le2$. For $-0.1$ and $H\ge2$ we would
  have $\theta<-0.1875$ since $T\ge8$, so $j=0$. But $y=z$ is
  impossible for $j=0$, since then the two entries are even after
  a pair step while $n-2\equiv2\pmod4$.

In particular no reversal remains. The only possible direct
equalities are
$$
\begin{array}{c|c|c|c}
 \text{pair}& k\bmod4 & H & \theta\\\hline
 x=y\text{ or }x=z & 2 & 1 & 0.3+\nu/10+ (\rho-0.2)/T,\quad \rho=\pm1\\
 y=z & 1 & 1,2 & 0.3+\nu H/20-0.1/T\\
 y=z & 3 & 1 & 0.3-\nu/20+0.1/T.
\end{array}                                                     \tag{16}
$$

### 8.2. Equality with the first vessel

Here $m'=0.3T-0.2$ is odd, and (14) becomes
$W=(Tb-m'(n-x)+\rho x)/2$ with $\rho=-1$ for $x=y$ and
$\rho=1$ for $x=z$.

If $k=2$, the positive sign would give $\theta>1$. Thus $m=1$,
$W=2b-n/2\equiv2\pmod4$. When $r_0\ge1$, every $d_i\le1/2$,
as the prefixes at lengths 1 and 2 are 0 and 1. When $r_0=0$,
the congruence forces $r_1=2$ and $d_1=1/4$, since the zeroth
summand of $W$ is divisible by 4 and $8d_1$ must be 2 modulo 4.
Hence $d_0+2d_1\le1.5$ and all later $d_i\le1/2$. In both cases
$$
       \theta\le1/2+(\theta_0-1/2)/2^j.
$$
But the target is $\nu/10=1/2+\Delta/(10U)$ and $2^j=U/4$.
If $\Delta>8$ then $\Delta\ge24$ and $\theta_0\le0.9$ suffices
to exclude it. If $\Delta=8$ then $q\equiv1\pmod5$ and
$\theta_0=-0.3$.

Now $k\ge6$, so the target in (16) lies strictly between $0.78$ and
$0.88$. This excludes $j=0$. For $j=1$, (13) requires $d_0>0.66$.
The only such choice is 1, as $m\le0.3T$ gives the first two
prefixes at most 0 and 1, and all subsequent $d_i$ at most
$0.3+1/8$. But none of $(\theta_0+1)/2$ lies in the target interval.
For $j\ge2$ the numerator $Tb-m'n+(m'+\rho)x$ has valuation 3
as $n\equiv8\pmod{16}$ and $m'+\rho$ is even. Hence (14)
forces $r_i\ge k-2$ for some $i\le2$, $i<j$. Starting there,
$d_i$ and all later values are at most $0.3+4/T\le0.3625$.
For $j=2$ this bounds $\theta$ by $(0.9+1+2\cdot0.3625)/4$,
and for $j\ge3$ by $(0.9+3+4\cdot0.3625)/8$ (further averaging
cannot increase this bound). Both are below $0.78$.

### 8.3. Equality of the other pair

Here $m=\lfloor0.3T\rfloor$, so $m_r=\lfloor0.3\cdot2^r\rfloor$.
In particular $1/4\le d_i\le1/2$ for $r_i\ge2$, with the upper
bound $3/8$ for $r_i\ge3$. These follow directly at $r_i=2,3,4$,
and from $|d_i-0.3|\le2^{-r_i}$ thereafter. We have
$$
              W=(2Tb-(2m+1)(n-x))/4.
$$
If $k=1$, then $j\ge M-2$ and $W$ is odd. Thus $r_0=1$ and
all $d_i\le1/2$. This gives
$\theta\le1/2+(\theta_0-1/2)/2^j$. For $H=1$ the target is
$1/2+\Delta/(20U)$, excluded exactly as for $k=2$ since
$2^j=U/2$. For $H=2$ the target exceeds $3/4$.

Suppose $k\ge3$. We have excluded $j=0$. If $j\ge3$ then $W$ has
valuation 1, so $r_1\ge k-1$. Hence
$\theta\ge(-0.3+6/4)/8=0.15$, excluding the last row of (16).
In the middle row we have $k\ge5$, so
$\theta\le(0.9+1+6\cdot3/8)/8<0.52$, whereas the target exceeds
$0.54$. The same bounds hold for $j>3$ by further averaging.
For $j=1$, $W$ is odd, so $r_0=k$ and $|d_0-0.3|\le1/T$.
Here $T\ge1024$. The four possible centers $(\theta_0+0.3)/2$
are $0,0.6,0.2,0.3$. Even allowing $1/(2T)$ on either side,
they miss the targets in (16), which lie in $(0.019,0.051)$,
$(0.549,0.581)$ or $(0.799,0.861)$.

Finally let $j=2$, $D_*=(n-8)/T$. Substitution of $x=8$ in (14)
gives
$$
 20d_0+40d_1=2h+24\pm D_*,
 \qquad 20H\le D_*<22.4H,                                     \tag{17}
$$
where the sign is positive at $k\equiv1$ and negative at
$k\equiv3\pmod4$. Here $5(2m+1)=3T\mp1$.
The possible left sides are constrained as follows.

* If $r_1=0$ they are $0,20,40,60$.
* If $r_1=1$ they are $0,10,20,30,40$.
* If $r_1=2$ they are contained in
  $\{10,15,20,25,30,40\}$ by $d_1\in\{1/4,1/2\}$ and
  $d_0\in\{0,1/4,1/2,1\}$.
* If $r_1\ge3$ they lie in $[10,25]$ or $[30,35]$,
  since $d_0\le1/2$ or $d_0=1$.

For the minus sign, $H=1$ and the only nonnegative possibilities
within those bounds are 10 for $h=3$, $D_*=20$, or 0 for $h=-1$,
$D_*=22$. For the plus sign at $H=1$, the four target intervals in
the order $h=3,-9,-1,-3$ are $[50,52.4)$, $[26,28.4)$,
$[42,44.4)$, $[38,40.4)$. Only 40 survives, with $h=-3$, $D_*=22$.
At $H=2$ the intervals are $[70,74.8)$, $[46,50.8)$, $[62,66.8)$,
$[58,62.8)$. Only 60 survives, with $h=-3$, $D_*=42$.
Since $M=k+2+l$, these give precisely the possible exceptions (12).

For $5U+8$ with $M$ odd, $q=5\cdot2^{M-3}+1$ is a multiple of 3
larger than 3, handled by Section 2. In the last two cases of (12),
$s=n/U$ is 2 modulo 3. Modulo 5 it is 2 or 4 in the second case
and 2 in the third, by $2^4\equiv1\pmod5$. Both have $\nu>21/4$.
Proposition 3 finishes the proof of Theorem 7.

**Corollary 8.** $h(N,3)=5\cdot2^{N-1}$ for $1\le N\le34$.
Only $M=33$ remains after Corollary 5. By Corollary 4 and Theorem 7
we may assume $16\mid n$, so that
$q<(28/5)2^{29}<2^{32}$ and Theorem 2 applies.

## 9. Exactly four factors of two

**Theorem 9.** Every sum in the open band with $n\equiv16\pmod{32}$
has an $M$-safe state.

It suffices to treat $M\ge30$ and $q=n/16$ prime. Indeed for
$M\le29$ the odd part is less than $2^{28}$, so Theorem 2 and [P]
apply. Composite odd parts are covered by Theorem 1. Here $q>2^{28}$.

Write $Q=q\bmod20$ in $[0,19]$, $\mu=M\bmod4$ in $[0,3]$ and
$\Delta=n-5U$. Choose $h$ from the following table.
$$
\begin{array}{c|rrrrrrrr}
 Q&1&3&7&9&11&13&17&19\\\hline
 \mu\ne2&23&9&1&7&13&-1&11&-3\\
 \mu=2&23&9&1&27&13&-1&-9&-3
\end{array}
$$
We have $h\equiv3q\pmod{20}$. Use
$$
         a=4,\qquad c=3/20,\qquad b=(12q+h)/5.
$$
Thus $b$ is odd, the entries are positive, and $\theta_0=-h/20$
is in $[-1.35,0.45]$. Track $y$ as in (13) with this new $c$.
Now $-1.35/2^j\le\theta\le1$.

### 9.1. Reduction to direct equalities

At $k=0$, $x$ is even, $y,z$ odd, and $n-x$ is divisible by 4.
If there is a reversal at $k=0$, then $l\le3$. Indeed otherwise
$x\le U/4$, $y\ge0.15n-x>x$ and $z\ge0.85n-x-5.4>x$.
Thus $x$ is a multiple of 16. Any suffix giving equality has
$16\mid v$ by the row equation of Section 2 since the doubling vessel
of the reversal is odd. This applies whichever of the other two
vessels doubles. But $v\ne0$ by the dyadic argument, and
$|v|<2^{l+1}\le16$. For the strict inequality, attaining the full
width at the final row update $C_y\gets2C_y-C_x$ with
$|2C_y-C_x-C_z|=2^{l+1}$ requires the previous width to be $2^l$
and $C_x=C_z$ at one extreme. Each update that doubles the width
of a triple with three distinct entries keeps all three distinct.

At $k=1$ we have $y,z\equiv2\pmod4$. Thus neither equals $x$,
and they cannot be equal when $j\ge1$ as $8\mid n-x$.
For $j=0$ the two contents $2b,n-4-2b$ are plainly different.
For a reversal at $k=1$ we would need $l=1$. Indeed if $l\ge2$ then
$x\le U/2$, and (1) with $T=2$ forces $m=0$ by positivity
(if $m=1$ then $y\le-0.7n+x+10.8$). Thus
$y\ge0.3n-2x>x$ and $z\ge0.7n-x-10.8>x$.
At $l=1$ we would have $8\mid v$ by the same row argument,
impossible.

At $k\ge2$ the necessary test (15) for a vessel at most $x$ becomes
$$
 \theta=c+D(\nu H/4-1/T)+\rho/T,\qquad
 D=Tc-m',\qquad |\rho|\le1.                                   \tag{18}
$$
As before $m'=m$ or $m+1$ for a possible reversal. Then $|D|\ge0.2$.
If $l\ge2$ and $j\ge1$, the right side is either greater than 1
or below $-0.675$. Indeed
$0.2(5-1/4)-1/4=0.7$, and for the positive sign the smallest
fraction $0.2$ requires $T\ge8$, giving a value strictly above
$0.15+0.2(5-1/8)-1/8=1$ since $\nu>5$. For the negative sign $D=-0.2$
requires $T\ge32$, giving $0.15-0.2(5-1/32)+1/32<-0.675$,
and $D\le-0.4$ is immediate. When $j=0$, the other two positive
contents are multiples of 4 and $x=4$, precluding a reversal.
At $l=1$ a reversal giving equality would require the doubling
vessel to be $x/3$ or $(n-x)/3$, or $2x=n$. The first is not
integral and $4x<n$ excludes the others.

Only direct equalities remain. Use
$$
 (\rho,m')=(-1,m),\ (0,m+1/2),\ (1,m+1)
$$
in (18) for $x=y,y=z,x=z$ respectively, and write $m_2=2m'$,
$J=2^j$. Substitution in (1) gives the exact identity
$$
 W=T\sum_{i<j}2^i d_i=
 T b/4-2m_2 q+(m_2+2\rho)J/2.                                 \tag{19}
$$
Here $|D|\ge0.1$ since $k\ge2$. We need only $|D|\le2$ and
$l\le3$. Otherwise $|D|(\nu H/4-1/T)-1/T>1.5$, but
$|\theta-c|\le1.5$. In enumerating $m$ the checker uses
$\lfloor Tc\rfloor-3$ through $\lfloor Tc\rfloor+2$ intersected
with $[0,T-1]$. This includes every allowed offset.

We detail the finite calculation [check_four.py](check_four.py).
It uses only integer and rational operations. For divisibility
tests $v_2(0)=+\infty$ is understood, implemented by a sentinel
larger than any cap in use.

### 9.2. Short and long phases

**Short phases $2\le k<12$.** Now $j\ge16$. Put
$P=\min(k,3+v_2(m_2))$. In (19) substitute $Q$ for $q$ and
$(12Q+h)/5$ for $b$ and drop the last term to get $W\bmod 2^P$.
Indeed $q-Q$ is divisible by 20 and the change in $b$ by 48.
If this residue is zero, set $t=0$. Otherwise put
$s=v_2(W)<P$, $t=s+1$. Then $r_s\ge k-s$ by the argument after
(14).

Enumerate the first $t$ ranks $r_i$ in nondecreasing order from
0 through $k$, with the last constraint when $t>0$. At each rank
allow either choice of $d_i$ in (13). Require
$S=\sum_{i<t}2^i T d_i\equiv W\pmod{2^t}$.
Let $z_0=D H/4$ and $F=c+5 z_0+(\rho-D)/T$.
The target for $\theta$ is $F+z_0\Delta/U$. The checker can first
discard this target if its range for $0\le\Delta/U\le3/5$
misses $[-0.001,1.001]$, by $j\ge16$.
Over all ranks at least the last enumerated rank (or 0 if $t=0$),
take $E$ to be the maximum possible $T d_i$ if $z_0>0$, the minimum
if $z_0<0$. Bounding all remaining terms of (13) by this extreme gives
$$
 \Delta\le \frac{E/T-F}{z_0}U
       + \frac{H(T\theta_0+S-2^t E)}{z_0}.                     \tag{20}
$$
The checker verifies that every surviving coefficient of $U$ here
is nonpositive, and substitutes $2^{30}$ on the right. It verifies
a bound less than 320. Thus $\Delta\equiv16Q\pmod{320}$ forces
$\Delta=16Q$ if there is a failure.

**Both $k,j\ge12$.** Since $10m_2=3T-20D$ with
$0<|20D|\le40$, we have $v_2(m_2)\le4$. Thus the middle term of
(19) has strictly lowest valuation $s=1+v_2(m_2)\le5$.
Starting at index $s$ all ranks are at least $k-s$. We have
$|d_i-c|\le 2^{-r_i}+3/T$ since $|m-Tc|\le3$.
Equation (13) yields
$$
 |\theta-c|\le1.5\cdot2^{s-j}+2^{s-k}+3/T<0.03,
$$
contradicting (18) since $|D|\ge0.1$.

**Short doubling prefixes $j<12$.** Here $k\ge16$. Take as
representative the unique $k_0\in[16,19]$ congruent to
$\mu-j-l\pmod4$. For the same offset $m-\lfloor Tc\rfloor$,
$D$ and $m-Tc$ are constant throughout this class.
The change in $Tc$ is divisible by $2^{14}$ because $c=3/20$
and $2^4\equiv1\pmod5$. Thus $P=3+v_2(m_2)\le7$ and
$W\bmod2^P$ are fixed. Use (19) with $Q$ in place of $q$,
dropping the $Tb/4$ term. Discard nonintegral $W$.

Enumerate the $j$ ranks in nondecreasing order, grouped as follows.

* For $r_i<8$, both $d_i$ values are exact and independent of $k$.
  Indeed $\lfloor m/2^{k-r_i}\rfloor=\lfloor2^{r_i}c\rfloor$
  since $|m-Tc|\le3$ and $2^{r_i}c$ is at least $0.15$ from any
  integer. The contribution to $W$ vanishes modulo $2^P$.
* For $8\le r_i\le k-P$, use $d_i=c$ with an error of at most
  $1/128$, since $2^{-8}+3/2^{16}<1/128$. This is a single rank
  group and its contribution to $W$ again vanishes modulo $2^P$.
* For $r_i=k-f$ with $0\le f<P$, keep both choices exactly.
  Then $T d_i=2^f(\lfloor m/2^f\rfloor+\epsilon_i)$.
  Its residue modulo $2^P$ and the offset $T d_i-Tc$ are fixed
  by the representative. Keep the term $c$ and this offset divided
  by $T$ separately.

Require the residue in (19), checking after $i$ summands that the
difference is divisible by $2^{\min(i,P)}$ since the later summands
are. At completion (13) gives $J\theta=V+E/T$ up to error $R$,
where $V$ contains $\theta_0$ and the terms independent of $T$,
$E$ is the weighted sum of late offsets and $R$ is the weighted sum
of error bounds. Equation (18) now implies
$$
 |n-\lambda U-B|\le\eta U,\qquad
 \lambda=(V/J-c)/z_0,\quad
 B=4J(E/J-\rho+D)/D,\quad \eta=R/(J|z_0|).                    \tag{21}
$$

The checker uses the following further necessary conditions.

* Enclose the target by $c+z_0[5,28/5]$ expanded on both sides by
  $1/16384$, since $|\rho-D|/T\le3/2^{16}$. Intersect with
  $[\theta_0/J,(\theta_0+J-1)/J]$. During enumeration, ignoring
  the $E/T$ terms so far costs at most $1/64$ in $\theta$,
  by $|d_i-c|\le2^{P-1-k}+3/T$ at late ranks. The remaining
  unweighted $d_i$ lie in $[0,1]$.
* If $W$ has a known valuation $s<P$, then
  $5|z_0|\le(2^s+1)/J+1/128$ is necessary.
  Indeed in $J(\theta-c)$ the initial offset and the first at most
  $s$ terms cost at most $1.5+(2^s-1)$. Any later terms contribute
  at most $2^{s-k}+3/T$ to $|\theta-c|$, and the target offset
  in (18) costs at most $3/T$ more.
* Intersect (21) with $5U+16\le n<(28/5)U$, testing at $U=2^{30}$
  whenever the two bounds only move farther apart with increasing $U$.
  If $\eta=0$ and $2^{30}\lambda$ is an integer multiple of 64,
  require $B\equiv16Q\pmod{64}$ and
  $\lambda U+B\equiv16Q\pmod5$, testing the latter at the least
  $M\ge30$ in phase $\mu$. These follow from $n=16q$,
  $q\equiv Q\pmod{20}$ and periodicity modulo 5.

### 9.3. Exceptional formulas

For every $Q,\mu$ the checker verifies that the possible values
from (20) and (21) are contained in the following list, with
$\eta=0$ in every surviving (21). Write $n=(A/16)U+B$.

| $A$ | $B$ | $\mu$ | Treatment |
|---:|---:|:---:|:---|
| 80 | 16 | 0,2 | $q=5\cdot2^{M-4}+1$ divisible by 3 |
| 88 | 16 | 0,2 | Proposition 3 |
| 84 | 16 | 1 | Proposition 3 |
| 80 | 16 | 3 | affine case 0 |
| 80 | 48 | 2 | affine case 1 |
| 89 | $-48$ | 3 | affine case 2 |
| 87 | 112 | 3 | affine case 3 |
| 85 | $-48$ | 3 | affine case 4 |
| 83 | 112 | 3 | affine case 5 |
| 80 | 16 | 1 | affine case 6 |

For the two rows using Proposition 3, $n/U$ is 2 modulo 3 and
either 2 or 4 modulo 5, by $U=2^M$ in the indicated phases.
Both are strictly above $21U/4$.

The seven affine cases use [affine.txt](affine.txt), with each
row of the form (case number, $a,p,d$). When $p=d=0$ the row
tests a possible factor $a$ of $q$. Otherwise use the family of
Section 6, taking the two consecutive endpoints in units of $1/10000$
that bracket $n/U$, with one endpoint $A/16$. This is valid since
$|B|/2^{30}<1/10000$. The C++ verifier in `--affine` mode uses
$K=\max(12,v_2(d))$ in Section 6.3 and allows $v_2(d)\le18$.
Thus $T\le2^{27}$ at the representatives. The same arithmetic
bounds as in Section 6, enlarged by a factor of 16, suffice.

We use one refinement in that mode. For $k\le11$ and a candidate
line $ux+vy=wn$ in Section 6.2, with the appropriate choice of
tracked label and initial content $b_0$, equation (1) gives
$$
  av W=vTb_0-(vm+w)n+(vm+u)x,
  \qquad W=T\sum_{i<j}2^i d_i.
$$
Here $a$ is odd. If $vm+w\ne0$, put $t=4+v_2(vm+w)$,
$s=t-v_2(v)$ and $j_*=30-k-l$. When $t<j_*$ and $s<k$,
the middle term has strictly lowest valuation $t$, so $W$ must
have valuation $s$. A negative $s$ is impossible. Otherwise
$r_s\ge k-s$ since $s<j_*$ and $j\ge j_*$. Consequently after the
first $s$ doublings every value averaged into $\theta$ belongs to
$$
 \left[\frac{2^s\lfloor m/2^s\rfloor}{T},
       \frac{2^s(\lfloor m/2^s\rfloor+1)}{T}\right].
$$
The earlier $\theta$ value lies in $[0,1]$ by Section 1.
Expand this interval at both ends by $2^{s-j_*}$ and discard
the line if (3) misses the result. The additional products in
`tooLate` are safe in signed 128 bits. Here $T\le2^{11}$,
$H\le2^{10}$, $2^{j_*}\le2^{30}$, and using the bounds of Section 6
the numerators have magnitude below $2^{120}$.

For completeness, the remaining finite covering test works directly
on congruences of the **exponent**. Write $M=\mu+4t$. A family
can fail only if one of its excluded residues $b$ modulo $h$ has
$$
       2^\mu(A-16b)16^t+16B\equiv0\pmod h.
$$
Nonunit residues can be ignored, as $q$ is prime and larger than
every modulus used. For a factor row, use the complementary test
with $(h,b)=(a,0)$, since $a\mid q$ would contradict primality.
For each test iterate multiplication by 16 starting at
$2^\mu(A-16b)$ modulo $h$ until return, guaranteed by odd $h$.
Record the successful indices modulo the length of the orbit.
This gives a disjunction of necessary congruences on $t$ for each
row to fail.

Starting at $t\equiv0\pmod1$, the Python checker verifies that
the disjunctions cannot all hold together. At $t\equiv x\pmod m$
remove incompatible alternatives $t\equiv r\pmod p$ by
$\gcd(m,p)\nmid x-r$ and drop a whole disjunction if an alternative
is forced. An empty disjunction proves impossibility. Otherwise
branch on every remaining alternative of one disjunction, merging
by the Chinese remainder theorem, and require impossibility on
every branch. Running out of disjunctions would reject the proof.
Each branch removes at least one disjunction. This proves the stated
coverage and completes Theorem 9.

**Corollary 10.** The conjectured value holds for $1\le N\le35$.
Indeed for $M\le34$ the remaining possibility $32\mid n$ gives
$q<(28/5)2^{29}<2^{32}$. Apply Theorem 2, Corollary 4 and
Theorems 7 and 9 together with [P] and [A].

## 10. A uniform additive improvement

**Theorem 11.** Let $M\ge35$. Then
$$
       h(M+1,3)<\frac{28}{5}2^M-2^{21}.
$$
More precisely every residual sum with $55999/10000\le\nu<28/5$
and $0<28\cdot2^{M-e}-5q<327680$ admits a witness. The proof
also works for this latter statement at smaller $M$ by Corollary 10
and the definition of $h$.

By [P], [A], and the preceding results, for the bound on $h$ we
need only consider $e\ge5$ and $q$ prime with $q>2^{32}$.
Suppose $n\ge(28/5)U-2^{21}$ in the open band. Then
$\nu\ge28/5-2^{-14}>55999/10000$ and
$$
    D=28B-5q=2^{-e}(28U-5n)\le5\cdot2^{21-5}=327680,
    \qquad B=2^{M-e}.
$$
Here $D$ is positive, odd, and prime to 5. In particular it is
strictly less than 327680. We prove the more precise statement for
these $D$ in the indicated band.

Use [edge.txt](edge.txt), with rows $(a,p,d)$. As in Section 9.3
$p=d=0$ denotes a factor test. Otherwise use the ordinary Section 6
family with $L=55999$ and $J=56000$. The `--band` option of
[check_chains.cpp](check_chains.cpp) returns these exclusions with
no assumption on the valuation of $n$. As $q$ is prime and larger
than every modulus used, we ignore excluded classes that are not
units. For a given $D$, there is a unique $\mu\in\{0,1,2,3\}$
such that $28\cdot 2^\mu\equiv D\pmod 5$. Thus $M-e=\mu+4t$
for some nonnegative integer $t$. A residue $q/B\equiv b\pmod h$
is equivalent to
$$
             (28-5b)2^\mu 16^t\equiv D\pmod{5h}.
$$
Indeed after substituting $D=28B-5q$ the difference is exactly
$5(q-bB)$. Keeping the factor 5 in the modulus also handles $5\mid h$.

The verifier [check_edge.py](check_edge.py) computes the orbit of
$(28-5b)2^\mu$ under multiplication by 16 modulo $5h$, which is
periodic from the start. For each family, it takes the disjunction
of the exponent residues giving $D$ on these orbits. For factor rows
it takes the complement of the condition for $(h,b)=(a,0)$, since
$a\mid q$ is impossible. This gives necessary conditions for all rows
to fail. For each of the 131072 admissible values of $D$, the same
recursive congruence check as in Section 9.3 verifies incompatibility.
This proves the claim. The estimate decreases the upper bound by a
constant independent of $M$. It does not improve the asymptotic
coefficient $28/5$.

## 11. Exactly five factors of two

**Theorem 12.** Every $n\equiv32\pmod{64}$ in the open band
has an $M$-safe state.

We may assume $M\ge35$ by Corollary 10, and $q=n/32$ prime by
Theorem 1. Here $q>2^{32}$. We give the changes to the proof of
Theorem 9 in detail. This time the checker sometimes tries two
choices of the second vessel, intersecting the sets of sums that
could cause a failure.

Write $Q=q\bmod40$, $\mu=M\bmod4$ with least nonnegative residues.
The table `CHOICES` in [check_five.py](check_five.py) gives for
each $Q$ prime to 40 four nonempty lists, in order of $\mu$.
For each listed $h$ take
$$
     a=8,\quad c=3/40,\quad 5b=12q+h,\quad \theta_0=-h/40 .
$$
The checker verifies for each choice that $-21\le h\le63$ and
$b$ is an odd integer with $b\not\equiv q\pmod8$. It suffices to
test $Q$ in place of $q$ since changing $q$ by 40 changes $b$ by 96.
All entries are positive by size. Use (1) and (13), tracking $y$
initially equal to $b$. We have $-1.575/2^j\le\theta\le1$.

### 11.1. Reversals and direct equalities

At $k=0,1,2$ the other two vessels have valuation exactly $k$.
Indeed $8\mid x$ and at each pair step one doubles and the two
still sum to a multiple of 8. Neither can equal $x$. Equality
between them requires $v_2(n-x)=k+1$, possible here only for
$k=2,j=0$, where the entries $4b,n-8-4b$ are different by size.

At these same $k$, if $l\ge5-k$, then $x\le U/4$. We must have
$m=0$ as $m\ge1$ would give
$y\le0.3n-(n-x)+4\cdot 8\cdot1.575<0$.
Thus $z\ge0.7n-x-4\cdot 8\cdot1.575>x$ and
$y\ge Tc n-Tx$. The latter exceeds $x$ for $k=1,2$.
For $k=0$ it exceeds $x$ when $l\ge6$.
For $l\le5-k$, $32\mid x$ since $j=M-k-l\ge30$.
The reversal row equation from Section 2, now using the label of
the doubling vessel, gives $2^{5-k}\mid v$.
By the strict width bound from Section 9.1 and $v\ne0$, only
$l=5-k$ can work. Thus we have only $k=0,l=5$ and a reversal
doubling $y$ left.

Here $x=U/4$ and $x/2<y<x$. Take the raw signed row with $v>0$.
We need $v=32$. Just before the last pullback, write the row as
$(C_x,C_y,C_z)$. Then
$$
 u=C_x-C_z,\qquad 32=2C_y-C_x-C_z,\qquad w=-C_z .
$$
Its width is at most 32, so $|u|\le32$. Since $ux+32y=wn$,
$$
            -16<w n/x<64,\qquad n/x>20,\qquad b\equiv wq\pmod8.
$$
For the congruence divide by 32, using $256\mid x$ and $y\equiv b$
modulo 8. Thus $w$ is odd, hence 1 or 3. The first is excluded by
the choice of $b$. For $w=3$ one needs $u>28$, hence
$C_x=u-3>25$ and $C_y=(32+u)/2-3>27$. This is impossible.
After three pullbacks every entry has absolute value at most
$1+2+4+8=15$ since each change is bounded by the previous width.
At most one entry can change in the fourth pullback.

For $k\ge3$ use
$$
 \theta=c+D(\nu H/8-1/T)+\rho/T,\qquad D=Tc-m'.               \tag{22}
$$
As in (15), for a reversal, $m'=m$ or $m+1$ and $|\rho|\le1$.
The fractional parts of $Tc$ cycle through $0.6,0.2,0.4,0.8$
starting at $k=3$. A reversal is impossible when $j=0$ as then
$x=8$ and the other entries are positive multiples of 8.
For $l\ge3$ and $j\ge1$, (22) lies outside $[-1.575/2,1]$.
Indeed $|D|\ge0.4$ suffices by $T\ge8$, while $D=0.2$ requires
$T\ge16$ and gives $\theta>0.075+1-1.2/16=1$.
For $D=-0.2$ we have $T\ge64$ and
$\theta<0.075-1+1.2/64$.

At $l=1,2$ we have $n>10x$ (since $TH\ge16$).
If the doubling vessel has content $Y<x$, the state after
reversal is $(x-Y,2Y,n-x-Y)$ up to labels.
The last entry exceeds $8x$, and even after one further step
cannot equal either of the other two. Equality of the two smaller
ones immediately or in one step would require
$$
    Y=x/3,\quad x/7,\quad 3x/5,\quad x/5,\quad x/2 .
$$
These come from equality, ratios 3 in either order for the pair,
or ratios 2 in either order when doubling one against the third
vessel. Since $x$ is a power of two only $x/2$ remains and requires
$l=2$.

Consequently the only candidates are (22) with
$$
 (m',\rho)=(m,-1),(m+1/2,0),(m+1,1)
$$
for direct equalities, or $(m,-1/2),(m+1,1/2)$ at $l=2$.
Write $m_2=2m'$, $J=2^j$. The counterpart of (19) is
$$
 W=T\sum_{i<j}2^i d_i
     =Tb/8-2m_2q+(m_2+2\rho)J/2.                              \tag{23}
$$
Here $0.1\le|D|\le4$ and $l\le4$. In fact $|\theta-c|\le1.65$,
whereas $|D|>4$ or $H\ge32$ would give
$|D|(\nu H/8-1/T)-1/T>1.65$. Thus
$\lfloor Tc\rfloor-5\le m\le\lfloor Tc\rfloor+4$ suffices.

### 11.2. The finite phase calculation

Here are the precise changes to Section 9.2. Put
$z_0=DH/8$, $F=c+5z_0+(\rho-D)/T$ and $\Delta=n-5U$.

**Short phases $3\le k<15$.** Then $j\ge17$. Compute (23)
modulo $2^P$, $P=\min(k,4+v_2(m_2))$, substituting $Q$ for $q$
and dropping the last term. This works since $8\mid q-Q$, the change
in $b$ is divisible by 96, and $j-1\ge P$. The initial test of
$F+z_0[0,3/5]$ against $[-0.001,1.001]$ is again valid.

Use all $P$ bits of the residue to bound the first $P$ terms of (23).
After $i$ terms, let $S$ be their sum and record the last rank
(or 0 initially) and
$$
        (W-S)/2^i\pmod{2^{P-i}} .
$$
Start with $S=0$. At each step allow every next rank at least the
previous one and at most $k$, and either choice of $X=T d_i$ from
(13). Subtract $X$ from the recorded residue and require an even
result, then divide it by 2 and reduce the modulus by half.
Replace $S$ by $S+2^i X$. For each new rank and residue keep the
largest $S$ if $D>0$ and the smallest if $D<0$. This retains the
extreme needed in (20), since the possible continuations of this
relaxed test depend only on the recorded rank and residue.

At $i=P$ use (20) with $t=P$, the new $z_0,F,\theta_0$ and the same
extreme $E$ over ranks at least the last rank. Equation (20) follows
as before from $JT H=U$. The checker verifies the slope is
nonpositive and evaluates the bound at $U=2^{35}$. Include as
possible exceptions all positive $\Delta$ up to the resulting
maximum that are $32Q$ modulo 1280, since $1280\mid5U$.

**Both $k,j\ge15$.** Now $20m_2=3T-40D$ with
$0<|40D|\le160$, so $v_2(m_2)\le5$. The middle term of (23)
has strictly lowest valuation $s=1+v_2(m_2)\le6$.
The same argument as in Section 9.2 gives
$$
        |\theta-c|\le1.65\cdot2^{s-j}+2^{s-k}+5/T<0.006,
$$
since $|m-Tc|\le5$. This contradicts (22).

**Short doubling prefixes $j<15$.** We have $k\ge17$. The
representative $k_0\in[20,23]$ is congruent to $\mu-j-l$ modulo 4.
The change in $Tc$ is divisible by $2^{14}$, since the smaller
exponent is at least 17. Consequently $D$, $m-Tc$, $P=4+v_2(m_2)\le9$
and the residue of (23) modulo $2^P$ are fixed at each offset.
Drop $Tb/8$, use $Q$ for $q$, and discard nonintegral $W$.

Use the three rank groups and the recursive test of Section 9.2,
with the following bounds. The ranks below 8 have unchanged
prefixes since $2^r c$ is at least $0.075$ from any integer there
and $5\cdot2^{7-17}<0.075$. The middle group from 8 through $k-P$
has error at most $2^{-8}+5/2^{17}<1/128$ per $d_i$.
For the late ranks use the exact offsets, whose contribution to
$\theta$ is at most $2^{P-1-k}+5/T<1/64$ in absolute value.
The initial expansion of the target by $1/16384$ suffices since
$|\rho-D|/T\le5/2^{17}$. The valuation test
$5|z_0|\le(2^s+1)/J+1/128$ for known $s<P$ still holds.
The initial and first $s$ terms cost at most $1.65+2^s-1$
in $J(\theta-c)$ and the other errors in $\theta$ cost at most
$(2^s+10)/T<1/128$.

Use (21) with the new $z_0,c$ and $B=8J(E/J-\rho+D)/D$.
Intersect with $5U+32\le n<(28/5)U$ using $U\ge2^{35}$.
For exact formulas with $2^{35}\lambda$ a multiple of 256,
check $B\equiv32Q\pmod{256}$ and
$\lambda U+B\equiv32Q\pmod5$ at the least $M\ge35$ in phase
$\mu$ as in Section 9.2. All surviving radii $\eta$ are verified
to vanish.

### 11.3. The last formulas and the bound

Fix $Q,\mu$. For each listed $h$, let $F_h$ be the set of pairs
$(A,B)$ from both phase tests, writing $n=(A/64)U+B$ and taking
$A=320$ for the small-$k$ displacements. These coefficients can be
rational. If every choice fails for the same $n,U$, each $F_h$
contains some pair evaluating to $n$ at that $U$.

Before intersecting, `common_formulas` in [check_five.py](check_five.py)
compares every pair from one list with every pair from each other list.
For unequal slopes it verifies by exact arithmetic that
$$
             |A-A'|\,2^{35}>64|B-B'|.
$$
Thus $|(A-A')U/64|>|B-B'|$ throughout $U\ge2^{35}$, precluding
equal values. Equal slopes give equal values only at equal offsets.
Consequently simultaneous failure requires a **single pair** belonging
to every $F_h$. This also holds for a single list, and an empty list
excludes simultaneous failure. The checker now intersects the tuples
(with the fixed $\mu$ attached) and verifies containment in the table.

| Case numbers | $A$ | $B$ | $\mu$ in order |
|---:|---:|---:|:---|
| 0–3 | 320 | 32 | 0,1,2,3 |
| 4–7 | 320 | 96 | 0,1,2,3 |
| 8 | 320 | 288 | 2 |
| 9 | 332 | 224 | 0 |
| 10 | 336 | 32 | 2 |
| 11 | 340 | $-96$ | 0 |
| 12 | 341 | 288 | 2 |
| 13 | 348 | 224 | 0 |
| 14,15 | 352 | 32 | 1,2 |
| 16 | 352 | 416 | 1 |
| 17 | 356 | $-96$ | 0 |

Use [five.txt](five.txt) in the format of Section 9.3 with these
case numbers. For the band endpoints take
$L=\lfloor(10000A-\mathbf 1_{B<0})/64\rfloor$ and $J=L+1$.
This brackets $n/U$ since $64\cdot10000|B|<2^{35}$.
The congruences on $t$ now test
$$
         2^\mu(A-64b)16^t+64B\equiv0\pmod h.
$$

The `--five` mode of [check_chains.cpp](check_chains.cpp) uses
Section 9.3 with $t$ in the valuation test replaced by
$5+v_2(vm+w)$ and $j_*=35-k-l$. It also applies that test to
$y=z$ when $k\le11$. In this case use (3) individually at
$0\le l\le10$, with $(u,v,w)=(1,2,1)$, discarding $x\ge n$.
At $l=11$ require the unrefined test to exclude this equality.
This suffices for all larger $l$ by the convex combination in
Section 6.1, now with weight $2^{11-l}$. The offset radius
in Section 6.3 still suffices by $|Tc-m-1/2|\le aS/(LH)$.
For $k>11$ the original $l=0$ relaxation is used. All arithmetic
bounds in Section 9.3 still fit in signed 128 bits, since the
additional factor in the bound for $2^{j_*}$ is only 32.

The verifier obtains incompatible disjunctions for all 18 cases
by the recursive test in Section 9.3. Thus even if all listed
size-8 witnesses fail, another witness works. This proves Theorem 12.

**Corollary 13.** The conjectured value holds through $N=36$.
For $N\ge37$ we have
$$
         h(N,3)<\frac{28}{5}2^{N-1}-2^{22}.
$$
Indeed any remaining exception has $64\mid n$, hence $M\ge36$
by Theorem 2 and $q<(28/5)2^{M-6}$. Repeat Section 10 with
$e\ge6$, $M\ge36$ and $2^{22}$ in place of $2^{21}$.
Both the lower bound on $\nu$ and the upper bound on $D$ are
unchanged.

## 12. Exactly six factors of two

**Theorem 14.** Every sum $n\equiv64\pmod{128}$ with $5U<n<28U/5$
has an $M$-safe state.

By Theorems 1 and 2 and [P] it suffices to treat $n=64q$ with
$q>2^{32}$ prime. Then $M\ge36$. Put $Q=q\bmod80$ and
$\mu=M\bmod4$. For each of the 32 unit classes $Q$ and four phases
$\mu$, [check_six.py](check_six.py) gives one or two choices of $h$
in the table `CHOICES`. Take
$$
    a=16,\qquad c=3/80,\qquad 5b=12q+h,\qquad \theta_0=-h/80.
$$
For every choice the checker requires $-79\le h\le159$ and $b$ an
odd integer. We can substitute $Q$ for $q$ in these tests and in
$b\bmod16$, since increasing $q$ by 80 increases $b$ by 192.
The starting triple $(16,b,n-16-b)$ is positive by size. Track $y$
initially equal to $b$. With $J=2^j$, the identities (1) and (13) hold
with $-2/J<\theta\le1$ by averaging. As before $T=2^k$, $H=2^l$,
$U=JTH$, $x=16J$. Here $l$ is the remaining budget at a direct
equality or just before a first reversal.

### 12.1. Which reversals can matter?

If $k<4$, both other entries have valuation $k$, by the same induction
as in Section 11.1. They cannot equal $x$. Equality with each other
requires $v_2(n-x)=k+1$, possible only at $k=3,j=0$, when $8b$
and $n-16-8b$ are distinct by size.

For a reversal giving equality, let $s$ be the actual suffix length,
$1\le s\le l$. If $l<6-k$, then $64\mid x$ and the equality row
of Section 2 gives $2^{6-k}\mid v$ for the coefficient difference
of the vessel about to double and the third vessel. This contradicts
$0<|v|<2^{s+1}$ by Sections 2 and 9.1. Thus $l\ge6-k$ and
$x\le U/4$. Now $m=0$, since $Tc\le0.3$ and
$0<y\le0.3n-m(n-x)+32T$. Also $z>x$ by this bound. For $l\ge8$
we have $Tx\le U/16$, so $y\ge Tc n-Tx>x$. Hence the reversal doubles
$y$ against $x$ and $6-k\le l\le7$. In particular $j\ge26$.

Pull back the equality segments as in Section 6.2, separately for
each exact $s\le7$, ending with the forced reversal. Write $i,I$
for the ordered endpoint numerators of the first coordinate at
denominator $2^{s+1}$ and $ux+vy=wn$ for the primitive equation,
$v>0$. Vertical segments are impossible as in Section 2.
The row reduction still gives $2^{6-k}\mid v$, so $s\ge6-k$.
The checker tests
$$
 i\,5R\le 2^{s+1}\le I(28/5)R,\qquad R=TH/16
$$
since $n/x=R\nu$. By (1), $y\equiv Tb\pmod{16}$.
As $16\cdot 2^{v_2(v)}\mid x$, we need
$$
   64w\equiv vT r\pmod{16\cdot 2^{v_2(v)}},\qquad
   r=bq^{-1}\pmod {16}.
$$
Indeed $q$ is odd and $r$ need only be known modulo 16 since
$2^{v_2(v)}\mid vT$. The union over the segments of these possible
odd residues is computed directly (it is $\{1,9,15\}$). The checker
excludes the whole union for every choice of $h$.

Suppose now $k\ge4$. Then $n>5Hx$. At a reversal let $Y<x$ be
the vessel about to double. The third vessel can never participate
in an equality during the suffix. After $t\le l$ moves the sum of
the first two is at most $2^t(x+Y)<2Hx$, by induction since the
third vessel stays larger than that sum. Thus a final tie is between
the two smaller vessels, whose updates involve only their contents.
In the pulled-back line this gives $w=0$, using $Y$ as second label.
In particular $Y/x=-u/v$ is dyadic since $x$ is a power of two.

For a direct equality $x=y,y=z,x=z$ put respectively
$(m',\rho)=(m,-1),(m+1/2,0),(m+1,1)$. For a reversal use
$(m,-Y/x)$ if $Y=y$ and $(m+1,Y/x)$ if $Y=z$. As in Section 11,
$$
 \theta=c+D(\nu H/16-1/T)+\rho/T,\qquad
 m_2=2m',\quad d=10D=6(T/16)-5m_2.                           \tag{24}
$$
Here $d\ne0$ and at a reversal $|d|\ge2$. At $j=0$ a reversal is
impossible since both other entries are positive multiples of 16.
At $j\ge1$, $l\ge5$ and $|D|\ge1/5$ would give
$|\theta-c|>(10-1/16)/5-1/16>1+c$, impossible. For $1\le l\le4$
the checker uses all the dyadic ratios from the same exact segment
enumeration with $w=0$, $0<-u/v<1$ and $1\le s\le l$, including
shorter suffixes. It verifies that all their denominators divide 8.

For any candidate, $|D|>9$ or $l\ge7$ would give
$|\theta-c|>2+c$ by (24), using $T\ge16$ and $|D|\ge1/10$.
Hence $|d|\le90$ and $0\le l\le6$. The checker generates $m_2$
from $d$, using $\rho=0$ for odd $m_2$ and both signs of each
allowed magnitude for even $m_2$, requiring $0\le m<T$.

### 12.2. Reducing the prefixes to affine formulas

In (13) put $X_i=T d_i$, $f_i=k-r_i$. Then $k\ge f_0\ge\cdots\ge0$,
and $X_i$ is either endpoint of the closed interval of width $2^{f_i}$
beginning at $2^{f_i}\lfloor m/2^{f_i}\rfloor$. It contains
$[m,m+1]$, and subsequent intervals are nested. We have
$$
 W=\sum_{i<j}2^iX_i=Tb/16-2m_2q+(m_2/2+\rho)J,\qquad
 J\theta=-h/80+W/T .                                        \tag{25}
$$
The integer scaling and separate extrema below adapt the referee's
[phase calculation](audit-astra/phases.py).

**Short phases, $4\le k<16$.** Here $j\ge j_0=36-k-l\ge15$.
Write $Z=dTH$, $F=6T+5Z+160\rho-16d$ and $\Delta=n-5U$. Then
$$
  160T\theta=F+Z(\nu-5),\qquad
  \Delta=\frac{TH}{Z}(160W-2Th-JF).
$$
Discard the case if the first identity cannot meet
$[-0.001,1.001]$ for $\theta$ on the closed band. In (25) take
$P=\min(k,5+v_2(m_2))$ and determine $W\bmod 2^P$ by substituting
$Q$ and dropping the last term. Indeed the changes in the first two
terms are multiples of $2^k$ and $2^{5+v_2(m_2)}$ respectively
(the second change is zero at $m_2=0$). The checker requires
$j_0\ge P$ and divisibility of the last term at $j_0$.

For $d>0$ maximize, and for $d<0$ minimize. Enumerate the first $P$
digits by choosing $f$ at most the current limit, initially $k$,
and either endpoint $X$. Subtract $X$ from the required residue,
require evenness and halve both difference and modulus. Recurse
with limit $f$. At zero bits the extreme endpoint $E$ at the current
limit bounds every later digit, and using it throughout attains the
relaxed bound. For a fixed prefix with sum $S$, substitute
$W=S+(J-2^P)E$ in the bound on $\Delta$. It suffices to check
$(160E-F)Z\le0$ and then bound the expression at $J=2^{j_0}$.
The recurrence computes the extreme $E$ and extreme sum at $j_0$
independently. With $r$ digits remaining after all forced bits, the
latter is $(2^r-1)E$. On returning through a digit it becomes $X$
plus twice the returned sum. Thus both bounds apply to every prefix.
Take the maximum displacement over the surviving tests and include
all positive $\Delta$ up to it congruent to $64Q$ modulo $5120$,
since $5U$ is divisible by $5120$.

**Both indices large.** If $k\ge16$ and $j\ge15$, then
$v_2(m_2)=v_2(d)\le6$ by (24). The middle term on the right of (25)
has strictly lowest valuation $s=1+v_2(m_2)\le7$, since $T/16$
and $J/8$ are multiples of $2^{12}$. Some $i\le s$ must have
$f_i+i\le s$. Therefore for every $i\ge s$ the digit $X_i/T$ is
within $(2^s+9)/T$ of $c$, since the digit interval contains $m'$.
This gives
$$
 |\theta-c|\le (2^s+2)/J+(2^s+9)/T
 < (5/16-1/T)/10-1/T,
$$
contradicting (24).

**Long phases, $k\ge16$, $j<15$.** Fix $j,l,\mu$ and take the least
$k\ge16$ with $k+j+l\ge36$ and $k+j+l\equiv\mu\bmod4$.
Use $T_0=2^k$ for this representative and $T=T_0\,16^t$, $t\ge0$,
for the whole group. For fixed $d$ the integrality and parity of
$m_2$ are unchanged. The change in $Tc$ is an integer multiple of
$2^{12}$, so $m,m'$ shift by this same amount. All offsets are
interior by $T\ge2^{16}$ and $|D|\le9$. Put $P=\min(8,5+v_2(m_2))$.
Require the last term in (25) integral and reduce (25) modulo $2^P$
using $T_0,Q$ and omitting $Tb/16$. These substitutions preserve
the residue and $P$ throughout the group.

The scaled equality is
$$
   20480 J(\theta-c)=z\nu+B_0/T,\qquad
   z=128dJH,\quad B_0=256(80\rho-8d)J.                        \tag{26}
$$
For the initial range test use $-159\le-h\le79$ and the digit
bounds $[0,1]$. The right side is affine in $1/T$. For this test
and all later range tests use both $1/T=1/T_0$ and $1/T=0$.

Accumulate the left side as $y+o/T$ with error at most $E$, starting
from $y=256(-h-3)$ and $o=E=0$ (here $y$ denotes the accumulator).
Concurrently subtract the chosen contributions from the required
residue of $W$. The digit at index $i$ has weight $2^i$ in each
accumulator. In order of increasing rank $r_i$ use these possibilities.

* For $0\le r_i<8$ take both exact endpoints. The integer
  $\lfloor m/2^{k-r_i}\rfloor$ equals $\lfloor 2^{r_i}c\rfloor$,
  checked at the representative. This persists at every later $T$
  since $m/T$ moves towards $c$. The contribution to $W$ vanishes
  modulo $2^P$.
* For $r_i\ge8$ and $f_i\ge P$, again the residue contribution
  vanishes. Represent this entire group by a single rank. Add zero
  to the center and 83 to the error before weighting, since
  $20480(1/256+9/2^{16})<83$.
* For $0\le f_i<P$, take both endpoints $X_i$ exactly. Add
  $256(80X_i-3T)$ to $o$ and subtract $X_i$ from the residue,
  again before weighting. The shift in $Tc$ is divisible by
  $2^P$, so these offsets and residues are invariant.

Recurse on nondecreasing ranks, retaining just the least rank giving
each identical transition at a node. This only enlarges the permitted
continuations. After $i$ digits require the remaining residue to
vanish modulo $2^{\min(i,P)}$. The total remaining weight is $J-2^i$,
each unit adding between $-768$ and $19712$ in (26). If the remaining
residue is nonzero with valuation $s<j$, at least one index
$i'\in[i,s]$ has $f_{i'}+i'\le s$. For the weight $J-2^s$ at
indices from $s$ on, the absolute contribution per unit is then at
most $20480(2^{s-i}+9)/T$. Use this narrower interval for that
weight. Discard the node only if the resulting enclosure of the
left side minus $B_0/T$ misses $z[5,28/5]$.

At a leaf require zero remaining residue. The checker finds $E=0$
at every surviving leaf. Consequently
$$
  n=\lambda U+B,\qquad \lambda=y/z,\qquad B=(o-B_0)JH/z .
$$
Use the band cuts from Section 11.2 with $5U+64\le n<28U/5$
and $U\ge2^{36}$. If $B$ is integral, the reduced denominator
of $\lambda$ must be a power of two. If $2^{36}\lambda$ is a multiple
of 1024, require $B\equiv64Q\pmod{1024}$ and
$\lambda T_0JH+B\equiv64Q\pmod5$. The latter holds because $T/T_0$
is a power of 16.

### 12.3. Simultaneous failures

For each $Q,\mu$, apply the separation check of Section 11.3 before
intersecting, now storing $A=256\lambda$ and checking
$|A-A'|2^{36}>256|B-B'|$ across choices whenever $A\ne A'$.
The union of the intersections is exactly the following list of
**possible** exceptions, in the order used by [six.txt](six.txt).
Membership need not mean that the corresponding witness fails.

| Case numbers | $A$ | $B$ | $\mu$ in order |
|---:|---:|---:|:---|
| 0–3 | 1280 | 64 | 0,1,2,3 |
| 4–7 | 1280 | 192 | 0,1,2,3 |
| 8–11 | 1280 | 448 | 0,1,2,3 |
| 12 | 1280 | 576 | 1 |
| 13,14 | 1280 | 704 | 2,3 |
| 15 | 1280 | 1088 | 2 |
| 16 | 1284 | $-64$ | 3 |
| 17 | 1296 | 64 | 1 |
| 18 | 1300 | 576 | 3 |
| 19 | 1312 | $-576$ | 2 |
| 20 | 1320 | 1088 | 2 |
| 21 | 1324 | $-64$ | 3 |
| 22 | 1328 | 64 | 3 |
| 23,24 | 1344 | 64 | 0,3 |
| 25 | 1364 | 576 | 3 |
| 26 | 1384 | 1088 | 2 |
| 27–29 | 1408 | 64 | 0,2,3 |
| 30 | 1420 | $-64$ | 3 |

Use the same file format and exponent test as in Sections 9.3 and
11.3. Take $L=\lfloor(10000A-\mathbf 1_{B<0})/256\rfloor$ and
the next integer as band endpoints in units of $1/10000$.
The bracketing follows from $256\cdot10000|B|<2^{36}$.
For $M=\mu+4t$ test
$$
          2^\mu(A-256b)16^t+256B\equiv0\pmod h .
$$
In the `--six` mode of [check_chains.cpp](check_chains.cpp), start
the periodic tail at $K=\max(16,v_2(d))$ for the family denominator
$d$. Use the refinement of Section 11.3 through $k=15$ for all
equality types, with $6+v_2(vm+w)$ and $j_*=36-k-l$ replacing the
valuation and minimum exponent there. As before $l=11$ is the
unrefined cutoff. The proof of those tests is unchanged. At the
individual refined phases $T\le2^{15}$, $|m|<2^{15}$, $v\le2^{11}$,
$|w|\le2^{22}$, so $vm+w$ fits signed 32 bits. In the interval tests
$T2^{j_*}\le2^{36}$, and the error term in the refinement is bounded
by $2^{15+11+14+8+22+15}$, within signed 128 bits. The tail still has
$T\le2^{27}$ at its representatives.

The 108 ordinary rows and 17 factor rows give incompatible
disjunctions in all 31 cases. This completes Theorem 14.

**Corollary 15.** The conjectured value holds for $1\le N\le37$.
For $N\ge38$,
$$
            h(N,3)<\frac{28}{5}2^{N-1}-2^{23}.
$$
Indeed, the only sums still requiring a witness have $e\ge7$,
so $q<(28/5)2^{M-7}$ forces $M\ge37$ by Theorem 2. For a failure
of the strict bound we would have $\nu\ge28/5-2^{-14}>55999/10000$
and $0<28\cdot2^{M-e}-5q\le5\cdot2^{23-7}=327680$. As in Section 10
the upper endpoint is excluded by parity, and Theorem 11 applies.

## 13. Exactly seven factors of two

**Theorem 16.** Every sum $n\equiv128\pmod{256}$ in the open band
has an $M$-safe state.

Write $n=128q$. As in Section 12 we may assume $q>2^{32}$ prime
and now $M\ge37$. Put $a=32$, $Q=q\bmod160$, $\mu=M\bmod4$.
The table in [check_seven.py](check_seven.py) lists choices $(C,h)$
for each of the 64 unit classes $Q$ in each phase $\mu$. Use
$$
 C\in\{3,7\},\qquad c=C/160,\qquad
 5b=4Cq+h,\qquad \theta_0=-h/160.
$$
The table requires $-160<h<320$ and $b$ an odd integer, giving
$-2/J<\theta\le1$ and positive initial contents. Replacing $q$
by $Q$ preserves integrality and $b\bmod32$ since the difference
in $b$ is a multiple of $128C$.

### 13.1. The suffixes

For $k<5$ both other vessels have valuation $k$ as before. The
only possible direct tie would have $k=4,j=0$ and $y=z$.
Here $y=16b$, which is near $0.3n$ or $0.7n$ (within 1024),
so this cannot occur.

As in Section 12.1, the strict width bound forces $l\ge7-k$
for a reversal leading to equality, whence $x\le U/4$.
Since $Tc\le0.7$ and $0<y\le0.7n-m(n-x)+64T$ we have $m=0$
and $z>x$. For $l\ge10$, $Tx\le U/32$ and
$y\ge Tc n-Tx>x$. Thus the possible reversals double $y$
against $x$, with $l\le9$, $j\ge24$. With the same primitive
line from an exact suffix of length $s\le l$ we require
$128\mid vT$, hence $s\ge7-k$. Use the projection test of
Section 12.1 with $R=TH/32$ and the congruence
$$
  128w\equiv vT r\pmod{32\cdot 2^{v_2(v)}},
  \qquad r=bq^{-1}\pmod{32}.
$$
Also require
$$
 -T\le (w/v-Tc)R\nu-u/v\le1/1000 .
$$
Indeed the middle expression equals $y/x-Tc n/x=-T\theta$,
and $2T/J\le32/2^{24}$. It suffices that its range over the
closed band intersects this interval. The possible odd residues
from these tests are $\{1,9,11,15,17,25,31\}$ for $C=3$
and $\{1,3,9,17,25\}$ for $C=7$. Each choice avoids its set.

The common implementation in [check_powers.py](check_powers.py)
prunes the segment enumeration in Sections 12–14. Once all
lengths up to $\log_2 a$ have been tested, only $k<\log_2 a$
can need further segments. An inverse move at doubled denominator
never decreases a first numerator, and the forced final inverse
at least doubles it. If the smaller first numerator exceeds
$\lfloor a/5\rfloor$, both final numerators will exceed $2a/5$.
The projection test requires at least one to be at most $2a/5$
as $s\le l$ and $T\ge1$. Thus we can omit these continuations.

For $k\ge5$ we again have $n>5Hx$. Use the same two smaller
vessels argument and the same $(m',\rho)$ as in Section 12.1.
The replacements for (24) and (25) are
$$
 \begin{aligned}
 \theta&=c+D(\nu H/a-1/T)+\rho/T,\quad
  d=10D=2C(T/a)-5m_2,\\
 W&=Tb/a-2m_2q+(m_2/2+\rho)J,\qquad
 J\theta=-h/(5a)+W/T .
 \end{aligned}                                                \tag{27}
$$
The offset $d$ is nonzero and $|d|\ge2$ at a reversal. Such a
reversal requires $j\ge1$ by divisibility, so $l\ge6$ is impossible
since $(10-1/32)/5-1/32>1+c$. Include all dyadic ratios at
lengths through $l$ for $1\le l\le5$, verifying denominator at
most 16. For any candidate $|D|>18$ or $l\ge8$ gives
$|\theta-c|>2+c$ by (27). Thus $|d|\le180$, $l\le7$.

### 13.2. The prefixes

We detail the parameters for the common recurrence of Section 12.2.

* For $5\le k<17$ put $j_0=37-k-l\ge14$,
  $P=\min(k,6+v_2(m_2))$, $Z=dTH$ and
  $F=2CT+5Z+10a\rho-ad$. Use
  $10aT\theta=F+Z(\nu-5)$ and
  $\Delta=(TH/Z)(10aW-2Th-JF)$. The same initial interval
  $[-0.001,1.001]$ suffices. Substituting $Q$ preserves the
  first two terms of $W$ modulo $2^P$ since $q-Q$ is a multiple
  of 160. Check divisibility of the last term and $j_0\ge P$.
  Optimize $E$ and the sum at $j_0$ separately as before,
  requiring $(10aE-F)Z\le0$. Use positive displacements up to
  the computed cap congruent to $128Q$ modulo $20480$.
* If $k\ge17$ and $j\ge16$, then
  $v_2(m_2)=v_2(d)\le7$, so $s=v_2(W)=1+v_2(m_2)\le8$
  since $2^{12}$ divides $T/a$ and $J/16$. The bound
  $(2^s+2)/J+(2^s+18)/T$ for $|\theta-c|$ is less than
  $(5/32-1/T)/10-1/T$ even at the smallest $J,T$, impossible.
* For $k\ge17,j<16$ use the least representative with
  $k+j+l\ge37$ in the required phase. Again the shifts in $Tc$
  are multiples of $2^{12}$, since $16^t-1$ is divisible by 5.
  Use $P=\min(9,6+v_2(m_2))$ in the long phase. Equation (26)
  now uses the multiplier $S=8192$ in place of 256, that is
  $S(5a)J(\theta-c)=z\nu+B_0/T$ with $z=SdJH/2$ and
  $B_0=S(5a\rho-ad/2)J$. Use $-319\le-h\le159$ initially.
  Every remaining digit lies between $-SC$ and $S(5a-C)$
  in centered units. In the nonzero residue test use
  $S(5a)(2^{s-i}+18)/T$ for the absolute contribution per
  unit from index $s$ on.
* Take ranks below $r_*=13$ exactly when the representative
  $k\ge25$, and below $r_*=8$ otherwise. In both cases
  $k-P\ge r_*$. Test the early floors as before. The middle
  group uses zero center and error
  $S(5a)2^{-r_*}+\lceil S(5a)18/T_0\rceil$ per unit.
  This follows from $|X_i/T-c|\le 2^{-r_*}+18/T_0$.
  For the last $P$ ranks use the exact shift
  $S(5aX_i-CT)$ in the offset. All digits again have weight $2^i$.
  For the analogous middle error in Section 12 the code uses
  the same expression with $S=256$, $r_*=8$, $5a=80$ and
  9 in place of 18, which is at most 83.
* In both sections the code also bounds the remaining weighted
  digits by the interval at the first allowed rank. This follows
  from nesting. For the middle group its symmetric error covers
  all later ranks too. For a late rank use its two exact endpoints,
  including their $1/T$ terms. As in Section 12, test both
  $1/T=0$ and $1/T=1/T_0$.
* Require zero radius at every surviving leaf. Use $n\ge5U+128$,
  $U\ge2^{37}$, and when $2^{37}\lambda$ is a multiple of 4096
  check $B\equiv128Q\bmod4096$ and
  $\lambda T_0JH+B\equiv128Q\bmod5$. The derivation is the same
  as for size 16.

### 13.3. Finite conclusion

Set $A=1024\lambda$. Before intersecting, require
$|A-A'|2^{37}>1024|B-B'|$ across choices with unequal slopes.
The union of the intersections for the 256 combinations of $Q,\mu$
is exactly the following list.

| Case numbers | $A$ | $B$ | $\mu$ in order |
|---:|---:|---:|:---|
| 0–3 | 5120 | 128 | 0,1,2,3 |
| 4,5 | 5120 | 384 | 0,1 |
| 6–8 | 5120 | 896 | 0,1,2 |
| 9 | 5120 | 1152 | 2 |
| 10,11 | 5120 | 1664 | 0,1 |
| 12 | 5120 | 2432 | 2 |
| 13 | 5152 | 128 | 3 |
| 14 | 5168 | $-1664$ | 2 |
| 15,16 | 5200 | $-384$ | 0,2 |
| 17 | 5232 | $-1664$ | 0 |
| 18 | 5328 | $-384$ | 2 |
| 19–21 | 5376 | 128 | 0,1,2 |
| 22 | 5392 | $-384$ | 0 |
| 23 | 5440 | 128 | 0 |
| 24 | 5444 | $-3968$ | 0 |
| 25–27 | 5632 | 128 | 0,1,3 |

For [seven.txt](seven.txt), use Section 12.3 with 1024 in place
of 256 in both the band and exponent tests. The displacement
bound is $1024\cdot10000|B|<2^{37}$. The `--seven` mode of
[check_chains.cpp](check_chains.cpp) uses $7+v_2(vm+w)$ and
$j_*=37-k-l$ through $k=15$. In the refined arithmetic
$T2^{j_*}\le2^{37}$, still well within the bounds of Section 9.3.
The 104 ordinary rows and 13 factor rows give incompatible
disjunctions in every case. This proves Theorem 16.

**Corollary 17.** The conjectured value holds through $N=38$.
For $N\ge39$,
$$
              h(N,3)<\frac{28}{5}2^{N-1}-2^{24}.
$$
Repeat Corollary 15 with $e\ge8$, which forces $M\ge38$ for any
remaining exception. The lower bound on $\nu$ and upper bound on
$28\cdot2^{M-e}-5q$ are unchanged.

## 14. Exactly eight factors of two

**Theorem 18.** Every sum $n\equiv256\pmod{512}$ in the open band
has an $M$-safe state.

Here $n=256q$. We can assume $q>2^{32}$ prime, so $M\ge38$.
Take $a=64$, $Q=q\bmod320$, $\mu=M\bmod4$. Use
$$
  C\in\{3,7\},\qquad c=C/320,\qquad 5b=4Cq+h,\qquad
  \theta_0=-h/320 .
$$
For each of the 128 unit classes $Q$ and four phases $\mu$,
[check_eight.py](check_eight.py) supplies a nonempty list of
choices $(C,h)$, 987 choices in all. As before, require $-320<h<640$
and $b$ odd integral. Replacing $q$ by $Q$ preserves these tests
and $b\bmod64$. All three initial contents are positive by size.
We still have $-2/J<\theta\le1$.

### 14.1. Changes in the phase bounds

We give the details needed to apply Sections 12 and 13 with this
larger $a$. In the suffix argument for $k<6$, both other entries
have valuation $k$. The only possible direct tie is $y=z$ at
$k=5,j=0$. There $y=32b$ differs from $0.3n$ or $0.7n$ by less
than $4096$, so there is no tie. As in Section 12.1 a successful
reversal needs $l\ge8-k$ by the strict width bound. Hence $x\le U/4$,
$m=0$ and $z>x$, using $Tc\le0.7$ and
$0<y\le0.7n-m(n-x)+128T$. At $l\ge12$ we have $Tx\le U/64$
and $y\ge Tc n-Tx>x$. Only a reversal doubling $y$ against $x$
with $l\le11$ and $j\ge22$ remains.

For each actual suffix length $s\le l$ test $256\mid vT$, so
$s\ge8-k$. Use the projection test and the interval
$[-T,1/1000]$ of Section 13.1 with $R=TH/64$, since
$2T/J\le64/2^{22}$. Require
$$
    256w\equiv vT r\pmod{64\cdot 2^{v_2(v)}},
    \qquad r=bq^{-1}\pmod{64}.
$$
The same enumeration gives the following forbidden sets.

* For $C=3$ the set is
  $\{1,9,11,13,15,17,21,25,27,31,33,41,43,47,49,53,57,59,61,63\}$.
* For $C=7$ it is
  $\{1,3,5,9,15,17,25,31,33,35,41,47,49,57,63\}$.

Every choice avoids its set. For $k\ge6$, $n>5Hx$ again separates
the third vessel at a reversal. Use (27) with $a=64$. A reversal
requires $j\ge1$ and $|d|\ge2$, so $l\ge7$ is excluded by
$(10-1/64)/5-1/64>1+c$. Use all dyadic ratios through length 6,
with denominator dividing 32 as verified. For all candidates,
$|D|>36$ or $l\ge9$ would give $|\theta-c|>2+c$ by (27).
Thus $|d|\le360$ and $0\le l\le8$.

Use the following parameters for [check_powers.py](check_powers.py).

* For $6\le k<18$ use $j_0=38-k-l\ge13$,
  $P=\min(k,7+v_2(m_2))$, and the definitions of $Z,F$ and
  $\Delta$ in Section 13.2. The interval $[-0.001,1.001]$
  still suffices. In (27) the change in $Tb/a$ on substituting
  $Q$ is a multiple of $T$, and the change in $2m_2q$ is a
  multiple of $128m_2$. Check the precision and the last term
  at $j_0$, then use the same two extrema and sign check. Include
  every positive displacement up to the cap congruent to $256Q$
  modulo $81920$.
* For $k\ge18,j\ge17$, $T/a$ and $J/32$ are multiples of $2^{12}$.
  Thus $s=v_2(W)=1+v_2(m_2)=1+v_2(d)\le9$ and
  $$
    |\theta-c|\le (2^s+2)/J+(2^s+36)/T
    <(5/64-1/T)/10-1/T ,
  $$
  impossible.
* For $k\ge18,j<17$, take the least representative with
  $k+j+l\ge38$ in the given phase. Use $P=\min(10,7+v_2(m_2))$,
  $S=8192$, $-639\le-h\le319$. The shifts of $Tc$ are still
  multiples of $2^{12}$. The rank cutoffs of Section 13.2 work
  unchanged, with $k-P\ge r_*$. Replace 18 by 36 in the middle
  error and the bound for a nonzero residue. Use the same two
  endpoints of the range of $1/T$ and the nesting bound.
  For exact leaves use $n\ge5U+256$, $U\ge2^{38}$. When
  $2^{38}\lambda$ is a multiple of $16384$, check
  $B\equiv256Q\pmod{16384}$ and
  $\lambda T_0JH+B\equiv256Q\pmod5$.

### 14.2. Intervals and simultaneous failures

Some leaves now have positive error $E$. At each such leaf
compute $\lambda=y/z$ and $B=(o-B_0)JH/z$ as in Section 12.2.
The accumulated bound gives
$$
       |\nu-\lambda-B/U|\le E/|z| .
$$
For $U_*=2^{38}$ store the closed interval
$$
 I(\lambda,B,E,z)=
 [\lambda-E/|z|+\min(0,B/U_*),\,
  \lambda+E/|z|+\max(0,B/U_*)].
$$
It encloses every possible $\nu$ from that leaf. For an exact
formula use the same interval with $E=0$.

For a fixed $Q,\mu$ let $F_i$ be the exact formulas and $D_i$
the union of the positive-error intervals for choice $i$.
Write $A=4096\lambda$. Check the separation of every pair
from different $F_i$ with distinct slopes by requiring
$|A-A'|U_*>4096|B-B'|$. Also check that some $D_i$ is empty
or two $D_i$ are disjoint. This second test requires strict
separation of all the closed intervals across that pair.

If all choices fail at the same $n$, then $\nu$ cannot belong
to every $D_i$. Thus at least one exact formula in $\bigcup_i F_i$
must give $n$. For every other choice, either that same formula
occurs by separation, or its enclosing interval meets $D_i$.
Retain precisely the formulas passing these necessary tests.
When there are no positive errors this reduces to Section 11.3.
The union over all phases and classes consists of 24 formulas.

| Case numbers | $A$ | $B$ | $\mu$ in order |
|---:|---:|---:|:---|
| 0–3 | 20480 | 256 | 0,1,2,3 |
| 4–7 | 20480 | 768 | 0,1,2,3 |
| 8–11 | 20480 | 1792 | 0,1,2,3 |
| 12–14 | 20480 | 2304 | 0,2,3 |
| 15 | 20480 | 3328 | 1 |
| 16,17 | 20480 | 5376 | 1,2 |
| 18–20 | 21504 | 256 | 1,2,3 |
| 21–23 | 22528 | 256 | 0,1,2 |

Use [eight.txt](eight.txt) and Section 12.3 with 4096 replacing
256 in the band and exponent tests. Indeed
$4096\cdot10000|B|<2^{38}$. The `--eight` mode uses
$8+v_2(vm+w)$ and $j_*=38-k-l$ through $k=15$.
Here $T2^{j_*}\le2^{38}$, within the same integer bounds.
The 227 ordinary rows and seven factor rows give incompatible
disjunctions for all 24 cases. This proves Theorem 18.

**Corollary 19.** The conjectured value holds for $1\le N\le39$.
For $N\ge40$,
$$
             h(N,3)<\frac{28}{5}2^{N-1}-2^{25}.
$$
As in Corollary 15, any remaining exception has $e\ge9$, hence
$M\ge39$. A failure of the strict bound would give
$\nu\ge28/5-2^{-14}>55999/10000$ and
$0<28\cdot2^{M-e}-5q\le5\cdot2^{25-9}=327680$.
The latter upper endpoint is even, so Theorem 11 applies.

## 15. A larger range of prime chains

**Theorem 20.** For every $M\ge3$, Lemma X holds in the open
band whenever $q<2^{40}$ and $q\ne688650664411$, without any
restriction on $e$.

By Theorems 1 and 2 we first consider primes $2^{32}<q<2^{39}$.
Since $5B<q<(28/5)B$ for $B=2^{M-e}$, the exponent of $B$
is between 30 and 36 inclusive. Conversely each of these seven
intervals lies in the required range of $q$. Section 6 applies
unchanged to all these chains since $M\ge30$.

Use the 3,097 rows of [chains.txt](chains.txt) together with
906 rows of [more.txt](more.txt). The `--more` mode of
[check_chains.cpp](check_chains.cpp) derives the full sets of
excluded classes by the ordinary tests of Section 6. It uses
the following sieve to check coverage.

1. Generate the odd primes below $2^{20}$ by crossing out odd
   multiples of each odd prime starting at its square. For each
   $B$ take successive blocks of width $2^{20}$ beginning at $5B+1$,
   stopping at $\lfloor(28B-1)/5\rfloor$. Each block begins at an
   odd integer. Four workers take the block indices in the four
   residue classes modulo 4. Their private sieves partition the
   candidates. For odd primes through the square root of the last
   candidate, cross out odd multiples starting with the first in
   the block. This covers all composites because the largest
   candidate is below $2^{39}$, and all primes used to cross out
   entries are smaller than the first candidate.
2. For each row and each exclusion modulus $h$, tabulate the
   residues $bB\bmod h$ of all its exclusions $(h,b)$. For each
   remaining prime let $i=\lfloor10000q/B\rfloor$. Test rows with
   $L\le i<J$, requiring $q\bmod h$ outside every table of that
   row. The bin lies within the certified band and $q>255$ ensures
   $\gcd(a,n)=1$ for every row. Hence a passing row gives a witness
   by (11) at every exponent on the chain.

The block indices, sieve products and residues are computed with
signed 64-bit arithmetic where necessary. In particular
$10000q<2^{52}$, $bB<2^{47}$ for $b<h\le2047$, and the sieve
products used to find a first multiple are below $2^{40}$.
The checker verifies that every prime has a passing row and that
the total count is 3,154,897,023.

For $2^{39}<q<2^{40}$ the only possible $B$ is $2^{37}$.
The `--last` mode repeats this sieve with [last.txt](last.txt)
adding 378 rows to the preceding 4,003. The upper bounds become
$10000q<2^{53}$, $bB<2^{48}$ and $2^{41}$ for the sieve products.
The same prime list suffices since $q<2^{40}$. The checker counts
3,019,151,312 primes in this band, requires the unique uncovered
prime to be $688650664411$, and verifies coverage of all
3,019,151,311 others. This proves Theorem 20. The gap is in these
lists of families. It gives no evidence that every state at this
sum can be poured.

**Corollary 21.** The conjectured value holds through $N=46$.
Indeed a remaining exception needs both $e\ge9$ by Corollary 19
and the preceding valuation results, and $M-e\ge37$ by Theorem 20.
Thus $M\ge46$. The bound of Corollary 19 continues to apply.

## 16. A wider range of endpoint offsets

**Theorem 22.** Every residual sum with
$55999/10000\le\nu<28/5$ and
$0<D=28\cdot2^{M-e}-5q<41943040$ admits a witness.
For $N\ge47$,
$$
            h(N,3)<\frac{28}{5}2^{N-1}-2^{32}.
$$

The extension uses the same necessary conditions as Theorem 11.
We can assume $q>2^{39}$ prime and $e\ge9$. Add the 64 rows of
[wide.txt](wide.txt) to the 142 rows of [edge.txt](edge.txt).
As in Section 10, [check_edge.py](check_edge.py) obtains the exclusions
on the whole closed band from the ordinary `--band` verifier.
For this larger calculation it passes the unit exclusions and factor
tests to [check_offsets.cpp](check_offsets.cpp).

For each exclusion $(h,b)$, tabulate the orbit of $28-5b$ under
doubling modulo $5h$. Doubling is invertible and its period on this
orbit is a multiple $4p$ of four, since $28-5b\not\equiv0\pmod5$.
If the residue of $D$ occurs at position $j$ (starting at zero),
then $j\bmod4$ is the unique $\mu$ of Section 10. Thus for
$M-e=\mu+4t$ the exclusion holds precisely when
$t\equiv\lfloor j/4\rfloor\pmod p$. A missing residue contributes
no alternative. For a factor row take the complement of this test
with $h=a,b=0$, including all $t$ if the residue is absent.

It remains to rule out satisfying one alternative in each row.
The recursion uses the pairwise compatibility test from the referee's
[periods.py](audit-astra/periods.py). Maintain a list of chosen
congruences. A new option $(p,r)$ must have $r\equiv v\pmod{\gcd(p,m)}$
for each chosen $(m,v)$. Drop a row if some chosen congruence
implies one of its options. A row with no compatible option rules
out this branch. Otherwise select a remaining row, try every
compatible option and recurse with that row removed. The code
prefers a shortest row and can stop counting another row when it
already has as many options, leaving it pending. If some $t$ worked,
there would be a branch compatible with it all the way to the
empty list. The verifier rules this out for every positive odd
$D<41943040$ prime to 5, a total of 16,777,216 offsets.
Two threads check the classes 1 and 3 modulo 4 independently,
skipping multiples of 5. The driver requires both checks to
succeed and verifies the sum of their counts.

For the bound on $h$, $M\ge46$. A failure in the open band would
give $\nu\ge28/5-2^{-14}>55999/10000$ and
$0<D\le5\cdot2^{32-9}=41943040$. Again the upper endpoint is
excluded by parity.

## 17. Exactly nine factors of two

**Theorem 23.** Every sum $n\equiv512\pmod{1024}$ in the open band
has an $M$-safe state.

By [P] and Theorems 1 and 20 we may take $n=512q$ with $q>2^{37}$
prime, so $M\ge44$. Set $a=128$, $Q=q\bmod640$, $\mu=M\bmod4$.
For each of the 256 unit classes $Q$ and each phase $\mu$,
[check_nine.py](check_nine.py) gives a nonempty list of choices
$(C,h)$, 2,201 choices altogether. Use
$$
 C\in\{3,7\},\qquad c=C/640,\qquad
 5b=4Cq+h,\qquad \theta_0=-h/640 .
$$
Require $-640<h<1280$ and $b$ an odd integer. Increasing $q$ by
640 increases $b$ by $512C$, so the tests and $b\bmod128$ depend
only on $Q$. The initial triple $(128,b,n-128-b)$ is positive
by size, and $-2/J<\theta\le1$ as before.

### 17.1. Small $k$ and forward enumeration

For $k<7$ both other entries have valuation $k$. Again the only
candidate direct tie is $y=z$ at $k=6,j=0$, where $64b$ differs
from $0.3n$ or $0.7n$ by less than $16384$, excluding equality.
As in Section 12.1, the strict width bound forces $l\ge9-k$ at a
successful reversal. Hence $x\le U/4$, and $Tc\le0.7$ gives
$0<y\le0.7n-m(n-x)+256T$, so $m=0$ and $z>x$. For $l\ge14$
we have $Tx\le U/128$ and $y\ge Tc n-Tx>x$. Thus the first
reversal doubles $y$ against $x$, with $l\le13$ and $j\ge25$.

For actual suffix length $s\le l$, use $512\mid vT$ and hence
$s\ge9-k$. Apply the projection test of Section 12.1 with
$R=TH/128$, the interval $[-T,1/1000]$ of Section 13.1 since
$2T/J\le128/2^{25}$, and the congruence
$$
   512w\equiv vT r\pmod{128\cdot 2^{v_2(v)}},\qquad
   r=bq^{-1}\pmod{128}.
$$

[check_reversals.cpp](check_reversals.cpp) uses forward matrices,
adapting the referee's [families.cpp](audit-astra/families.cpp).
Start with the identity matrix $S$ and $P=(1,0,0)$. After $s$
pours the current contents are $V=S(x,y,z)^{\mathsf t}$ and
$P\cdot V=2^s x$. Doubling vessel $i$ against vessel $j$ subtracts
row $i$ from row $j$ and doubles row $i$. Replace $P_i$ by
$P_i+P_j$ and double the other two weights. Substitution proves
the invariant. After the forced first pour take all six directed
moves at each step, through length 13.

For final equal contents in vessels $i,j$ with third index $t$,
the endpoint numerators for $x/n$ at denominator $2^{s+1}$
are $2P_t,P_i+P_j$. Ignore equal numerators by the vertical-line
argument in Section 2. For row difference $D=S_i-S_j$ indexed
from zero, reduce $(D_0-D_2,D_1-D_2,-D_2)$ to primitive form
$(u,v,w)$ with $v>0$. This is exactly the pulled-back tie line.
The projection test requires the smaller endpoint numerator to
be at most $2a/5$ since $s\le l$ and $T\ge1$. In particular if
$\min P>a/5$ we may prune the entire subtree, since the weights
never decrease.

The row sums of absolute values and the individual weights are
at most $2^s$ by induction. Thus $|u|,v,|w|\le2^{15}$ even before
reduction, $vTr<2^{28}$, $R\le2^{12}$ and the scaled interval
products fit signed 64 bits, using
$1000\cdot28(640+448)2^{15}2^{12}<2^{53}$.
The complements of the forbidden sets among odd $r$ are as follows.

* For $C=3$ the allowed set is $\{3,5,7,37,39,67,69,99,101\}$.
* For $C=7$ it is
  $\{7,13,19,23,29,37,39,51,55,71,77,83,93,101,103,109,115,119\}$.

All choices pass this test.

### 17.2. Remaining phases

For $k\ge7$ use $n>5Hx$ and (27). A reversal requires $j\ge1$
and $|d|\ge2$, excluding $l\ge8$ since
$(10-1/128)/5-1/128>1+c$. For $1\le l\le7$ use all dyadic
ratios through length $l$ from the inverse enumeration, checking
that the denominators divide 64. For every candidate, $|D|>72$
or $l\ge10$ would give $|\theta-c|>2+c$ by (27). Thus
$0<|d|\le720$ and $l\le9$.

Use [check_powers.py](check_powers.py) with the following
parameters in the recurrences of Sections 12–14.

* For $7\le k<20$ put $j_0=44-k-l\ge16$ and
  $P=\min(k,8+v_2(m_2))$. Use $F,Z,\Delta$ from Section 13.2
  and the same initial interval $[-0.001,1.001]$. Substituting
  $Q$ in (27) changes $Tb/a$ by a multiple of $T$ and $2m_2q$
  by a multiple of $256m_2$. Check $j_0\ge P$ and divisibility
  of the last term at $j_0$. Use the two extrema and sign test
  as before, including every positive displacement up to the cap
  congruent to $512Q$ modulo $327680$.
* If $k\ge20,j\ge19$, then $T/a$ and $J/64$ are divisible by
  $2^{13}$. Thus $s=v_2(W)=1+v_2(m_2)=1+v_2(d)\le10$ and
  $$
    |\theta-c|\le (2^s+2)/J+(2^s+72)/T
       <(5/128-1/T)/10-1/T,
  $$
  contradicting (27).
* For $k\ge20,j<19$ take the least representative with
  $k+j+l\ge44$ in the required phase. Use $P=\min(11,8+v_2(m_2))$,
  $S=8192$ and $-1279\le-h\le639$. The shift of $Tc$ is a
  multiple of $2^{13}$. Use the rank cutoffs of Section 13.2
  ($r_*=13$ at $k\ge25$ and 8 otherwise), so $k-P\ge r_*$.
  Use 72 in the middle error and nonzero residue bounds. Apply
  both endpoint tests in $1/T$ and the nesting bound. At exact
  leaves use $U\ge2^{44}$ and $n\ge5U+512$. If $2^{44}\lambda$
  is divisible by $65536$, require $B\equiv512Q\pmod{65536}$
  and $\lambda T_0JH+B\equiv512Q\pmod5$.

### 17.3. Simultaneous failures

Use Section 14.2 with $U_*=2^{44}$, $A=16384\lambda$. Require
$|A-A'|U_*>16384|B-B'|$ for unequal slopes across choices before
intersecting. Again some positive-error list must be empty or two
lists must enclose disjoint sets. The verifier partitions the
classes by $Q\bmod8$ for four independent computations. The union
of the possible simultaneous failures is as follows.

| Case numbers | $A$ | $B$ | $\mu$ in order |
|---:|---:|---:|:---|
| 0–3 | 81920 | 512 | 0,1,2,3 |
| 4–7 | 81920 | 1536 | 0,1,2,3 |
| 8–11 | 81920 | 3584 | 0,1,2,3 |
| 12–15 | 81920 | 4608 | 0,1,2,3 |
| 16 | 81920 | 5632 | 2 |
| 17 | 81920 | 6656 | 2 |
| 18,19 | 81920 | 10752 | 2,3 |
| 20 | 81920 | 24064 | 0 |
| 21–23 | 86016 | 512 | 0,2,3 |
| 24–26 | 90112 | 512 | 1,2,3 |

Use [nine.txt](nine.txt) and Section 12.3 with 16384 replacing
256 in the band and exponent tests. Here
$16384\cdot10000|B|<2^{44}$. The `--nine` mode uses
$9+v_2(vm+w)$ and $j_*=44-k-l$ through $k=17$, starting the
periodic tail at $K=\max(18,v_2(d))=18$ for the family denominator
$d$. The period is at most ten. In individual phases $T\le2^{17}$,
$0\le m<T$, $v\le2^{11}$, $|w|\le2^{22}$, so $vm+w$ fits signed
32 bits. We have $T2^{j_*}\le2^{44}$ and the refinement error
is bounded by $2^{17+11+14+8+22+17}$, within signed 128 bits.
The largest tail representative has $k\le27$. The 584 ordinary
rows and 65 factor rows give incompatible disjunctions in all
27 cases, proving Theorem 23.

**Corollary 24.** For $1\le N\le47$, $h(N,3)=5\cdot2^{N-1}$.
For $N\ge48$,
$$
              h(N,3)<\frac{28}{5}2^{N-1}-2^{33}.
$$
Indeed the remaining sums have $e\ge10$ and $M-e\ge37$, hence
$M\ge47$. Failure of the strict bound would require
$\nu\ge28/5-2^{-14}>55999/10000$ and
$0<D=28\cdot2^{M-e}-5q\le5\cdot2^{33-10}=41943040$.
The endpoint is even and Theorem 22 excludes the rest.

## 18. Exactly ten factors of two

**Theorem 25.** Every sum $n\equiv1024\pmod{2048}$ in the open
band has an $M$-safe state, except possibly when $M>2^{82}$
and the sum and exponent occur in the last table of Section 18.3.

Write $n=1024q$. As in Section 17 we can suppose $q>2^{37}$
prime, now giving $M\ge45$. Take
$$
 a=256,\qquad C\in\{7,13,27\},\qquad c=C/1280,\qquad
 5b=4Cq+h,\qquad \theta_0=-h/1280.
$$
[check_ten.py](check_ten.py) lists choices $(C,h)$ for the 512
unit classes $Q=q\bmod1280$ and four phases $\mu=M\bmod4$,
5,013 choices in total. Test $-1280<h<2560$, $b$ odd integral.
These tests and $b\bmod256$ are invariant on each class since $b$
changes by $1024C$ per period. Again all three entries are
positive and $-2/J<\theta\le1$.

### 18.1. A stronger bound for the third vessel

For $k<8$, both other entries have valuation $k$ as before.
The only candidate direct tie has $k=7,j=0,y=z$. Here
$y=128b-m(n-256)$ with $128b$ within $65536$ of $0.7n$, $1.3n$ or
$2.7n$. Since $0\le m<128$, this excludes $y=z$.

The strict width bound gives $l\ge10-k$ at a successful reversal,
so $x\le U/4$. For $k<7$ except $(k,C)=(6,27)$, $Tc\le0.675$ implies $m=0$
and $z>x$, using $0<y\le0.675n-m(n-x)+512T$. For $l\ge16$ we have
$Tx\le U/256$ and $y\ge Tc n-Tx>x$. For $k=7$ or $(k,C)=(6,27)$,
the values of $Tc$ are $0.7,1.3,2.7,1.35$. Here $l\ge16$
would also exclude a reversal.
Indeed $n/x=\nu TH/256=\nu 2^{k+l-8}>5\cdot2^{14}$,
using $k\ge6$ (the exponent can be 14 at $k=6,l=16$).
Both $Tc$ and $1-Tc$ are at least $0.3$ from any integer.
In (1) the coefficient of $n$ is $Tc-m$ and that of $x$ is
$m-T\theta$. For $z=n-x-y$ these become $1-Tc+m$ and
$T\theta-m-1$. Since $0\le m<T$ and $-2/J<\theta\le1$,
both coefficients of $x$ have magnitude at most $4T$.
Thus for either vessel the term in $n$ has magnitude at least
$0.3n>24576x$, while $(4T+1)x\le513x$. Neither vessel can lie
between zero and $x$.
Thus $l\le15$ and $j\ge23$.

At $k=7$ we have $n>2Hx$. Write $Y<x$ for the vessel doubled
against $x$ at the reversal. The first step leaves their **sum**
unchanged. After $t$ steps with $1\le t\le l$ their sum is at most
$2^{t-1}(x+Y)<Hx<n/2$, by induction. The third vessel therefore
stays larger than their sum and cannot tie. The tie equation
between the other two has $w=0$ as in Section 12.1. In primitive
form $Y/x=-u/v$ has denominator $2^{j+1}$, since $v_2(Y)=7$.
This contradicts $v\le2^{l+1}$.

It remains to use [check_reversals.cpp](check_reversals.cpp) in
`--ten` mode for $k<7$. As in Section 17.1, require $1024\mid vT$
and hence $s\ge10-k$ at length $s\le l$. Take $R=TH/256$ in the
projection and interval tests, where $2T/J\le128/2^{23}$.
The congruence becomes
$$
  1024w\equiv vT r\pmod{256\cdot 2^{v_2(v)}},\qquad
  r=bq^{-1}\pmod{256}.
$$
For $(k,C)=(6,27)$ omit the interval test and permit either
sign of $r$ in the congruence. Indeed the vessel about to double
may be either of the other two, whose contents are congruent to
$Tb$ and $-Tb$ modulo 256. This step removes any need to determine
$m$ for that case. Everywhere else in this enumeration $m=0$
and the reversal must double $y$. The same pruning applies.
The unreduced coefficients have
absolute value at most $2^{17}$, $R\le2^{13}$, and the largest
products in Section 17.1 remain below $2^{58}$. The checker
computes the three forbidden sets and tests the choices, leaving
11, 32 and 57 allowed residues for $C=7,13,27$ respectively.

### 18.2. The prefix bounds

For $k\ge8$ use (27) with $n>5Hx$. Reversals need $j\ge1$ and
$|d|\ge2$, excluding $l\ge9$ by $(10-1/256)/5-1/256>1+c$.
Use all dyadic ratios from inverse segments through length 8,
checking that their denominators divide 128. For any candidate
$|D|>144$ or $l\ge11$ contradicts $|\theta-c|\le2+c$, giving
$0<|d|\le1440$ and $l\le10$. Also $|d|H\le6a$ since
$$
 |d|(5H-1)\le10a(2+c+1/T)<24a .
$$

Use the following parameters and bounds in [check_powers.py](check_powers.py).

* At $8\le k<22$, $j_0=45-k-l\ge14$. Set
  $P=\min(k,9+v_2(m_2),j_0-\log_2 d_0)$ where $d_0$ is the
  reduced denominator of $m_2/2+\rho$. As in Section 13.2 the
  changes in the first two terms of $W$ are multiples of $T$
  and $512m_2$ respectively. Check the last term and $0<P\le j_0$.
  Use the same $F,Z,\Delta$ and interval $[-0.001,1.001]$.
  Include every positive displacement up to the cap congruent to
  $1024Q$ modulo $1310720$.
* One shortcut precedes the two extrema calculations. When
  $W\bmod2^P$ is nonzero with valuation $s$, some index $i\le s$
  has $f_i+i\le s$. Every digit from index $s$ on is therefore
  in the interval at $f=s$. For $Z>0$ take its upper endpoint
  $E$ and put $V=T$. For $Z<0$ take its lower endpoint and
  put $V=0$. Then $(2^s-1)V+(2^{j_0}-2^s)E$ bounds $W$ in
  the required direction at $j_0$. If $(10aE-F)Z\le0$ and
  this bound gives $\Delta\le0$, discard the event. Otherwise
  use the original recurrence.
* At $k\ge22,j\ge21$ both $T/a$ and $J/128$ are divisible by
  $2^{14}$. Hence $s=v_2(W)=1+v_2(m_2)=1+v_2(d)\le11$, and
  the bound $(2^s+2)/J+(2^s+144)/T$ for $|\theta-c|$ is
  less than $(5/256-1/T)/10-1/T$, impossible.
* At $k\ge22,j<21$ take the least representative with
  $k+j+l\ge45$ in the required phase. Use $P=\min(12,9+v_2(m_2))$,
  $S=8192$, $-2559\le-h\le1279$. The shifts of $Tc$ are
  multiples of $2^{14}$. Take $r_*=13$ when $k\ge26$ and 8
  otherwise, so $k-P\ge r_*$. Use 144 in the middle error and
  nonzero residue bounds of Section 13.2. The checker can apply
  the latter bound at the root using the whole range of $h$
  whenever $1+v_2(m_2)$ and $v_2((m_2/2+\rho)J)$ differ and
  their minimum is below both $j$ and $P$. That minimum is
  the valuation of the required residue for every odd $Q$.

For each $C,\mu$ the Python code computes the rank lists, then
[check_prefixes.cpp](check_prefixes.cpp) performs the recursion
of Sections 12.2 and 13.2 with the same endpoint tests and nesting
bound. The previous occurrence of each transition is recorded.
At a node with minimum rank $r$ take a transition at rank $r'\ge r$
only if its previous occurrence has rank below $r$. This keeps
the first permitted occurrence. At surviving leaves the verifier
returns $y,z,o-B_0,E,T_0,H,J$ to the Python code.

Before filtering, the least representative has
$k\le\max(25,48-j-l)$ since enforcing the phase adds at most
three to $\max(22,45-j-l)$. Thus $T_0\le2^{48}$ and
$T_0JH\le2^{55}$ since $H\le2^{10}$ and $J\le2^{20}$.
We have $0\le m_2\le 2T_0$, so $2m_2Q<2^{61}$,
and $|(m_2/2+\rho)J|\le(T_0+1)J<2^{56}$. In the
accumulators $|y|$ and $E$ are below $2^{46}$. An exact late
digit has $|X_i-Tc|\le 2^{11}+144$, so the absolute offset per
unit is below $2^{35}$, and $|o|$ and the nonzero-residue cost
are below $2^{55}$. Also $|B_0|<2^{52}$ and $|z|<2^{53}$.
Thus signed 64 bits suffice before the multiplications by $T_0$
in the range comparisons, which use signed 128 bits.

At exact leaves require $n\ge5U+1024$, $n<28U/5$, $U\ge2^{45}$
as before. The equality $zn=yU+(o-B_0)JH$ also requires
$$
 \begin{aligned}
 (o-B_0)JH &\equiv1024Qz\pmod{2^b},\\
 (yT_0+o-B_0)JH &\equiv1024Qz\pmod5,\qquad
 b=\min(45+v_2(y),18+v_2(z)).
 \end{aligned}
$$
Indeed $n\equiv1024Q$ modulo $5\cdot 2^{18}$, and $T/T_0$
is a power of 16. This test works even for nonintegral intercepts.
As before an integral intercept forces a dyadic slope. Conversely,
if $2^{45}\lambda$ is integral, $B$ must be integral.

### 18.3. Simultaneous failures

Apply Section 14.2 with $U_*=2^{45}$ and $A=65536\lambda$.
For a shortcut, sort the distinct $A$ across all choices.
If there are fewer than two, separation of unequal slopes is
vacuous. Otherwise the smallest consecutive gap times $U_*$
must exceed $65536$ times the full spread of the intercepts,
or the checker performs the full pairwise test of Section 11.3.
In either case it establishes separation before using membership
in the exact lists.

For the positive-error intervals compute the intersection of the
unions for **all** choices, requiring it to be empty. At each step
intersect every surviving closed interval with every interval of
the next choice, keeping singleton intersections too. Thus at least
one exact list must account for a simultaneous failure. Test its
formulas against each other choice as in Section 14.2. The union
over the 2,048 combinations of $Q,\mu$ leaves these 40 formulas.

| Case numbers | $A$ | $B$ | $\mu$ in order |
|---:|---:|---:|:---|
| 0–3 | 327680 | 1024 | 0,1,2,3 |
| 4–7 | 327680 | 3072 | 0,1,2,3 |
| 8–11 | 327680 | 7168 | 0,1,2,3 |
| 12–15 | 327680 | 9216 | 0,1,2,3 |
| 16,17 | 327680 | 11264 | 1,3 |
| 18–21 | 327680 | 13312 | 0,1,2,3 |
| 22,23 | 327680 | 19456 | 0,2 |
| 24–26 | 327680 | 21504 | 0,1,3 |
| 27 | 327680 | 31744 | 2 |
| 28 | 327680 | 39936 | 2 |
| 29,30 | 327680 | 48128 | 1,2 |
| 31 | 327680 | 123904 | 0 |
| 32 | 327680 | 132096 | 0 |
| 33 | 327680 | 134144 | 3 |
| 34–36 | 344064 | 1024 | 0,1,3 |
| 37–39 | 360448 | 1024 | 0,2,3 |

Use Section 12.3 with scale 65536 and [ten.txt](ten.txt).
For $L=\lfloor (10000A-\mathbf 1_{B<0})/65536\rfloor$,
the checker verifies that $10000(A/65536+B/U)$ lies in $[L,L+1]$
at both $1/U=0$ and $1/U=2^{-45}$. This suffices by linearity.
The `--ten` mode of [check_chains.cpp](check_chains.cpp) takes
$10+v_2(vm+w)$ and $j_*=45-k-l$ through $k=18$. The periodic
tail starts at $\max(19,v_2(d))=19$ for the family denominator
$d$, and the largest representative has $k\le28$. In individual
phases $m<T\le2^{18}$ and $vm+w$ fits signed 32 bits. Also
$T2^{j_*}\le2^{45}$. The refinement error is at most
$2^{18+11+14+8+22+18}$, within signed 128 bits. The bounds on
the unrefined tail products in Section 6.3 grow by at most a
factor of 16.

There are 1,171 ordinary rows and 65 factor rows. As in Section 12.3
use $M=\mu+4t$. The checker proves the disjunctions incompatible
for every $t$ in 37 cases. In cases 1, 3 and 21 it starts the
same recursion with $t$ fixed modulo 630, proving incompatibility
for every residue outside the following table. In each of the five
listed classes it also proves incompatibility for $0\le t<2^{80}$.

| Case | $\delta$ in $n=5U+1024\delta$ | $\mu$ | Remaining $t\bmod630$ |
|---:|---:|---:|:---|
| 1 | 1 | 1 | 456 |
| 3 | 1 | 3 | 275, 335 |
| 21 | 13 | 3 | 56, 216 |

For the bounded check, maintain $t=x\bmod m$ with $0\le x<m$.
Merging with $t=r\bmod p$ requires $g=\gcd(m,p)$ to divide $r-x$.
When $g=p$ the compatible option is already satisfied. Otherwise
the least nonnegative lift is
$$
 x'=x+m\,\left(\frac{r-x}{g}\left(\frac{m}{g}\right)^{-1}
                  \bmod \frac{p}{g}\right).
$$
All possible $t$ in this branch are $x'+j\,mp/g$ with $j\ge0$.
The checker may therefore omit an option with $x'\ge2^{80}$
and stop a branch when its least representative reaches the bound.
It uses these omissions only on the listed residues. This proves
that any exception needs $t\ge2^{80}$, hence $M=4t+\mu>2^{82}$
since $\mu$ is odd. The five classes are necessary conditions only.
In particular, case 21 at $t\equiv126\pmod{630}$, i.e.
$M\equiv507\pmod{2520}$, is tested **without** the bound and
gives a contradiction. This completes Theorem 25.

## 19. The last sum for 49 pours

**Corollary 26.** We have $h(N,3)=5\cdot2^{N-1}$ for every
$1\le N\le49$. For $N\ge49$,
$$
              h(N,3)<\frac{28}{5}2^{N-1}-2^{34}.
$$

By Corollary 4 and Theorems 7, 9, 12, 14, 16, 18 and 23 any
remaining residual sum needs $e\ge10$. Theorem 20 gives $M-e\ge37$.
For $e=10$ the table and bounded check in Section 18.3 force
$M>2^{82}$, and those sums have
$\nu\le5+13312/2^{48}<55999/10000$. Otherwise $e\ge11$,
so $M\ge48$. This proves equality through $N=48$.
For $M\ge48$ a failure of the strict bound would
require $\nu\ge28/5-2^{-14}>55999/10000$ and $e\ge11$, whence
$0<28\cdot2^{M-e}-5q\le5\cdot2^{34-11}=41943040$.
The upper endpoint is even and Theorem 22 excludes the rest.

At $M=48$, the conditions $e\ge11$ and $M-e\ge37$ force
$e=11$ and $M-e=37$. Thus $q<(28/5)2^{37}<2^{40}$,
leaving just $q=688650664411$ by Theorem 20. This sum is residual at $k=2$
since $n-2^{46}<6U$ and $8\mid n-2^{46}$. The
[second referee](audit-astra2/N49.md) found the following triple
for $n=2048q=1410356560713728$.
$$
 (a,b,c)=(512,14874854351257,1395481706361959).
$$
We give a separate check of 48-safety in
[check_n49.cpp](check_n49.cpp) with input [n49.txt](n49.txt).

### 19.1. Prefix test

Stop at the first tie or just before the first reversal as in
Section 1. For every $j,k\ge0$ with $j+k\le48$ put
$J=2^j$, $T=2^k$, $x=aJ$, $s=n-x$. We need $s\ge2$.
Track either other label, starting at $b_0=b$ or $c$.
As in Section 8, write its current content as
$$
 y=Tb_0-ms-aW,\qquad
 W=\sum_{i=0}^{j-1}2^i X_i,\qquad
 X_i=2^{f_i}\left(\lfloor m/2^{f_i}\rfloor+\epsilon_i\right).
$$
Here $0\le m<T$ records the pair steps in order, appending 1 if
the tracked label loses liquid and 0 otherwise. At doubling $i$
of the first vessel, $f_i$ pair steps remain and $\epsilon_i$ is 1
if the tracked label supplies that doubling, 0 otherwise.
Indeed a pair step doubles $y$ and subtracts the appended bit
times the current pair sum. A doubling reduces that sum by $a2^i$,
so the correction to $W$ at that step is $2^i$ times the current
prefix of $m$ plus $2^i\epsilon_i$. The remaining $f_i$ pair steps
double this correction $f_i$ times.

The function `prefix` tests a requested $W$, ignoring legality
of the steps. First require $0\le W\le W_{\max}=T(J-1)$, since
$0\le X_i\le T$. When $J=1$ this forces zero, and when $T=1$
every value in range has a binary expansion of the required length.
Otherwise branch on the **first step**.

* A pair step fixes $D$ to be $T/2$ if $m\ge T/2$, zero otherwise.
  Each subsequent $X_i$ includes $D$ from this leading bit, since
  $2^{f_i}\le T/2$. Recurse on $(J,T/2,m-D,W-D(J-1))$.
* A doubling contributes 0 or $T$. The remaining weights are even.
  For even $W$ try $(J/2,T,m,W/2)$ and $(J/2,T,m,(W-T)/2)$.

Thus every actual prefix passes this test for its own $W$.

### 19.2. Ties and reversals

The checker intersects $0\le m<T$ with
$$
 \left\lfloor\frac{Tb_0-aW_{\max}}{s}\right\rfloor
 \le m\le\left\lfloor\frac{Tb_0-1}{s}\right\rfloor .
$$
These bounds follow from $1\le y\le s-1$. Put $V=Tb_0-ms$.
Direct ties require $y=x<s$ for one label or $y=s/2$ for even $s$.
Test each integral $W=(V-y)/a$ for these targets.

When $j+k<48$, a reversal doubles some $1\le y<\min(x,s)$
against $x$. Intersect $[0,W_{\max}]$ with the integer interval
$$
 \left\lceil\frac{V-\min(x,s)+1}{a}\right\rceil
 \le W\le\left\lfloor\frac{V-1}{a}\right\rfloor .
$$
Both lower bounds in this subsection are clipped at zero, so
truncation toward zero for a negative numerator is harmless.
After this move the three entries are $x-y,2y,s-y$, affine in
$W$ since $y=V-aW$.

The function `suffix` checks all three pairs on each such interval,
including immediately after the reversal and at the last allowed
depth. Order a pair $p,q$ by slope so the gap $q-p$ is nondecreasing.
If its sign is strict throughout, the smaller label is fixed.
Otherwise split at the root, testing `prefix` there if it is integral.
Identically equal lines would cause rejection. On each strict side,
if budget remains, double the smaller and subtract it from the larger.
This again gives affine entries. The recursion starts with
$48-j-k-1$ moves left and covers every legal continuation to a first tie.

For the given input $n<2^{51}$, $a=2^9$, $JT\le2^{48}$.
The prefix products $Tb_0,ms$ are below $2^{99}$, and
$aW_{\max}<2^{57}$. At a reversal $0<V\le s-1+aW_{\max}<2^{58}$.
The initial affine intercepts after reversal have magnitude below
$2^{59}$ and the slopes at most $2a$. Each step at most doubles
these bounds, with at most 47 more steps. Even differences of
lines evaluated at $W\le2^{48}$ fit signed 128-bit arithmetic.

The checker accepts the positive triple of the required sum and
finds no possible tie. A first zero within 49 pours would need a
tie within 48, so this excludes the last sum above $5U$.
Together with the lower bound from [P] this gives
$h(49,3)=5\cdot2^{48}=1407374883553280$, completing the proof.
This calculation covers only $e=11$ on the exceptional chain.
