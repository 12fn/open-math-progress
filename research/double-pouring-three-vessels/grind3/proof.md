# Further reductions of the prime case

Write G for [grind2/proof.md](../grind2/proof.md) in
`research/double-pouring-three-vessels/`, P for [the parent proof](../proof.md)
and A for [the first continuation](../lemmaX/proof.md).
G identifies the parent baseline as `4b4bab0f0285435e5f7a6cb89e4187e816a97a47`.
We use the audited and corrected G supplied here, including its Theorems 1, 20,
22, 25 and Corollary 26. All new finite tests use integer arithmetic and
are specified below. The results concern Jäger–Lehtilä Conjecture 17.

Let $U=2^M$, $n=2^e q$ with $q$ odd, $\nu=n/U$, $5<\nu<28/5$.
We seek an $M$-safe triple, meaning a positive integer triple of sum $n$
with no tie through depth $M$ inclusive. A pour replaces two entries
$x\le y$ by $2x,y-x$. A first zero must follow a tie. By P and A it
suffices to treat the residual sums in this band, and by G we can
restrict attention to $q$ prime.

**Reading guide.** The proofs share the prefix identity (1) and
the nesting estimate (6). In both, the indices $j,k,l$ count
doublings of the first vessel, other-pair pours and the remaining
budget, respectively. The capital letters $J,T,H$ denote the
corresponding powers of two.

* For the exact range of $h$, follow §§1–3, 5–9, 12 and 18.
  The prime band checks and the fixed-valuation checks are
  complementary. At the end an exception would have to have
  both $e\ge13$ and $M-e\ge42$.
* For the estimate on the number of possible exceptions, §10
  uses the identities of §§6–7 with a new first vessel. The
  reduction of repeated ranks is in §10.3. The argument in
  §10 for $e\ge12$ does not depend on the certificate tables.
* For the bounded interval near $5U$, the main proof is §20.
  The early reversal argument uses the projected length in
  §10.1. The count for small $j$ uses §10.3, and the count
  for large $j$ uses the spacing estimates of §§11.3 and 15.5.
  Sections 13–14 give the intermediate affine restrictions,
  useful for the different construction in §16. To remove two
  more residue classes see §§15, 17 and 22.
* For the improvement at the upper endpoint, read §§4, 19
  and 21 together with the band coverage.

See [RESULT.md](RESULT.md) for the combined statements, the
remaining gap and the replay commands.

**Theorem 1.** All members of the chain $q=688650664411$, $M=e+37$,
$e\ge0$, have an $M$-safe triple. One can take first entry 163,
and second entry the integer in
$(8265n/114688-163,8265n/114688]$ congruent to $123n$ modulo 163.

**Theorem 2.** Every sum in the band with $e=10$ has an $M$-safe triple.

Only five classes from G §18.3 need new work for Theorem 2. Put
$$
 M=M_0+2520t>2^{82},\qquad n=5U+F,\qquad
 (M_0,F)\in\{(1103,1024),(1343,1024),(1825,1024),(227,13312),(867,13312)\}.
$$
Thus $t$ is a nonnegative integer. The proof uses the extra freedom
of choosing the initial slope and residue independently. In particular
we will not need to control every iterate of a periodic slope by
the real inequalities alone.

## 1. Prefixes

Use an odd $7\le a\le511$ coprime to $n$, and $r\in[0,a)$ integral.
Choose $\beta=c/d\in(0,1/2]$. The witness is
$(a,b,n-a-b)$ with $\beta n-a<b\le\beta n$ and $b\equiv rn\pmod a$.
Theorem 1 uses its stated data. For Theorem 2 use the rows
$(M_0,a,r,c,p)$ of [ten.txt](ten.txt) with
$$
 d=a2^p,\quad 0\le p\le19,\quad a\nmid Fc.
$$
All entries are positive by the sizes of $n,d,a$. Coprimality holds
by primality and size, or directly for Theorem 1.

As in G §§1, 6 and 19, stop at the first tie, or immediately before
the first reversal (a move subtracting from the first vessel), whichever
comes first. Write $j$ for the number of doublings of that vessel,
$k$ for the other pours so far, $l=M-j-k$ and
$J=2^j,T=2^k,H=2^l$. The first vessel has $x=aJ$.
Follow either other label $y$, initially $b_0$, with $(C,r_0)=(c,r)$
or $(d-c,1-r)$ respectively. Write $\gamma=C/d$,
$\theta_0=(\gamma n-b_0)/a\in[0,1]$. We have
$$
 y=T b_0-m(n-x)-aW=(T\gamma-m)n+(m-T\theta)x,
 \qquad T\theta=(T\theta_0+W)/J,
$$
where $0\le m<T$, $0\le\theta\le1$ and
$$
 W=\sum_{i=0}^{j-1}2^i X_i,\qquad
 X_i=2^{k-r_i}\left(\left\lfloor m/2^{k-r_i}\right\rfloor+\epsilon_i\right).
 \tag{1}
$$
Here $r_i$ counts other-pair steps before doubling number $i$,
numbered from zero. At an other-pair step $y$ becomes $2y$
or $2y-(n-x)$, appending the corresponding bit to $m$ and
doubling the accumulated $W$. At a doubling, $y$ loses $\epsilon_i x$
with $\epsilon_i=0,1$, adding $2^i$ times the current bit prefix plus
$2^i\epsilon_i$ to $W$. This proves the formulas.

The direct tests are $x=y$ and $y=(n-x)/2$. For a reversal follow
the label $0<y<x$ about to double, and pull the tie back through
the remaining word, including that reversal. Write the primitive line as
$ux+vy=wn$ with $v>0$. The direct lines have
$(u,v,w)=(-1,1,0),(1,2,1)$. The vertical case is impossible.
Indeed in the simplex of sum 1 the tie has endpoints with denominator
dividing 2. Each inverse pour halves one entry and adds the half to
another. Thus through $s$ moves the resulting nondegenerate segment
has dyadic endpoints of denominator dividing $2^{s+1}$. A vertical
line would make $aJ/n$ dyadic, contradicting $q\nmid a$.
Also $|u|,v\le2^{s+1}$ since pulling a row back replaces one coefficient
by twice itself minus another, at most doubling the width.
If the projected endpoints on the first axis in units $2^{-s-1}$
are $i\le i'$, we need
$$
 i\nu T2^{l-s}\le 2a\le i'\nu T2^{l-s}.                    \tag{2}
$$
When $k\ge11$, this forces $i=0$. The pulled-back segment satisfies
$0\le y\le x$ throughout, so its endpoint at $x=0$ is the origin
and $w=0$.

For a line put $R\equiv Tr_0-m\pmod a$, $0\le R<a$. Necessarily
$$
 T\theta=(T\gamma-m-w/v)\nu HT/a +m+u/v,                    \tag{3}
$$
$$
 a\mid w-vR,\quad z=(w-vR)/a,\quad
 zTH(n/U)\equiv u\pmod h,\qquad h=\operatorname{odd}(v).     \tag{4}
$$
Indeed $y\equiv Rn\pmod a$ and $(w-vR)n-uaJ$ is divisible by
$av$. Divide by $a$, multiply by $TH$, and cancel $U$ modulo $h$.
Any common prime of $z,h$ divides $w$ and would divide $u$ by (4).
Consequently (4) either fails or specifies one residue modulo $h$,
including the vacuous condition at $h=1$.

For any $0\le y\le x$ we may use (3) with $w=0,v=1$ and
$-1\le u\le0$ as an interval test. In particular
$|T\gamma-m|\le 2a/(5H)$. For the other-pair tie
$|T\gamma-m-1/2|\le a/(5H)$.

## 2. A bound for late phases at valuation ten

Here $n=5U+F$ as in Theorem 2. Write $m'=m+1/2$, $\rho=0$
for an other-pair tie. For $x=y$ or a reversal write $m'=m$,
$\rho=-y/x\in[-1,0]$. In either case
$$
 D=T\gamma-m',\quad |D|\le2a/(5H),\qquad
 T\theta=D\nu HT/a+m'+\rho.                                 \tag{5}
$$
The reduced denominator of $\gamma$ has an odd factor greater than
1 by $a\nmid FC$, valid for both labels. Thus $|D|\ge1/(2d)$.
It follows that $H\le4ad/5<2^{38}$.

Suppose $j\ge100$. For a reversal at $k\ge11$, $w=0$, so
$vy=-uaJ$ gives $2^{j-l-1}\mid y$. The same divisibility holds
for $x=y$. When $k\ge11$ in these two cases and $m>0$, let
$z_2=10+v_2(m)$, and for an other-pair tie at any $k$ let $z_2=9$.
Whenever $z_2<k$ and $z_2<j-l-1$, (1) gives $v_2(W)=z_2$.
For the pair tie use $aW=Tb_0-(m+1/2)(n-x)$, and otherwise
$aW=Tb_0-m(n-x)-y$.

Some $i\le z_2$ then has $i+k-r_i\le z_2$. By nesting, every
$X_i$ from index $z_2$ onwards belongs to $[L,L+2^{z_2}]$, where
$L=2^{z_2}\lfloor m/2^{z_2}\rfloor$. Consequently
$$
 L-T2^{z_2}/J\le T\theta\le L+2^{z_2}+T2^{z_2}/J.              \tag{6}
$$

**Large $j,k$.** Suppose $k\ge43$. Now $aD=C2^{k-p}-am'$
gives $|D|\ge1/(2a)$. For integral $m'$ we have $0<|aD|<2^{17}$
and $k-p\ge24$. Hence $m\ne0$ and $v_2(m)\le16$, so $z_2\le26$.
For either event type (6) applies. Its unexpanded interval contains
$m'$. Thus (5) would give
$$
 5/(2\cdot511^2)\le |D|\nu H/a
 \le (2^{26}+1)2^{-43}+2^{26-100},
$$
which is false.

**Large $k$, small $j$.** The following argument is useful even when
the slope has a long doubling period. Suppose $k\ge43$, $j<100$.
Then $k=M-j-l>2^{82}-138$. By (1) and (5),
$$
 W/T = (b_0-F\gamma-5JH m')/a+Jm'/T+J\rho/T+FD/(aT).
 \tag{7}
$$
In the list of at most 99 ranks $r_i$ there is a gap
$(R_*,R_*+200]$, choosing among the 100 disjoint such intervals
with $R_*=0,200,\ldots,19800$. Suppose $i_*$ ranks are at most
$R_*$. The corresponding terms of $W/T$ sum to a dyadic $Y$
of denominator dividing $2^{R_*}$. All later $X_i/T$ differ from
$\gamma$ by at most $2^{-R_*-200}+206/T$, since they are endpoints
of binary intervals enclosing $m/T$. Comparing (7) with
$Y+(J-2^{i_*})\gamma$ yields
$$
 |aY-b_0+5JH m'+(F-a2^{i_*})\gamma|
 \le aJ2^{-R_*-200}+ (414aJ+206F)/T
 <2^{-R_*-60}.
$$
The first error bound uses $|m'-T\gamma|\le205$ and $|\rho|\le1$.
But the expression is a rational with denominator dividing
$a2^{\max(R_*,p,1)}$, and it is nonzero. Otherwise
$(F-a2^{i_*})C/(a2^p)$ would be dyadic, contrary to $a\nmid FC$.
This proves the contradiction. In particular the unknown low bits of
$b_0$ do not require any periodicity hypothesis. The argument also
works at $j=0$.

Thus only $k\le42$ remains. Here $j>2^{82}-80$ by the bound on $H$.
We use (6) whenever $z_2<k$ in its stated cases and $[0,T]$
otherwise. In all comparisons with (3) or (5) we can set $\nu=5$
and discard the errors in (6), **retaining endpoints**. Indeed the
comparison at 5 has denominator dividing $adv$ for a tested line,
or $ad$ for the endpoints of the interval test. These denominators
are below $2^{51}$ for $l\le12$. The change from $F/U$ in (5)
or (3) and the error in (6) are together below $2^{-100}$, even
using $|T\gamma-m-w/v|\le T+2^{14}$ on tested lines.
For projection (2) use a strict lower comparison at 5 and a weak
upper one. A strict failure of the upper test by at least one at 5
persists because $i' T 2^{l-s}F/U<1$. The same rounding applies
to $x\ge n$ and $2x>n$ tests, with equality at 5 impossible since
$a$ is odd and greater than 5.

## 3. Finite tests for the two theorems

[check.cpp](check.cpp) builds forward matrices independently of the
inverse-word search. The rows after $s$ pours give the current state
as a function of the state at the reversal. At denominator $2^s$
the vector $P$ expresses the original first coordinate in terms
of that current state. Initially it is $(1,0,0)$. For a pour
doubling $i$ against $j$, $P_i$ becomes $P_i+P_j$ and the others
double by the inverse rule. Its minimum cannot decrease. Thus a
minimum above $511/5$ precludes (2) forever. Start with the specified
reversal and try all six directed pours at each remaining step,
through $s=11$. At each length and tie between labels $x',y'$,
with third label $r'$, the endpoints for (2) are $2P_{r'}$ and
$P_{x'}+P_{y'}$. The tie row is the difference of the corresponding
forward rows. Subtracting its third coefficient from the first two,
negating the third for the right side, and dividing out the signed
gcd gives $(u,v,w)$. Identical records can be merged.

For Theorem 1 take the closed band $[50105,50106]/10000$, checked
to contain the stated $q/2^{37}$. Use $k=0,\ldots,13$ individually
and $k=14,15,16$ for three tails with increment 3. Indeed
$d=7\cdot2^{14}$ and $C-r_0d$ is divisible by $a$. Keeping
$m-\lfloor T\gamma\rfloor$ fixed preserves $T\gamma-m$ and
$R\bmod a$ on the tail. In (2) only $i=0<i'$ can work there and
then the bounds hold for every member. For (3) divided by $T$ use
the representative and the limit, replacing $(m+u/v)/T$ by
$\gamma$ at the limit. These enclose every value by affinity in
$1/T$. Include both band endpoints, and in (4) include the orbit
of the forbidden residue under division by 8 until it repeats.
The checker rejects if any forbidden residue matches $q/2^{37}$.

For both theorems let $L_*=10$ for Theorem 1, 11 for Theorem 2.
For each label, $k$ and $0\le l\le L_*+1$, skip $x\ge n$ if
forced. Try $m=\lfloor T\gamma\rfloor+i$ for
$|i|\le\lfloor2a/(5H)\rfloor+2$ by §1, imposing $0\le m<T$
outside the tails.

* Use (3) and $2R\equiv1\pmod a$ for the other-pair tie.
  In particular the test keeps the actual $H$ even when the
  artificial choice $H=1$ would give $x\ge n$. This is the change
  to G §6 that helped find the chain witness.
* Test $0\le y\le x$ by (5) with $-1\le\rho\le0$.
  At $l=L_*+1$ require both tests to have failed. This excludes
  every larger $l$. Indeed $m+1/2$ lies in the allowed unexpanded
  interval for a pair tie, and $m$ lies there for a small vessel.
  Decreasing $H$ contracts towards those points, using a convex
  combination with $\rho=0$ in the second test. For Theorem 2
  this reasoning can be applied with the error in (6) for the
  original $j$, still below the stated rounding margin. For
  larger $l$ with $k\ge11$ the small-vessel test only needs
  to cover a direct tie or a reversal leading to a tie, so the
  through-origin divisibility used for (6) still applies.
* For surviving small vessels test $x=y$ when $2x\le n$ is
  possible, and all segments $1\le s\le l$ passing (2). Check
  (3) and (4). The segment loop solves $vR=w\bmod a$ by dividing
  out $\gcd(v,a)$ and trying all lifts. The interval comparison
  multiplies by $adv$ times the band scale and retains overlaps.
  For Theorem 2 we may drop nonunit residues in (4) since $q$
  is prime and larger than every $h$.

In Theorem 2 the resulting disjunction for each row is necessary
for its failure. [crt.py](crt.py) evaluates
$5+F2^{-M_0}(2^{-2520})^t$ modulo each $h$ over one period
(the code cancels 1024 first). Each match gives one option
$t\equiv r\pmod p$. To intersect all the disjunctions start with
$t=x\bmod m$, initially $0\bmod1$. Drop options incompatible
modulo $g=\gcd(m,p)$. An option with $g=p$ left over satisfies
the row already. Otherwise lift to
$$
 x+m\big((r-x)/g\cdot(m/g)^{-1}\bmod (p/g)\big)\pmod{mp/g}.
$$
Branch on all the lifts from a shortest remaining row, retaining
the lifted versions of the other rows. An empty option set proves
incompatibility in that branch. No simultaneous choice exists in
any of the five groups.

For arithmetic bounds, at length at most 11 the forward entries
have absolute value at most $2^{11}$ by induction. Endpoints and
primitive coefficients have magnitude at most $2^{12}$ by the
width and inverse bounds. Residues and inverse arguments are at
most 4096. The Euclidean inverse coefficients are bounded by the
modulus (their absolute values grow by the quotient recurrence
up to that modulus), so their intermediate products also fit
32 bits. $T\le2^{42}$, $H\le2^{12}$, $|m|<2^{43}$, $d<2^{28}$,
$|TC-md|<2^{36}$ by the offset bound. Even the product of
$(TC-md)v-wd$ with $H,T$ and the band numerator has magnitude
below $2^{120}$, as do the other scaled terms. The code uses
signed 128-bit arithmetic for these products. The exponent
calculation uses arbitrary-precision integers.

Run `python3 -B test.py` in this directory. This checks [chain.txt](chain.txt)
and all 35 rows of [ten.txt](ten.txt). Changing 8265 to 8428
preserves the period condition but fails at modulus 1. Removing
the $a=109$ row at 1103 leaves a compatible exponent. The tests
require both mutations to be rejected. These checks and §§1–2
prove Theorems 1 and 2.

## 4. A moving slope and an unbounded improvement

**Theorem 3.** Suppose $e\ge11$, $M-e\ge38$ and
$5.5999\le\nu<5.6$. Let $t\ge e+1$, $t\equiv2\pmod3$,
$t\le M-1$, $M-t\ne e$. Set
$$
 \beta=\frac5{14}+\frac5{168\cdot2^t}.
$$
If $\beta\nu>2$, the triple
$(1,\lfloor\beta n\rfloor,n-1-\lfloor\beta n\rfloor)$ is $M$-safe.

This is a paper argument. We perturb A's slope so its orbit changes
from the sevenths to the thirds. Only one phase needs an arithmetic test.

Use §1 with $a=1$, keeping the second label throughout. Here
$5/14<\beta<0.358$. At $k=0$, both other entries exceed $x$
because they are at least $\beta n-x$ and $x\le U$. A tie between
them would require $\theta=(\beta-1/2)\nu H+1/2<0$.

Let $k\ge1$, $f=\{T\beta\}$. Through $k=t$ the unperturbed
fractions are $5/7,3/7,6/7$ at indices $1,2,0\bmod3$ respectively.
Add $5\cdot2^{k-t}/168$. There is no wrap. At $t$ the result is
$11/24$, followed by $11/12,5/6,2/3$ and from there the orbit
alternates between $2/3$ and $1/3$. Hence
$$
 1/3\le f\le11/12,
 \quad f\le 3/7+5/1344=83/192\ \text{or}\ f\ge2/3
 \quad(k\ne t).
$$
The small entry of the two other vessels being at most $x$ would require
$$
 \theta=\beta+(T\beta-m')(\nu H-1/T)+\rho/T
$$
with $m'=m$ or $m+1$ and $|\rho|\le1$, by solving for either
entry in §1. A positive difference gives more than 1 even using
$1/3$ for the difference and $T=2$. A negative difference at
$k\ge4$ gives at most
$0.358-(5.5999-1/16)/12+1/16<0$. At $k=1,2,3$ use
$1-f>1/4,1/2,1/8$ respectively. Each gives a negative upper bound
on substituting $T=2,4,8$ respectively. This excludes all
reversals and ties with $x$.

For the other-pair tie use $m'=m+1/2$, $\rho=0$. Only
$m=\lfloor T\beta\rfloor$ can work since otherwise the difference
has magnitude at least $1/2$. For $f\ge2/3$ the expression is
greater than 1. For $f\le83/192$ we have $k\ge2$ and
$0.358-(13/192)(5.5999-1/4)<0$. At $k=t$ we have
$f-1/2=-1/24$. This excludes $H\ge2$ by the same formula. Thus
$j=M-t\ge1$, $j\ne e$, and
$$
 \theta=5/14-\nu/24+1/(14T)<1/8 .
$$
But $a=1$ gives $W=Tb_0-(m+1/2)(n-J)$ with
$z=v_2(W)=\min(e,j)-1$ since $k\ge e+1$. In particular $z<j$
and $z\le k-2$. From index $z$ onwards in (1) every digit is at
least $2^z\lfloor m/2^z\rfloor\ge T/4$, since $m\ge T/4$.
Therefore $\theta\ge(1-2^z/J)/4\ge1/8$, a contradiction.

**Corollary 4.** For $M\ge49$,
$$
 h(M+1,3)<\frac{28}{5}U-
 \max\{2^{34},\ 699\sqrt U\}.
$$
In fact for any remaining counterexample sum with $\nu\ge5.5999$
we must have, writing $E=2^e$ and $D=5.6U-n$,
$$
 D\ge2^{23}E,\qquad D>0.05833\,U/E.
$$

Indeed by G, Theorems 1 and 2 and the earlier reduction, such a
sum has $e\ge11$ and $M-e\ge38$. G Theorem 22 gives the first
inequality by $5D/E\ge41943040$. If $M\le2e+3$ this already gives
the second. Otherwise the least $t\ge e+1$ congruent to 2 modulo
3 satisfies $t\le e+3$ and $M-t>e$. Theorem 3 forces
$\beta\nu\le2$, hence
$$
 D/U\ge \nu/(12\cdot2^t)\ge 5.5999/(96 E)>0.05833/E.
$$
Multiply the bounds using $2^{23}\cdot0.05833>699^2$.
If $\nu<5.5999$, then $D>10^{-4}U$, already larger than
both claimed savings for $M\ge49$. This also applies at $5U$,
and P and A exclude the upper tail.

## 5. Two more prime bands

**Theorem 5.** Every residual sum in the open band with $q<2^{42}$
has an $M$-safe triple, with no upper bound on $e$.

By G and Theorem 1 the only new bands are $B=2^{M-e}=2^{38},2^{39}$,
and we only need primes in $5B<q<28B/5$. We combine the original
4,381 families of G §§6 and 15 with two supplementary tables,
[b38.txt](b38.txt) and [b39.txt](b39.txt).

A supplementary row $(B,q,a,p,d)$ uses $\alpha=p/d$,
$\beta=\{a\alpha\}=c/d$, and $r=-\lfloor a\alpha\rfloor\bmod a$
with the witness of §1. The parameter checks are
$3\le a\le511$ odd and coprime to $q$, $0<p<d\le2^{22}$,
$0<c\le d/2$. These ranges give positive entries even at
$e=0$. We check (2)–(5) as in Theorem 1 with the exact ratio
$q/B$ and $L_*=11$. No valuation refinement is used.
The direct tests, depth cutoff and suffix arguments apply unchanged
to $a=3,5$. The tail starts at $K=\max(9,v_2(d))\le16$
and has period $P\le10$ equal to the order of 2 modulo the odd part of
$d$, taking 1 for modulus 1. For $K\le k<K+P$, increasing $k$
by $P$ preserves $T\gamma-m$ and $R\bmod a$ at a fixed offset
from $\lfloor T\gamma\rfloor$ because $d\mid T(2^P-1)$
and $C-r_0d$ is divisible by $a$. Since $T\ge512$ on the tail,
(2) again needs a zero lower endpoint. Use the orbit under division
by $2^P$ in (4). All the representative exponents are at most 25.
The same integer bounds hold with $d\le2^{22}$, $|TC-md|<2^{30}$
and numerator and denominator at most $2^{42}$. In particular the
largest scaled term is below $2^{123}$ and $ap<2^{31}$.
The candidate search used inverse segments, fixing the residue
of $b$ and cutting intervals of $\beta$ before trying rational
parameters. None of its floating-point decisions enters the proof.

[verify_bands.py](verify_bands.py) obtains the original exclusion
lists with G's own `--band` procedure on the concatenation of
`chains.txt`, `more.txt`, `last.txt` from G. The independent verifier
[bands.cpp](bands.cpp) uses the new forward calculation for all
supplementary rows and also checks that they cover **exactly** the
primes left over by the original lists. The latter step uses a
packed sieve and simultaneous testing of rows, adapting ideas from
[G's second audit](../grind2/audit-astra2/primes.cpp).
Here are details to specify the finite calculation.

* For each $B$ check $q=5B+1,5B+3,\ldots\le\lfloor(28B-1)/5\rfloor$.
  Split the count of odd numbers into consecutive portions by taking
  floors at the worker boundaries. On each portion use the open
  interval between the even bounds immediately outside the portion.
  Round the lower bound down to a multiple of 128 for the first
  block, filtering out-of-range values on output.
* Each block has $2^{20}$ odd slots. The bit at index $i$ indicates
  $\text{base}+2i+1$. Initialize by periodic copies of coprimality
  to $W=3\cdot5\cdot7\cdot11\cdot13\cdot17$. The table comprises
  $W$ words of 64 bits, repeating every $128W$ in value. Its starting
  word is $(\text{base}/128)\bmod W$. Generate odd primes below
  $2^{21}$ by striking odd multiples from each prime square in
  steps of twice the prime. For each prime above 17 with square
  at most the upper bound of the portion, strike from its first odd
  multiple at or above the rounded start, carrying the next multiple
  across blocks. This is exact since $q<2^{42}$, and all striking
  primes are smaller than the band.
* A row of G on $[L,J]$ is available in bins $L$ through $J-1$,
  with bin number $\lfloor10000q/B\rfloor$. The quotient is not
  integral since $q$ is odd. For each modulus $h$ mark the residues
  $Bb\bmod h$ for the original excluded values $b$. A marked hit
  blocks that row. For the first 64 rows in each bin use one bit
  per row, clearing it at a marked hit, accepting if a surviving
  bit has reached its last modulus. Test the other rows individually
  if necessary. These operations use 64-bit masks and signed 64-bit
  band arithmetic. Even $10000q<2^{56}$, the sieving product
  stays below $2^{43}$, and within-block indices, including a final
  overshoot by one prime, are below $2^{22}$.
* Subtract every surviving prime without a passing original row
  from the set of verified supplementary keys. Require successful
  removal every time, no duplicate keys and no leftover keys.
  As negative controls, increment the first numerator $p$ in each
  supplement and require a collision against (4).

The wheel sieve gives 5,888,826,845 primes at exponent 38, with 519
supplementary keys, and 11,493,185,649 at exponent 39, with 1,020
supplementary keys. Both checks passed. In the second case the count
is for that band alone. Run `python3 -B verify_bands.py` to check
both bands and mutations. For a single band use, for example,
`python3 -B verify_bands.py 39 39 3` to select three workers.

Consequently any exception has $M-e\ge40$ and $e\ge11$.
In particular $h(N,3)=5\cdot2^{N-1}$ through $N=51$.

## 6. Valuation eleven

**Proposition 6.** Suppose $e=11$, $M\ge51$ and $q>2^{42}$ is prime.
If a sum in our band has no $M$-safe triple, it must have
$$
             n=(A/4)U+2048 B,
\qquad (q\bmod2560, M\bmod4,A,B)\in\text{[special.txt](special.txt)}.
$$
There are 39 entries, all with $A=20,21,22$ and $1\le B\le39$.
Sections 6–8 prove the proposition. Our approach extends G §18,
using both signs of the approximation to the initial slope,
a common short-phase inequality and an explicit calculation of the
intersection of the possible long-phase sets.

Let $Q=q\bmod2560$, $\mu=M\bmod4$. The rows of [eleven.txt](eleven.txt)
give $Q,\mu$ followed by pairs $C,h$. Put
$$
 a=512,\qquad c=C/2560,\qquad 5b=4Cq+h,\qquad r=b/q\pmod{512}.
$$
We check $23\le C\le197$, $C$ odd and $C\equiv\pm2\pmod5$,
$|h|<1280$, and $4C+h/Q\bmod2560$ is 5 modulo 10.
The last test gives an odd integral $b$ and determines $r$ by
dividing the representative by 5. All three initial entries
$a,b,n-a-b$ are positive. Track the second vessel $y$ by (1)
with $\gamma=c$ and $\theta_0=-h/2560$.
Now $-1/(2J)\le\theta\le1$ since $0\le X_i\le T$.
For the third vessel $z$ we can use $1-c,1-\theta$ and
$T-1-m$. In the following proof we assume each triple in the row
fails. We need only necessary conditions for its first tie or
a reversal leading to a tie.

### 6.1. Early reversals

When $k<9$, the other two vessels have valuation $k$ by (1).
They cannot tie with $x$. They could tie with each other only if
$v_2(n-x)=k+1$, requiring $k=8$, $j=0$. Here $Tc=C/10$
has distance at least $1/5$ from any half-integer with odd
numerator, while a tie would require
$|(Tc-m-1/2)n|=|(T\theta-m-1/2)x|\le2Tx$. This is impossible.

For a reversal let $s\le l$ be the length through the tie, counting
the reversal itself. We have $l\ge s$ and $l\ge11-k$. Indeed, if
$l<11-k$ then $j\ge2$ and both $x,n$ are multiples of 2048.
The nonvertical equation $ux+vY=wn$ of §1 with $Y=y$ or $z$
requires $2^{11-k}\mid v$. But $0<v<2^{s+1}$ by G §9.1.
For clarity, the last pullback updates the coefficient of $Y$ to
twice itself minus that of $x$. Equality in the width bound for
$v$ needs the coefficients of $x$ and the remaining vessel to
coincide immediately before that update. Starting with three
distinct coefficients, every width-doubling update keeps them distinct.

For $Y\le x$ we have, for $m'=m$ or $m+1$ respectively,
$$
       T\theta=(Tc-m')\nu HT/a+m'+\rho,
\qquad \rho=-y/x\ \text{or}\ z/x .
\tag{8}
$$
In particular $|Tc-m'|H\le 2.5a/5$, since
$|\theta|\le1$, $0\le m'\le T$, $\theta\ge-1/(2J)$ and $|\rho|\le1$.
The distance of $TC$ from a multiple of 2560 is at least $2T$
by reduction modulo 5 after dividing by $T$. For $T\le8$ it
is also at least 23 since $23\le TC\le1576$. Thus
$H\le2.5a^2/23<2^{15}$, so $l\le14$, $j\ge29$.
This gives $s\ge11-k$ by the same width test.

Now $w=0$ would require $vY$ divisible by $2^{9+j}$, impossible.
By (2), $k=8$ would force a zero lower projection endpoint,
hence $w=0$. Otherwise normalization as in §1 gives
$$
 k=11+v_2(w)-v_2(v),\qquad
 2048w\equiv\pm vTr\pmod{512\cdot 2^{v_2(v)}}.                \tag{9}
$$
Indeed $|w|,v\le2^{15}$, so $ux$ is divisible by a strictly higher
power of 2 than $vY$. For the congruence use $Y\equiv\pm Tb\pmod{512}$
and cancel $q$. The plus sign is for the second vessel.

[small.cpp](small.cpp) checks all these reversals independently of
the forward search. Starting with each final tie, use its endpoints
$p,q'$ in units of $1/2$ and its row $f$ with entries $0,1,-1$.
At recursion index $s$ the endpoints have denominator $2^s$ after
$s-1$ inverse steps. An inverse step for a pour doubling label $i$
against $j$ doubles the endpoint denominators. It doubles all
numerators except $i$, adding the old numerator at $i$ also to
the doubled one at $j$. Update $f_i\gets 2 f_i-f_j$.
Use all six steps, and at every index try a final inverse step
forcing the indicated reversal. In label order $x,Y,\text{other}$
the two projected numerators for this last step are $2p_0+p_1$
and $2q'_0+q'_1$. The unreduced row is
$$
 (u,v,w)=(f_0-f_2,2f_1-f_0-f_2,-f_2).
$$
Skip vertical lines. Through $s=9$ also save every reduced dyadic
ratio $0<-u/v<1$ for $w=0$, with its length. These will be used
in the next section. For the present test recurse through $s=14$,
pruning further recursion at $s\ge9$ if both first numerators
exceed $a/5$, since they cannot decrease. Test (2) at the
favourable band endpoints, (9), and (3) for both labels and
all $0\le m<T$. The index $k$ can be computed before reducing
the row as the valuation difference is unchanged. In (3) allow
$T\theta$ in $[-2^{-20},T+2^{-20}]$ for either label,
since $T/(2J)$ is smaller than $2^{-20}$. Explicitly, with
$C'=C$ or $2560-C$, $R=TH/a$ integral, the right side multiplied
by $12800v$ is
$$
   12800(mv+u)+5\nu R\big((C'T-2560m)v-2560w\big).
$$
Use both $5\nu=25,28$ and keep overlaps.
No listed $(C,r)$ permits a reversal in this test.

### 6.2. The remaining events

Now $k\ge9$, $t=T/a$ is integral. Use (8) also for direct ties,
adding $m'=m+1/2$, $\rho=0$ for $y=z$. Put
$$
 m_2=2m',\qquad d=2Ct-5m_2=10(Tc-m').
$$
As $5\nmid Ct$ we have $d\ne0$. Rewriting (8),
$$
 \theta=c+\frac d{10}(\nu H/a-1/T)+\rho/T.
$$
Since $|\theta-c|\le1$, $\nu H-a/T>4H$, this implies
$|d|H<10a(1+1/T)/4<1536$. Thus $l\le10$,
or $l\le9$ for integral $m'$ because $d$ is then even.

At a reversal we have $w=0$ by (2), as $T\ge512$.
The other two entries are multiples of $a$ by (1). Thus $J\rho$
is integral, and $|\rho|$ must be among the dyadic ratios computed
above at lengths at most $l$. In particular its denominator divides
$2^{l+1}$. Use $|\rho|=1$ for direct ties with $x$. Substitution gives
$$
 W=tb-2m_2 q+J(m'+\rho),\qquad
 10W=2th+J(5m_2+10\rho+d t H\nu).                            \tag{10}
$$
In particular $Jm'$ must be integral.

## 7. A common short-phase test

For $9\le k\le21$ use [checksmall.py](checksmall.py).
We give the complete test since the sign at the band endpoint matters.
Try all $0\le m_2\le2T$ with $|d|H\le1536$. For even $m_2$
use each of $m=m'-1$ with $0<\rho\le1$, $m=m'$ with
$-1\le\rho<0$, subject to $0\le m<T$. At $l=0$ take exactly
$\rho=1,-1$ respectively. For odd $m_2$ use $m=\lfloor m'\rfloor$
and $\rho=0$. Put
$$
 J_*=2^{51-k-l},\qquad P=\gcd(T,tr-2m_2).
$$
If $J_*\le2PH$ replace $P$ by $T$. Otherwise if $P<T$, (10)
gives $v_2(W)=\log_2 P$, because $J(m'+\rho)$ is a multiple of
$J/(2H)$ and $b\equiv rq\pmod a$. Thus (1) forces the digits
from index $\log_2 P$ on into $[L,L+P]$,
$L=P\lfloor m/P\rfloor$, as in §2.

For $d>0$ put $V=T$, $E=L+P$. For $d<0$ put $V=0$, $E=L$.
Then $W$ is bounded above or below, respectively, by
$$
       JE+b_* ,\qquad b_*=(P-1)V-PE.
$$
For $P=T$ this is simply $0\le W\le (J-1)T$.
Let $\sigma=\operatorname{sign}(d)$, $\delta=q-5\cdot2^{M-11}>0$.
Take $\rho_*$ minimizing $\sigma\rho$ in the closure of the allowed
interval. By (10) we need
$$
 D J+4|d|\delta+\sigma(2th-10 b_*)\le0,\qquad
 D=\sigma(5m_2+10\rho_*+5dtH-10E).
$$
Here $JtH(\nu-5)=4\delta$. The checker verifies $D\ge0$ and for
$D>0$ checks $DJ_*>10\sigma b_*+2560t$. For $D=0$ it checks
$l=0$ and keeps the cap
$\lfloor\sigma(10 b_*-2th)/(4|d|)\rfloor$ for $\delta$.
The code checks $T\le1024$ at these events and that every cap
is below 2560. Since $\delta\equiv Q\pmod{2560}$, the only possible
displacement is then $\delta=Q$, requiring at least one cap to
permit that value.

For $k\ge22$, $j\ge14$ no enumeration is needed. Now
$t\ge2^{13}$, $v_2(m_2)=v_2(d)\le10-l$ and
$J(m'+\rho)$ is divisible by $2^{13-l}$. Thus
$v_2(W)=s=1+v_2(d)\le11-l$. As in §2 the last digits lie
in a length-$2^s$ interval containing $m'$. By (1)
$$
 |T\theta-m'|\le 2^s+1.5T2^s/J.
$$
But (8) gives $|T\theta-m'|> tH 2^{s-2}-1$, larger even at
$J=2^{14}$ since $T=512t$. This proves the exclusion.

## 8. Long phases with few doublings

We are left with $j\le13$, $k\ge22$. The independent calculation is in
[ranks.cpp](ranks.cpp). For each $j,l,C,\mu$ use
$$
 M_*=51+((\mu-51)\bmod 4),\quad k_*=M_*-j-l\ge28,\quad T_*=2^{k_*}.
$$
We have $T=T_*16^v$ for some $v\ge0$. For each nonzero signed
$d$ with $|d|H\le1536$ take $m_2=(2Ct-d)/5$.
Increasing $v$ preserves integrality and parity, since $Tc$ changes
by a multiple of $2^{k_*-9}$. Use the same event types as in §6.2,
with all the ratios from that section and the integrality tests there.
For $\rho>0$ use $m=m_2/2-1$, otherwise $m=\lfloor m_2/2\rfloor$.
Write $m_*$ for this value at $T_*$. We have
$|m-Tc|<156$ and $v_2(m_2)=v_2(d)$.

Set $P=\min(13,10+v_2(d))$ and $S=2^{22}$. From (10),
$$
 W\equiv -2m_2Q+J(m'+\rho)\pmod{2^P}.                       \tag{11}
$$
Here $2^P\mid t$, and changing $Q$ to $q$ adds a multiple of
$2^{10+v_2(m_2)}$ to the right side. All residues can be evaluated
at $T_*$. The real equation from (10) is
$$
 Z\nu=-2S(C+h)+\sum_{i<j}2^i S(10a X_i/T-2C)
                +S a J(d-10\rho)/T,\qquad Z=S d JH.          \tag{12}
$$

### 8.1. Ranks and pruning

Use nondecreasing ranks in (1). A digit of weight one is
represented by $(y,w,E,b)$ meaning that its contribution to (12)
is within $E$ of $y+Sw/T$, and $X_i\equiv b\pmod{2^P}$.
Let $R=\min(22,k_*-P)$.

* At ranks $r<R$, $X_i/T$ is one of the two endpoints
  $2^{-r}(\lfloor2^r c\rfloor+\epsilon)$. Indeed replacing
  $c$ by $m/T$ changes the argument of the floor by less than
  $156/2^{k_*-r}$. For $r\ge9$ this is less than $1/5$, and
  $2^r c$ is at least $1/5$ from an integer. For $r<9$ it is
  less than $1/2560$, again sufficient. Use the contribution as
  $y$, with $w=E=b=0$.
* For $R\le r\le k-P$ use a single rank with $y=w=b=0$ and
  $E=10a S/2^R+\lceil156\cdot10a S/T_*\rceil$.
  This follows by distance from $m/T$. The residue is zero
  because $2^P\mid 2^{k-r}$.
* For $f=k-r=P-1,\ldots,0$ use both endpoints
  $X_*=2^f(\lfloor m_*/2^f\rfloor+\epsilon)$.
  Take $y=E=0$, $w=10aX_*-2CT_*$ and $b=X_*\bmod2^P$.
  The change of $X_*$ to $X_i$ is precisely $Tc-T_*c$, so the
  offset and residue are valid for every $T$.

Starting with $y=-2S(C+h)$, $w=aJ(d-10\rho)$, $E=0$,
add digit triples multiplied by their weights. Start the required
residue at (11) and subtract the weighted digit residues modulo $2^P$.
If a digit has the same four entries at adjacent ranks, skip the
later copy when the earlier one is allowed. It permits every
continuation of the later copy. A run of equal copies is handled
by its first allowed member. The compressed middle rank allows
repetitions.

The following tests can shorten this recursion.

1. At weight $u=2^i$ the required residue must be divisible by $u$.
   If it is nonzero with valuation $s<j$, some remaining index
   $i'\le s$ must have $i'+k-r_{i'}\le s$. Thus from index $s$
   onwards $|X_i-Tc|\le 2^s/u+156$ by nesting. Bound the remaining
   sum using weight $2^s-u$ with $X_i/T\in[0,1]$, and weight
   $J-2^s$ with absolute unit contribution at most
   $\lceil10aS(2^s/u+156)/T_*\rceil$. Reject disjointness from
   the interval with endpoints $5Z,28Z/5$. Enclose the accumulated
   $Sw/T$ by using both $0$ and $1/T_*$ and rounding outwards.
2. Before any choice of $h,Q$, different valuations of $2m_2$ and
   $J(m'+\rho)$ already force $s$ equal to the smaller one if
   this is below $j$ (it is then below $P$). Put $u_0=2^s$ in
   this case and $u_0=J$ otherwise. The corresponding root test is
   $$
     5|d|HJ\le 10a u_0+2560+2C+
      \left\lceil\frac{10a J(8192+156)+aJ(|d|+10)}{T_*}\right\rceil.
   $$
   This follows by absolute values in (12) after dividing by $S$.
3. For each allowed lower rank take the smallest lower and largest
   upper bounds of the digits at that rank or above, again using
   both endpoints of $1/T$ and rounding outwards. For a given rank
   the two entries are ordered by contribution, including at the
   limit. Bound the entire remaining weight $J-u$ with these
   endpoints. Disjointness from the target interval excludes this
   and every higher lower rank.

### 8.2. Intersecting the outcomes

At weight $J$ require zero remaining residue. Negate $y,Z,w,d$
together if $Z<0$. Each leaf gives
$$
    |n-\lambda U-b|\le EU/Z,\qquad
    \lambda=y/Z,\quad b=w/d.
$$
Indeed $U=TJH$. Use $U_0=2^{51}$. Enclose $U_0\nu$ by taking
$U_0(y\pm E)/Z$ and adding the interval joining $0,b$, rounding
parts outwards to integers. The code first compares the unrounded
bounds with the band and may drop disjoint intervals.

At $E=0$ the formula is exact. If $\lambda\le5$ require
$(\lambda-5)U_0+b\ge2048$. If $\lambda\ge28/5$ require
$(\lambda-28/5)U_0+b<0$. For integrality the odd parts of the
reduced denominators of $\lambda,b$ must agree, since $U$ is a
power of two and the fractions $\lambda U,b$ add to an integer.
An integral intercept forces dyadic slope and if $U_0\lambda$
is integral, so is $b$. Putting $V=w(Z/d)$ we also need
$$
 V-2048QZ\equiv0\pmod{2^{\min(51+v_2(y),20+v_2(Z))}},
 \qquad V+y2^\mu-2048QZ\equiv0\pmod5 .
$$
These follow from $Zn=yU+V$ and $n\equiv2048Q\pmod{5\cdot2^{20}}$.

For each $Q,\mu$ assume that the listed exception, if any, does
not hold. Remove every exact formula identical to that exception.
For each choice take the union of the remaining intervals with
their exact equations when available. Include also the short-phase
formula $n=5U+2048Q$ when required by §7 and not removed.
Starting with the band rounded outwards, intersect successively
with these unions. Drop pairs with disjoint intervals or parallel
distinct exact equations. Otherwise intersect the closed intervals
and keep one of the attached equations if there is any. This is an
outer bound even if two distinct slopes cross in the range. An
empty result proves the group. No separation assumption on the
slopes is used.

### 8.3. Reproduction and bounds

Run `python3 -B verify_powers.py 11`. This checks the complete set of
4,096 groups, with 19,305 choices using 69 distinct pairs $(C,r)$.
Every group has empty final intersection after removing the indicated
exceptions. Omitting the exception for $(Q,\mu)=(1,0)$ is required
to leave a nonempty intersection. The candidate search used forward
words, a two-vessel ratio recursion and a floating-point intersection
heuristic. The verification uses inverse words and the integer tests
above.

For the early calculation the row entries and endpoint numerators
are bounded by $2^{15}$, $R\le2^{12}$ and $T\le128$ in the line
test. The row update and the dyadic-ratio sign test through length 9
fit signed 32 bits. In the real test even
$28 R((C'T-2560m)v-2560w)$ has magnitude below $2^{52}$.
The comparison using $2^{20}$ uses signed 128 bits. The short tests
use arbitrary-precision integers.

For the long calculation $T_*JH\le2^{54}$, $J\le8192$,
$2^P\le8192$, $m_2<2T_*$ and $|d|H\le1536$.
The product with $Q$ in (11) uses the low $P$ bits of $m_2$.
The late digit offsets have magnitude at most $10a(4096+156)$,
so the accumulated $|w|<2^{39}$. We have $|Z|<2^{46}$,
$|y|<2^{49}$ and $E/Z<1$ for positive $Z$ by $R\ge15$ and
$T_*\ge2^{28}$. Even the pruning cost per unit before division
by $T_*$ is at most $10aS(8192+156)<2^{48}$. Products with
$U_0$ or $S$ in the offset comparison, and cross products for the
affine and residue tests, use signed 128 bits. These products
are below $2^{116}$. After the first band comparison the rounded
endpoints have magnitude below $10U_0$. Thus the other calculations
fit signed 64 bits. This completes the proof of Proposition 6.

## 9. Eliminating the 39 affine families

**Theorem 7.** Every residual sum in the band with $e=11$ has
an $M$-safe triple.

By Theorems 1 and 5 and G it remains to work under the hypotheses
of Proposition 6. Consider its 39 formulas. We can forget the
restriction on $Q$ for this step. Put $F=2048B$, so that
$n=(A/4)U+F$ with $A=20,21,22$ and $1\le B\le39$.
The second step uses [affine.txt](affine.txt). A row specifies
a choice of the parameters of §1. In either type the odd $a$
is coprime to $n$ since $3\le a\le511$ and $q$ is a larger
prime. Both other entries are positive by $M\ge51$ and the bounds
on denominators. These rows need no alignment of the initial
triple with the ones in Proposition 6.

### 9.1. Periodic rows

A row $(A,a,p,d,0)$, $A>0$, applies to that value of $A$.
Use the same parameters as for the supplementary rows in §5,
with the same bounds except that $v_2(d)\le20$ and we take the
tail start to be 20. The period is again at most 10.
Use the band
$$
       \frac{2500A}{10000}<\nu\le\frac{2500A+1}{10000}
$$
since $0<F\le2048\cdot39$ and $M\ge51$. Use the strict lower
comparison for projection (2). Include every unit residue forbidden
by (4), since $q$ exceeds all the moduli. Use the orbit of each
residue for tail representatives as in §5. The depth limit is 11,
with both unrefined tests required to fail at the extra depth 12
as in §3.

For $0\le k\le19$, $l\le11$ use the following refinement
of the test for an **individual line**, including either direct tie.
Writing $j_*=51-k-l$, the equation gives
$$
   avW=vTb_0-(vm+w)n+(vm+u)x.
$$
If $vm+w\ne0$, let $t=11+v_2(vm+w)$, $s=t-v_2(v)$.
When $t<j_*$ and $s<k$ it follows that $v_2(W)=s$.
If $s<0$ the line is impossible. Otherwise use (6) with
$z_2=s$ and $J=2^{j_*}$ in the error. The initial
small-vessel interval test that precedes the individual reversal
lines uses the full $[0,T]$. The actual $v$ matters for the
refinement. As before, failures of a row imply the disjunction
of its recorded residue matches.

### 9.2. Nonperiodic rows

A row $(0,a,r,c,p)$ is used only for $A=20$, $M\ge65536$,
and only if $a\nmid cB$. Take $7\le a\le511$, $d=a2^p$,
$0\le p\le19$ as for Theorem 2. The argument of §§1–3
applies with the following explicit changes.

* In the divisibility test $z_2$ is now $11+v_2(m)$ or 10
  respectively. For $k\ge43$, $j\ge100$, the integer case has
  $z_2\le27$ and $|D|\ge1/a$. The contradiction is
  $$
   5/511^2>(2^{27}+1)2^{-43}+2^{27-100}.
  $$
  For a pair tie use $5/(2\cdot511^2)$ and $z_2=10$.
* For $j<100$, $k\ge43$ we have $k\ge65536-99-37$.
  The rank gap proof after (7) still gives an error strictly below
  $2^{-R_*-60}$, using $R_*\le19800$ and $F<2^{17}$.
  The odd-denominator obstruction holds for either label because
  $a\nmid cB$.
* In the remaining phases $j\ge65536-42-37$. Thus the same
  rounding at 5 and the strict lower projection test apply.
  In particular, the error in (6) and the change from
  $F/U$ combined are below $2^{-100}$. The extra-depth exclusion
  extends to larger $l$ as in §3.

This proves the applicability of these rows with the new lower
bound on $M$. The two types together let the late-phase argument
operate only where it is needed.

### 9.3. Verification

[affine.cpp](affine.cpp) uses the forward calculations of
[check.cpp](check.cpp). The search used inverse words and
a sweep of intervals in the slope variable, sometimes looking
directly for slopes for an exponent compatible with all the rows
found so far. Only the resulting rational parameters enter the proof.
The bounds of §3 cover the nonperiodic cases. For the periodic
cases the representatives have $k\le29$, $|TC-md|<2^{30}$,
$H\le4096$, $v,|u|,|w|\le4096$. At a refined comparison,
$T H 2^{j_*}=2^{51}$, so multiplying by $2^{j_*}$ adds no
overflow risk. For instance
$|((TC-md)v-wd)HT\cdot 56000\cdot2^{j_*}|<2^{111}$.
The refinement error after scaling is at most
$T2^s v\cdot10000ad<2^{96}$. Products use signed 128 bits.

[verify_affine.py](verify_affine.py) takes $M=\mu+4t$. Each
forbidden value modulo odd $h$ is tested on the orbit
$$
     A/4+2048 B\,2^{-\mu}16^{-t}\pmod h.
$$
The positive and negative powers here denote modular arithmetic.
Multiplication by $16^{-1}$ on the displaced value is invertible,
so the first repetition closes a cycle and each matching point gives
one residue of $t$ modulo the cycle length. For each odd
$3\le h<1000$, a zero of the orbit is impossible, for it would force
$h\mid q$. This gives negative conditions. For each row the union
of its matches is a positive condition necessary for failure.
In particular a row with a collision at modulus 1 offers no proof
and the verifier rejects such rows.

The following two checks both start with the divisor exclusions.

* For $0\le t<2^{14}$ only periodic rows are used. A bit at
  index $i$ tests $t=i$. For a modulus $p$ the geometric sum
  $\sum_{j=0}^{\lceil 2^{14}/p\rceil-1}2^{jp}$, shifted for
  the required residue, tests the progression. Remove the negative
  progressions and intersect with each positive union. Require
  no surviving bit.
* For $t\ge2^{14}$ both kinds are available. Use the same bit
  test first on the 630 classes of $t$. For the negative conditions
  remove only those with period dividing 630. For each positive
  option replace its period by its gcd with 630, which is exactly
  the compatibility test. For each surviving $t=x\bmod630$,
  substitute $t=x+630v$ into all conditions, keeping every lift,
  including those of negative conditions. A congruence
  $t=r\bmod p$ after substitution $t=x+mv$ is incompatible if
  $g=\gcd(m,p)\nmid r-x$, and otherwise gives
  $v=(r-x)/g\cdot(m/g)^{-1}\bmod(p/g)$.
  A positive row containing a period-one option can be dropped.
  A subset of another row implies that row. Branch on all options
  of a remaining row, applying the same substitutions recursively.
  A forced negative condition or an empty positive row closes
  a branch. The verifier requires all branches to close.
  This calculation may include small $t$ as well, since it
  proves incompatibility of necessary conditions for the large ones.

For reproduction run `python3 -B verify_affine.py 11`. The 1,164 rows
comprise 686 nonperiodic rows and 469, 8 and 1 periodic rows for
$A=20,21,22$ respectively. All the intersections are empty.
The verifier must reject the bad slope $(0,7,0,1,19)$ and detect
a surviving bounded exponent when the periodic rows at 5 are
removed. Thus none of the exceptions in Proposition 6 remains.
This proves Theorem 7.

**Corollary 8.** The equality $h(N,3)=5\cdot2^{N-1}$ holds for
$1\le N\le52$. For $M=N-1\ge49$,
$$
    h(M+1,3)<\frac{28}5 U-\max\{2^{36},699\sqrt U\}.
$$

Indeed by G, Theorems 1, 2, 5 and 7 any remaining exception
has $e\ge12$ and $M-e\ge40$, hence $M\ge52$. Use Corollary 4 for the square-root
term. For the constant, when $\nu<5.5999$ we have $D>10^{-4}U$
and this exceeds $2^{36}$ at $M\ge52$. Otherwise at $e\ge13$
use $D\ge2^{23}2^e\ge2^{36}$. At $e=12$ the least transition
time in Corollary 4 is $t=14$. Thus
$$
            D\ge5.5999\cdot 2^{52}/(12\cdot 2^{14})>2^{36}.
$$
At $49\le M<52$ the exact value just proved suffices.

## 10. A power saving uniform in the valuation

**Theorem 9.** Among the integers $5U<n<5.6U$ the number for
which there is no $M$-safe triple is
$$
                       O(U^{0.689}).
$$
More precisely, let $e\ge12$, $f=e-2$, $a=2^f$, $M\ge3e+18$.
There is a single rule for a triple of sum $n=2^e q$, $q$ odd, which
fails on at most
$$
           2^{0.413M+0.886 f+o(M)}
$$
values of $q$ in this band. The small error in the exponent is uniform in $e$.
The rule and this estimate do not require primality. We use the
earlier results for small valuations in passing to the first assertion.

Take $C=r=7$, $c=7/(5a)$ and choose $b$ nearest to $cn$ subject
to $b\equiv7q\pmod a$. Thus
$$
 5b=28q+h,\qquad h\equiv7q\pmod{5a},\qquad |h|<5a/2.
$$
There is no ambiguity since $h$ is odd. Take $(a,b,n-a-b)$,
positive by the size of $n$. We use (1) and (8) as in §6 with
$\theta_0=-h/(5a)$, $-1/(2J)\le\theta\le1$. Write $X=x/n$.
Again any vertical pullback is impossible since $q>1$ is odd.

### 10.1. Excluding all early reversals

Let $k<f$. The two other entries have valuation $k$, since $b$ is
odd. This excludes direct ties except possibly $y=z$ with
$j=0,k=f-1$ as in §6.1. That exception would require
$|Tc-m-1/2|\le2Ta/n$ even though $Tc=7/10$ and $2Ta/n<1/5$.

At a reversal leading to a tie in $s\le l$ steps the width proof
of §6.1 gives $v<2^{s+1}$ and $l\ge e-k$. Indeed if $l<e-k$
then $j\ge2$ and the line forces $2^{e-k}\mid v$. Hence
$$
 X=\frac{a}{\nu TH}\le\frac1{4\nu}<\frac1{20}.
$$
We have $Tc\le7/10$ and
$0<y/n=Tc-m(1-X)-T\theta X\le7/10-m(1-X)+Ta/(2n)$.
Thus $m=0$ and $z>x$, so the reversal doubles $y$. Now
$Tc\le(T+1)X$, giving
$$
 TH\le (1+1/T)\frac{5a^2}{7\nu}<a^2,\qquad j>M-2f.
$$

Put $g=f-k$, $b_1=l-(e-k)\ge0$, so $X=1/(4\nu 2^{b_1})$.
Use the primitive line $ux+vy=wn$ of §1. The valuation of
$vy$ is at most $l+1+k\le2f+1$, strictly below that of $x$.
Thus $w\ne0$, and with $z_1=v_2(w)$,
$$
  v=2^{g+2+z_1}v_o,\quad v_o\text{ odd},\quad
          0<v_o<2^{b_1+1-z_1}.
$$
Put $D=7T/a-4w/v$. From the line and (1),
$$
 W=Dq+T(b-7q)/a+uJ/v.
$$
Suppose $D\ne0$. The integer
$$
             2^{g+z_1} v_oD=7\cdot2^{z_1}v_o-w
$$
has magnitude less than $J/4$. Indeed
$|w|\le X(|u|+v)\le X2^{l+2}=2^{g+2}/\nu<2^g$,
$b_1<f$ and $j>f+24$. Thus
$v_2(v_oD)<j-g-2-z_1$, the latter being a lower bound
for the valuation of $v_o uJ/v$. Since $q$ is odd and $W$
is integral, the identity for $W$ shows that $v_oD$ has
nonnegative valuation and is therefore an integer.
Put $s_1=\min(k,v_2(v_oD))$. If $s_1<k$ the same identity
gives $v_2(W)=s_1$.
By nesting as in (6), using $m=0$, we have
$$
 -T/(2J)\le T\theta\le 2^{s_1}(1+T/J).
$$
This holds also at $s_1=k$ by the trivial upper bound.
But $D=X(5T\theta+y/x-4u/v)$, and $|u|\le2^{l+1}$.
It follows that
$$
 |v_oD|\le
 \frac{v_o(5\cdot2^{s_1}(1+T/J)+1)+4\cdot2^{b_1+1-z_1}}
      {4\nu2^{b_1}}
 <\frac{2^{s_1}(1+T/J)+1}{2}.
$$
For $s_1\ge1$ the result is strictly below $2^{s_1}$, impossible.
For $s_1=0$, it forces $|v_oD|=1$, whence
$7v_o\le 2^g+|w|/2^{z_1}<2^{g+1}$ and $v_oT/J<1$.
Returning to the first bound with $v_o\le2^{b_1+1}-1$ now
gives $|v_oD|<1$, again impossible.

If $D=0$, then $w/v=7/2^{g+2}$. The odd part of $v$ divides
$w$, hence $ux$ and $u$, so primitivity gives $v=2^{g+2}$,
$w=7$. We need a lower bound on the projected length of the
pulled-back tie segment. In coordinates $(x/n,y/n)$ each pour
has affine linear part of determinant of absolute value 2.
Write $B$ for the linear part of the full $s$-step word, and
$F$ for the gradient row of the final difference of the tied
coordinates in the unit simplex. The final tie segment has
endpoint difference $(-F_2,F_1)/2$ up to sign, directly for
each of the three ties. Applying $B^{-1}$, its first component
has magnitude $|(FB)_2|/2^{s+1}$ by the two-by-two inverse
formula. The numerator is at least $v$ because $FB$ is the
unreduced row. At the larger projected endpoint $X'$ we therefore
have $X'\ge v/2^{s+1}$ and $uX'\le w$ by nonnegativity. Hence
$$
             u\le7\cdot2^{s+1}/v\le14\cdot2^{b_1}.
$$
On the other hand $y/x=Tc/X-T\theta$ and $w/v=5Tc/4$
give $u=vT\theta+vTc/(4X)\ge-vT/(2J)+(28/5)\nu2^{b_1}$.
This exceeds $14\cdot2^{b_1}$. Thus no early event is possible.

### 10.2. The short phases

From now on $k\ge f$. Use §6.2 with $t=T/a$ and
$d=14t-5m_2\ne0$. The bounds there give $|d|H\le3a$ and
$l\le f+1$. Equations (8), (10) hold, $Jm'$ and $J\rho$
are integers, and $2H\rho$ is integral by the width bound and
$w=0$ at any reversal. Indeed both other entries are divisible
by $a$ and $J$ is a power of two.

Put $s=1+v_2(d)\le f+2-l$. First take $t<16$ or
$t\le2^s$. In these cases $tH\le16a$, $k+l\le2f+4$,
so $j\ge f+20$. Put
$$
 P=\gcd(T,7t-2m_2),\quad L=P\lfloor m/P\rfloor.
$$
If $P<T$ then $P\le4|d|$. Indeed when $t\le2^s$ use
$0<|7t-2m_2|=|7t+2d|/5\le16|d|/5$. Otherwise $P=2^s$
since $v_2(7t+2d)=s$. In particular $J/(2H)>P$, and (10)
gives $v_2(W)=\log_2 P$. By (1) and nesting, $T\theta$ lies
within $1.5TP/J<t|d|/10000$ of $[L,L+P]$. If $P=T$, use
$-T/(2J)\le T\theta\le T$, with the same tolerance. The
unexpanded interval contains $m'$ in both cases.

Compare with (8) at $\nu=5$, namely
$$
     A=m'+\rho+dtH/2,\qquad m'=7t/5-d/10.
$$
For positive $d$ the required value of $T\theta$ exceeds $A$,
and for negative $d$ it is below $A$. We give details showing
a margin of at least $t/16$ beyond the respective endpoint
except for three equalities. This suffices when $|d|\le100$.
When $|d|>100$ the margin is at least $t|d|/20$ by the same
estimates below. For negative $d$ use $t/2-0.1\ge0.4t$, and
for positive $d$ use $t\ge8$ since $d\le14t$.
In using the residue of $d$ modulo
5 below, recall $d\equiv14t\pmod5$ and the powers of two have
successive residues $1,2,4,3$.

* If $d\le-4$, then $A\le1.4t+1+|d|(0.1-t/2)$.
  At $t\ge4$ this is at most $-0.6t+1.4$. At $t=2$
  we have $d\le-7$, and at $t=1$ we have $d\le-6$.
  For $t=1,d=-6$ use $P=1$, $m'=2$ and $L\ge1$.
  For $t=1,d\le-11$ the bound is already below $-1/16$.
* If $d=-3$, $\rho=0$ and $t\ge8$, so
  $A\le-0.1t+0.3\le-t/16$.
  If $d=-1$ and $t\ge16$ then $P=2$, $\rho=0$ and
  $A\le m'-t/2$. If $d=-2$ and $t\ge32$ then $P=4$
  and $A\le m'+1-t$.
* For $d\ge4$, $P\le(7t+2d)/5$ and
  $A\ge m'+dt/2-1$. The gap above $L+P$ is at least
  $d(t/2-2/5)-1-7t/5$. This suffices at $t\ge8$,
  at $t=4$ with $d\ge6$ and at $t=2$ with $d\ge8$.
  At $t=1$, $P=1$ and $d\ge9$ suffices directly.
* If $d=1$, $t=4$ or $t\ge64$, $P=2$ and $\rho=0$.
  At $t=4$ use that $m'$ is a strict half-integer so that
  $L+P\le m'+1.5$. If $d=2$, $t\ge8$, $P=4$ and
  $A\ge m'+t-1$. If $d=3$, $t=2$ or $t\ge32$. At
  $t=2$ we have $P=4$, $m'=2.5$ and $A\ge5.5$.
  At $t\ge32$ we have $P=2$ and $A\ge m'+3t/2$.

For the three remaining $(t,d)$, the values for $H=1$ at
the closest endpoint are as follows.
$$
\begin{array}{c|r|r|r|r|r|r}
 t&d&m'&\rho&P&E& b_*\\\hline
 1&4&1&-1&1&2&-2\\
 1&-1&3/2&0&1&1&-1\\
 2&-2&3&1&2&2&-4
\end{array}
$$
Here $E,b_*$ are from §7. For $H=1$ only direct ties are
allowed, and the opposite sign when available misses by at
least one. For $H\ge2$ even allowing $|\rho|\le1$ at
integral $m'$ gives the claimed margin by substitution.
In the table $A=E$, so by (10) and the exact bound on $W$
from §7 we need
$$
 0<\delta=q-5\cdot 2^{M-e}\le
 \max\{(-10-h)/8,(5+h)/2,(10+h)/2\}.
$$
This leaves $O(a)$ possible sums.

Now $t\ge16$, $t>2^s$. If $j\ge f+4$ the large-phase
argument of §7 works. Indeed $v_2(m_2)=v_2(d)$, so
$v_2(W)=s$ by (10), as $J/(2H)$ has higher valuation.
Thus $|T\theta-m'|\le2^s+1.5T2^s/J$, whereas (8) gives
$|T\theta-m'|>tH2^{s-2}-1$. This is impossible since
$J\ge16a$ and $t\ge16$.

### 10.3. Counting distinct weighted sums

We give the counting lemma separately. It applies to any fixed
$0\le m<T$ in (1). At rank $r$ there are two choices of digit,
the endpoints of the interval of length $T/2^r$ determined by
the floor there. The intervals are nested. For every digit list
use the least available rank for each successive digit, starting
with lower bound zero and thereafter using the preceding rank
as lower bound. This can only lower the ranks and preserves
the digits. An increment of zero has at most two choices, and
each strictly positive increment at most one, since only the
midpoint is new.

For purposes of counting **sums** we can apply a further
reduction. Among all digit lists giving the same sum at fixed
$m$, take one minimizing the sum of the ranks. These ranks
are necessarily least for their digits. Suppose a positive
increment $d$ follows a run of $c\ge1$ digits at one rank,
and write $L,L+P$ for that rank's endpoints. The new digit
belongs to $[L,L+P]$ on the grid of step $P/2^d$ from $L$.
If $d\le c$, the sum of the $c+1$ digits with weights
$1,2,\ldots,2^c$, after subtracting $L$ from each digit
and dividing by $P$, is an integer between 0 and $2^{c+1}-1$.
Its binary expansion gives the very same weighted sum using
only the old endpoints. This lowers the last rank, preserves
the ordering with all other ranks, and is impossible by
minimality. Hence $d\ge c+1$. This reduction concerns only the
algebraic representation of $W$. It need not preserve the
order tests for a feasible path. All subsequent uses of the
new lists depend just on (1), the fixed $m$ and the value of
$W$.

Consider any block of $b$ digits starting from a fixed rank,
whose total rank increment is $D$, with $b+D\le M$. The rule
just proved also holds inside any block, including a shortened
first run. The logarithm to base two of the number of distinct
weighted sums on such a block, with weights $1,2,4,\dots$,
is bounded by
$$
        1.826b+0.413 D+o(M),                                      \tag{13}
$$
uniformly in all parameters. We may also use the bound
$$
        2.427 b+0.287 D+O(1).                                  \tag{14}
$$
Here are the details of (14). Without the reduction the
generating function for one increment is bounded coefficientwise
by $G(z)=2+z/(1-z)$. With the reduction, after the first digit
group each string of $r$ zero increments with the positive
increment immediately following it. The latter must be at least
$r+2$. Thus with weight $z^d$ for an increment $d$, the
group's total weight is at most $2^r z^{r+2}/(1-z)$. A final
string of $r$ zeros alone has weight at most $2^r$.
At $z=41/50$ put
$$
       V=2z+z^2/(1-z)=2419/450>2 .
$$
The sum over $r\ge0$ of $2^r z^{r+2}V^{-r-1}/(1-z)$ is 1.
So the weight of sequences of whole groups of total length
$n$ is at most $V^n$ by induction on $n$, starting at 1 for
the empty sequence. The final string costs a constant factor
$1/(1-2/V)$ after this normalization. Allow $G(z)$ for the
first digit, with an extra factor 2 if its starting rank was
reset. It follows that the count is $O(V^b z^{-D})$.
Use $V^{1000}<2^{2427}$ and $(50/41)^{1000}<2^{287}$.

To prove (13), write $r_i$ for the rank after digit $i$ of
this block, $1\le i\le b$, $r_0$ for the starting rank.
Record points
$$
           (t_i,u_i)=(i+r_i-r_0,i-r_i+r_0),\qquad 0\le i\le b.
$$
The horizontal span is $b+D$ and the absolute slopes of all
chords are at most 1. Fix $0<\epsilon<1$. Call an interval of
indices regular if all its points are within vertical distance
$\epsilon$ times its horizontal span of the chord joining its
endpoints. A one-digit interval is regular.

Suppose first the block is regular. Write $u_-,u_+$ for the
extremes of its $u_i$. Each $2^{i-1}X_i$ (using one-based
indices here) is a multiple of $2^{k-1-r_0+u_-}$ and differs
from $2^{i-1}m$ by at most $2^{k-1-r_0+u_+}$. Thus the count
of sums is at most $1+2b\,2^{u_+-u_-}$. By regularity,
$u_+-u_-\le |b-D|+2\epsilon(b+D)$. Combining with (14)
proves the bound on this block with error
$2\epsilon(b+D)+\log_2(2b+1)+O(1)$ since
$$
 \min\{|b-D|,2.427b+0.287D\}\le 1.826b+0.413D .
$$
Indeed the first term works through $D\le4.8b$ and the
second thereafter. The extrema need not be fixed in advance
for this argument. We can either group by their integer values
at a cost of $2\log_2(2M+1)$ more, or take the uniform bounds
$\min(0,b-D)-\epsilon(b+D)$ and
$\max(0,b-D)+\epsilon(b+D)$ rounded outwards.

For completeness, partition any block into boundedly many
subblocks so that the total horizontal span of irregular ones
is at most $\epsilon M$. At each stage split every irregular
interval at a violating point and leave regular intervals alone.
The sum of $(\Delta u)^2/\Delta t$ over the partition is at most
$M$ by the slope bound. A split into spans $A,B$ with vertical
deviation $h$ from the old chord increases this sum by
$h^2(1/A+1/B)>4\epsilon^2(A+B)$ by expanding squares.
Thus within $1+\lceil\epsilon^{-3}\rceil$ stages there is a
partition as claimed. Its number of pieces is bounded in terms
of $\epsilon$ alone.

Group paths by the endpoint indices and ranks of these pieces
and by which are regular. This costs $O_\epsilon(\log(M+2))$
bits. Apply the regular bound on each regular piece, with its
own starting rank, and (14) on the others. The number of whole
sums is at most the product of the numbers of piece sums for a
fixed partition, since the shifts of weights are fixed.
The total extra cost is at most $6\epsilon M+
O_\epsilon(\log(M+2))$. This proves (13) by letting $M$ grow
and then taking $\epsilon$ arbitrarily small. Both estimates also
apply for an upper bound on $D$ by summing over at most $M+1$
values, allowing a further $o(M)$.

### 10.4. Applying the count

In the remaining phases $j\le f+3$, $l\le f+1$, $t\ge16$,
$t>2^s$. Fix $j,l,d,\rho$ and event type. Then $m_2,m$ are
fixed. For each value of $W$ there are at most five $q$.
In fact write $b=7q+az$ in (10). Differences of $q$ for
fixed $W$ are divisible by $T/2^s$ since
$7t-2m_2=(7t+2d)/5$ has valuation $s$. This is a multiple
of $a$, so $h\equiv7q\pmod a$ has at most five representatives
in its allowed interval. Given $h$, the second equality of (10)
determines $q$ since $JdtH\nu=4dq$ and $d\ne0$.

Group the parameters by $j,l,s$ and
$$
 L=\lfloor\log_2(|d|H)\rfloor\le f+1,\qquad R=f-L+5.
$$
At fixed group there are $O(2^{L-l-s})$ possible $d$ since
$v_2(d)=s-1$ and $O(2^l)$ possible $\rho$ by $2H\rho\in\mathbb Z$.
Thus altogether we pay at most $f-R-s+O(1)$ bits for these choices.

The event equation (8) gives
$$
 |\theta-c|\ge (|d|/10)(5H/a-1/T)-1/T\ge 2^{L-f}/3 .
$$
But each digit obeys $|X_i/T-c|\le2^{-r_i}+(3a+2)/T$
by distance from $m/T$, now using zero-based indices again.
Here $k=M-j-l$ gives $T\ge2^{f+20}$, so $t\ge2^{20}$.
More precisely $t\ge2^{f+21-l}$, hence $(3a+2)/T<2^{-R}$
since $L\ge l$. If $j>R$ and the rank at index $j-R$ exceeds
$R$, the later digits including that index have distance at most
$2^{-R}+(3a+2)/T$. Earlier weights including $\theta_0$
contribute at most $2^{-R}$ to $|\theta-c|$ by (1).
The sum is strictly less than $2^{L-f}/3$. Thus in the first
$p=\max(0,j-R)$ digits the increments sum to at most $R$.

Use the reduced representations from §10.3. We need a variant
of (13) for the initial ranks. Call ranks
through $f-1$ coarse. In the phases under consideration
$m/T<2/a$ by $|d|H\le3a$ and $t\ge2^{f+21-l}$.
Thus at a coarse rank $r$, the two possibilities are just
$0,T/2^r$. On a block entirely in this range we may replace
$0.413$ in (13) by $0.299$.

Indeed, work first on a regular subblock of §10.3. If $D\le b$,
the range bound there suffices. If $D>b$, dividing by the least
allowed power of two gives a nonnegative integer of at most
$$
       n_*=D-b+2\epsilon(b+D)+O(\log(M+2))
$$
bits, using the same bounds on $u_+,u_-$. There are at most
$b$ ones in binary because each nonzero summand is a power of
two. With $z=23/100$, the count is at most
$(1+z)^{n_*}z^{-b}$ by the binomial theorem. Since
$(123/100)^{1000}<2^{299}$ and $(10000/2829)^{1000}<2^{1826}$, its
logarithm is at most
$1.826b+0.299D+2\epsilon(b+D)+O(\log(M+2))$.
The partition argument applies unchanged.

Consequently on any contiguous block of $b$ digits with ranks
at least $h$, $0\le h\le k$, the logarithm of the number of
distinct sums is at most
$$
  1.826 b +0.413(k-h)-0.114\max(0,f-1-h)+o(M).               \tag{15}
$$
Split at the first rank above $f-1$, allowing polynomially many
split positions. When $h\le f-1$, the first part has total
increment at most $f-1-h$ from $h$, and the second at most
$k-f+1$ from $f-1$. At a reset starting rank, the first
digit may have two choices even at a positive increment, costing
at most one extra bit. If $h>f-1$ just use (13) from $h$.

Here is the use of the high bits of $W$. Write $p=\max(0,j-R)$,
and let $B$ be the logarithm of the count of distinct $W$ at
fixed parameters, suppressing additive $o(M)$ throughout. We show
$$
 B\le1.826j+0.413k-0.114 f-1.125p,
$$
with a further saving of $0.826(j-s)$ if $s<j-l-1$.

For $p=0$ we can use (15) on the entire reduced word, subject to
the additional saving below. For $p>0$ one can discard an
initial part of the word at the cost of just its length
in bits, while also shortening the remaining range of ranks.
To see this, choose the reduced lists as in §10.3 and set
$n_*=\lceil\log_2(M+2)\rceil+4$. Some index $i$ satisfies
$$
                    r_i\le i-p+n_* .
$$
Indeed otherwise the contribution of the terms $2^{-r_i}$ to
the weighted average bounding $|\theta-c|$ would be at most
$j2^{-R-n_*}$. The other terms contribute at most
$(3a+2)/T+1/J<2\cdot2^{-R}$, contradicting the lower bound
$2^{L-f}/3$. Also $W=O(T2^p)$, since (8) gives
$|\theta-c|\le 2^{L-f+1}+1/T$ and
$c=O(2^{-R})$, $W=T(J\theta-\theta_0)$.

Put $y=i-p+n_*\ge0$. Then $y\le R+n_*$ and
$p+2y\le j+R+2n_*\le k+2n_*$ by the bounds on $j,R,k$.
Take $h=\min(k,\max(0,p+2y-n_*))$. Every digit through
index $i$ has rank at most $y$, so its contribution is zero
modulo $2^{k-y}$, using $y<k$ for sufficiently large $M$.
Later indices with $r<h$ also give zero modulo this power,
since their indices exceed $i=p+y-n_*$. Thus we only need
the sum on a terminal block of at most $j-p-y+O(n_*)$ digits
with ranks at least $h$, and the quotient of $W$ by $2^{k-y}$.
The quotient costs at most $p+y+O(1)$ bits, and choosing
the two cut positions costs $O(\log(M+2))$. Apply (15)
on the terminal block and use $h=p+2y+O(n_*)$. This gives
$$
 \begin{split}
 B&\le p+y+1.826(j-p-y)+0.413 k-0.114 f-0.299(p+2y)\\
  &\le 1.826j+0.413 k-0.114 f-1.125p .
 \end{split}
$$

For the further saving, $s<j-l-1$ gives $v_2(W)=s$ by (10).
Some digit at index $i_0\le s$ has $i_0+k-r_{i_0}\le s$,
even for the reduced lists, by (1). In the preceding truncation
we may assume $k-y>s$. Indeed
$$
 k-s-R\ge 2f+19-j-s\ge j-s+13
$$
since $k=M-j-l$, $R\le f-l+5$ and $j\le f+3$. Thus if
$k-y\le s$ then $j-s\le n_*$ and the proposed saving is
absorbed by the error term. This also ensures $y<k$ for
large $M$ when the saving matters. In the original truncation
without the saving, $k-R\ge M-j-f-5\ge M/3-8$ suffices.

Hence $i_0$ must belong to the terminal block. In the case
$p=0$ use the entire word as the terminal block and take the
modulus to be $2^k$ for this reasoning. From index $i_0$ on,
every digit lies within $2^{s-i_0}$ of $m$. Their sum with
weights $2^i$ therefore lies in an interval of length at most
$2J2^{s-i_0}$. For a fixed sum on the preceding part of the
terminal block, this last sum is fixed modulo $2^s$ because
$W$ is divisible by $2^s$ and all omitted initial contributions
vanish there. The cost is at most $j-i_0+O(1)$ bits. Use (15)
just on the preceding part, with the same rank allowance. The
net saving is $0.826(j-i_0)\ge0.826(j-s)$ as claimed.

Finally, if $s\ge j-l-1$, including the parameter cost gives
$$
 \begin{split}
 f-R-s+B&\le0.886 f+0.413M+1.413j-0.413l-R-s-1.125p\\
 &\le0.886 f+0.413M
 \end{split}
$$
up to the suppressed error, since $0.413(j-l)\le s+1$
and $j-R\le p$. For $s<j-l-1$, the additional saving gives
$$
 f-R-s+B\le0.886 f+0.413M+0.587j-0.413l-R-0.174s-1.125p
             \le0.886 f+0.413M .
$$
There are only polynomially many groups. These estimates and
the $O(a)$ earlier possibilities prove the stated uniform bound.

Finally take $M$ sufficiently large that $e\le0.311M$ implies
$M\ge3e+18$. For $12\le e\le0.311M$ the exponent just proved
is at most $0.688546M+o(M)$, absorbing the sum over $e$.
Smaller valuations are covered by G and §§1–9. All valuations
above $0.311M$ together give $O(2^{0.689M})$ by counting
multiples of $2^{\lfloor0.311M\rfloor+1}$. This proves Theorem 9.

## 11. A restriction on the odd part of the offset

**Theorem 10.** Set $K=M-e$, $\delta=q-5\cdot2^K$, $f=e-2$,
$a=2^f$ and
$$
 R=f+2\lceil\log_2(f+2)\rceil+30.
$$
Suppose $e\ge12$, $M\ge\max(3e+18,2R)$ and $5<\nu<5.6$.
If there is no $M$-safe triple, then either $\delta=1$ or
$$
  \operatorname{odd}(\delta-1)
     \le (M+1)^2 a^2\,2^{5R+6}\binom{M}{R}.                 \tag{16}
$$
In particular the right side is polynomial in $M$ at each fixed
valuation. Along any sequence with $e=o(M)$ it is $2^{o(M)}$,
by $\binom{M}{R}\le (\exp(1)M/R)^R$ (use the binomial theorem
at $R/M$). The statement holds also for composite $q$.

This time vary the second vessel. The key fact is that a run
with exactly two doublings already made can lose many binary
digits in a congruence, but the total loss from such a run is
controlled by $v_2(q-1)$.

### 11.1. Candidates and small numbers of doublings

Assume $\delta>1$ and that (16) fails. As $0<\delta-1<2^K$,
$s=v_2(q-1)=v_2(\delta-1)$. Take all $b$ such that
$$
 b\equiv7q\pmod a,\quad
 \left|\frac b{4q}-\frac75\right|\le\eta,
 \qquad \eta=\min\{2^{-R},(\nu-5)2^{-15}\}.
$$
The triples $(a,b,n-a-b)$ are positive. Put
$$
 V=(M+1)^2 a\,2^{4R+6+s}\binom MR.
$$
We have $q\eta/a\ge5(\delta-1)2^{-R}/a>5V$ by assumption.
Thus there are at least $4q\eta/a$ candidates (at least half
the interval length in units of the spacing), and $\delta>10$.

Use (1) with $c_*=b/n$, $\theta_0=0$. For $k\ge f$ use
$t=T/a$, with $m',\rho$ as in §6.2. At reversals $w=0$
and $J\rho,Jm'$ are integral as before. In particular,
$$
 t b=4q m'+W-J(m'+\rho),\qquad
 T\theta=(Tc_*-m')\nu tH+m'+\rho.                           \tag{17}
$$
For fixed $k,l$ with $j<R$ there are at most $2^j\binom{k+j}j$
choices for the nondecreasing ranks and bits $\epsilon_i$ in (1).
Fix these and the event data $m'-m\in\{0,1/2,1\}$,
$|\rho|\le1$, at most $3(2J+1)$ choices for the latter data.
The first equation of (17) is a congruence modulo $t$ in $m$.
We claim it admits at most $2^{2j+2+s}$ residues.

Read the bits of $m$ from low to high, up through bit
$\log_2 t-1$. A digit $X_i$ has its first $k-r_i$ bits zero.
Call it active from that bit position onwards, numbering the
lowest position zero. Partition the positions into runs of
constant active set, which is always a suffix of the digits.
On a run of positions $[p,p')$ let $u$ be the number inactive.
For two $m$ agreeing below $p$ the difference of their right
sides in (17), modulo $2^{p'}$, is
$$
 (4q-J+\sum_{i=u}^{j-1}2^i)\Delta m=(4q-2^u)\Delta m .
$$
Indeed for active digits the discarded low bits are the same,
and inactive ones vanish modulo $2^{p'}$. Thus each fixed
lower prefix permits at most $2^{v_2(4q-2^u)}$ extensions on
the run. Each $u$ occurs at most once. The valuation is 0 or
1 at $u=0,1$, is $2+s$ at $u=2$ and is 2 at $u>2$.
This proves the claim, including $t=1$ with no positions.
There are at most $a$ lifts per residue to $0\le m<T$, and
each determines $b$ uniquely by (17).

Since $j<R\le M/2$, $\binom{k+j}j\le\binom MR$. Multiplying
the bounds and summing over at most $(M+1)^2$ pairs $k,l$ gives
at most $V$ bad candidates from this part of the proof.

### 11.2. Early and short phases

For $k<f$ the proof of §10.1 still works. Here are the
changes to make explicit the required precision. With the
actual slope $Tc_*\le0.701$ and $Tc_*\ge1.39T/a$, the direct
tie at $k=f-1$ still misses by more than $0.19$ in the
slope test. At a reversal $X\le1/(4\nu)$ again gives $m=0$,
$z>x$ and $TH\le (1+1/T)a^2/(1.39\nu)<a^2$.
Now revert to $c=7/(5a)$, so $\theta_0=(cn-b)/a$.
Then
$$
     |\theta_0|/J\le 4q\eta/(aJ)=\nu TH\eta/a^2<6\eta.
$$
The identity for $W$ involving $D$ is unchanged. In the upper
bound on $|T\theta|$ for $D\ne0$ add $6T\eta$ to
$2^{s_1}(1+T/J)$. This still gives
$|v_oD|<(2^{s_1}(1+T/J)+6T\eta+1)/2$.
For $s_1\ge1$ the contradiction remains since $T\eta\le a2^{-R}$
and $T/J<2^{-24}$. At $s_1=0$ the first bound still forces
$|v_oD|=1$ and $v_o<2^g$, so
$v_o(T/J+6T\eta)\le a/J+6a2^{-R}<1$, enough for the strict
bound as before. When $D=0$ the lower bound for $u$ loses at
most $6vT\eta=24a\eta<1$. The same projection argument applies.

Return to (17) and suppose $k\ge f$, $j\ge R$ and
$t\eta\le2^{-12}$. Define $d=14t-10m'$ as in §10, and
$\xi=b/(4q)-7/5$. We have $Tc_*-m'=d/10+t\xi$. Thus the
second equation of (17) is exactly the old one with $\nu$
replaced by $\nu_*=(1+10t\xi/d)\nu>4.98$. In particular
$|d|H\le3a$ by $|T\theta-m'|\le T$ and $|\rho|\le1$.
The divisibility argument of §10.2 uses only $b\equiv7q\pmod a$.
For $t\ge16$, $t>2^{1+v_2(d)}$ the real lower bound there
can use $0.249tH2^{1+v_2(d)}-1$ in place of
$tH2^{1+v_2(d)-2}-1$, still a contradiction.

In the short case, if $H\ge2$, then $\nu_*H>5$ and the
bounds comparing with $H=1$ in §10.2 hold even with the
reversal range of $\rho$. For the three critical rows one
uses $\nu_*H>9$ directly. At $H=1$ the change in the
unfavourable direction relative to $\nu=5$ is at most
$5.6\cdot2^{-12}t$ in $T\theta$. This is smaller than the
spare margins in §10.2. For the three critical rows use the
exact $W$ bound there, which is independent of $\theta_0$.
Here $h=5b-28q$ satisfies
$|h|\le20q\eta\le112\delta/2^{15}<\delta/200$.
All three caps on $\delta$ are impossible for $\delta>10$.

### 11.3. Counting the remaining slope intervals

Take $k\ge f$, $j\ge R$, $t\eta>2^{-12}$. In particular
$t>2^{R-12}$. For these $k,l$, the possible $Y=Tc_*$ have
spacing $\lambda=a/(\nu JH)$ on an interval of length
$D_0=2t\eta$ centred at $7t/5$. The number of candidates is at
least $D_0/(2\lambda)$. From (17), $|Y-m'|\le a/H$.

Define powers of two
$$
 C=2^{1+v_2(2m')},\qquad C_0=\max(2,J/(2H)),\qquad
 P=\min(C,C_0,t),
$$
taking $C=+\infty$ if $m'=0$. Each $m'$ is a multiple of
$P/4$. Its distance from $7t/5$ is at least $P/20$ because
$t/P$ is a power of two. Thus $P=t$ is impossible by
$t\eta+a/H<t/20$. There are two kinds of bound
$|Y-m'|\le E$.

* If $P=C_0<t$, take $E=a/H$, so $E/P\le2a/J$.
* Otherwise $P=C<\min(C_0,t)$. In particular $J/(2H)>C$
  since $C\ge2$. By (17) $v_2(W)=\log_2 C$.
  Nesting gives $|T\theta-m'|\le C+TC/J$. Therefore take
  $E=C(1/t+a/J)/H$ by (17).

In both cases $\lambda\le E\le P/100$ by the bounds on $R$.
If there are any events, $D_0/2+E\ge P/20$, so $D_0/P\ge0.08$.
There are at most $4(D_0+2E)/P+1\le32 D_0/P$ possible multiples
and each accounts for at most $3E/\lambda$ candidates.
The fraction lost per such $P,k,l$ is therefore at most $192E/P$.

In the first case, for fixed $j$, summing $E/P$ over $l$
gives at most $2(j+2)a/J$ by splitting at $l=j-1$ and
summing a geometric tail. In the second case the number of
levels $P$ is at most both $j$ and $\log_2 t$. Use the second
bound on the term $1/(tH)$ and sum over $t,H$, and the first
on $a/(JH)$ and sum over $j,l$. The fraction lost is at most
$$
 192\left((8R+16)2^{f-R}+4(R+1)2^{12-R}\right)<1/2 .
$$
Here $\sum_{i\ge h} i2^{-i}=2(h+1)2^{-h}$, and the final
inequality follows from $f\ge10$, $R\le3f+34$ and
$2^{R-f}\ge2^{30}(f+2)^2$. Together with §11.1 this leaves
an $M$-safe triple. This proves Theorem 10.

## 12. Valuation twelve

**Theorem 11.** Every residual sum in the band with $e=12$ has
an $M$-safe triple.

Theorems 1 and 5 and G allow us to assume $q>2^{42}$ prime
and $M\ge52$. We give all changes to the proof of §§6–9.
The checking code is shared and compiled with exponent 12.
The power-of-two step now uses [twelve.txt](twelve.txt) and
[special12.txt](special12.txt). For $Q=q\bmod5120$ and
$\mu=M\bmod4$ the latter file lists the permitted exceptions
$$
 n=\lambda U+4096 B,\qquad
 \lambda=\begin{cases}
  A/4 & A=20,21,22,\\
  2723/512 & A=5446.
 \end{cases}
$$
Here $1\le B\le39$ for ordinary rows. There is one extra row
$(Q,\mu,A,B)=(4079,2,5446,-17)$.

### 12.1. Power-of-two step

Use $a=1024$, $c=C/5120$, $5b=4Cq+h$, $|h|<2560$,
$r=b/q\bmod1024$, checking $4C+h/Q\bmod5120$ is 5 modulo 10.
Require $77\le C\le947$, $C$ odd, $C\equiv\pm2\pmod5$.

* In §6.1 take $k<10$. At $j=0,k=9$ the same distance test
  for $C/10$ excludes the other-pair tie. A reversal gives
  $l\ge12-k$ and $|Tc-m'|H\le a/2$. The distance of $TC$
  from a multiple of 5120 is at least 48 for $T\le16$, checked
  on the rows, and at least $2T$ for $32\le T\le512$
  by reduction modulo 5. Thus $H\le2.5a^2/48<2^{16}$ and
  $l\le15$, $j\ge28$. As before $s\ge12-k$, $w\ne0$,
  and $k=9$ is impossible by projection. In (9) replace
  11, 2048, 512 by 12, 4096, 1024 respectively.
  Use inverse words through length 15, pruning only from
  length 10. Collect dyadic ratios through length 10.
  The comparison of (3) uses scale $25av$ and $C'=C$ or
  $5120-C$, with the same slack $2^{-20}$ as
  $T/(2J)\le2^{-21}$ for $k\le8$.
* For $k\ge10$ use (8)–(10) with $t=T/a$ and $d=2Ct-5m_2$.
  The bound $|d|H<3072$ gives $l\le11$, or $l\le10$ at
  integral $m'$. In §7 take $10\le k\le23$ and
  $J_*=2^{52-k-l}$. Use $\delta=q-5\cdot2^{M-12}$.
  In the positive margin test replace $2560t$ by $5120t$.
  At zero margin the checker requires $l=0$, $t\le2$ and
  each cap below 5120. Thus only $\delta=Q$ can contribute.
  When $k\ge24$, $j\ge15$, $t\ge16a$ and
  $s=1+v_2(d)\le12-l$, so $J/(2H)$ is divisible by
  $2^{s+1}$. The same valuation and real argument as at the
  end of §7 excludes these events since $J\ge32a$.
* In §8 use $j\le14$, $M_*=52+\mu$, $k_*\ge27$,
  $|m-Tc|<310$ and $P=\min(14,11+v_2(d))$.
  The change of $Tc$ along the tail is a multiple of
  $2^{k_*-10}$, sufficient both to preserve the residue
  and to justify using $T_*$ for the late digits.
  In (11) changing $q$ by a multiple of 5120 changes
  $2m_2 q$ by a multiple of $2^{11+v_2(d)}$.
  In (12) and §8.1 keep $S=2^{22}$ and
  $R=\min(22,k_*-P)\ge13$. Replace 156 throughout by 310.
  For $r<10$ use distance at least $2^r/5120$ from an
  integer for $2^rc$, greater than $310\cdot2^r/T_*$.
  For $10\le r<R$ the bound $310/2^{14}<1/5$ suffices
  (if $P<13$, use $310/2^{P+1}\le310/4096$).
  In the root test replace 2560 by 5120 and 8192 by 16384.
* In §8.2 use $U_0=2^{52}$, minimum displacement 4096,
  $n\equiv4096Q\pmod{5\cdot2^{22}}$, and exponent
  $\min(52+v_2(y),22+v_2(Z))$ for the divisibility test.
  For short flags include the equation $n=5U+4096Q$.
  Remove the listed exceptions using their stated slopes
  and intercepts, including the negative intercept.

For arithmetic bounds in the inverse calculation use
$2^{16}$ for entries and endpoint numerators, $T\le256$,
$R=TH/a\le8192$ in the real test. Its unscaled integer
terms are below $2^{57}$ in magnitude and the final comparison
uses signed 128 bits. The sign product in the dyadic ratio test
uses only lengths through 10, where the width is at most 2048.
In the rank calculation $T_*JH\le2^{55}$, $J,2^P\le16384$,
$m_2<2T_*$, $|Z|<2^{48}$, $|y|<2^{50}$, $|w|<2^{42}$.
These follow by summing the weights with the unit offset
at most $10a(8192+310)$, and unit high part at most $10a S$.
The unit pruning product before division by $T_*$ is below
$2^{50}$. For positive $Z$, $E/Z<2$ from $R\ge13$,
$T_*\ge2^{27}$. Hence after the first band test, the rounded
endpoints are below $12U_0$ in magnitude. As in §8.3 all
scaled cross products, residue tests and offset comparisons
use signed 128 bits with magnitudes below $2^{120}$.
All other quantities in this calculation fit signed 64 bits.

Run `python3 -B verify_powers.py 12`. The 8,192 groups have
35,490 choices from 90 distinct pairs $(C,r)$. The mutation
removes the exception at $(1,0)$ as in §8.3. This reduces the
problem to the 56 entries of [special12.txt](special12.txt).

### 12.2. The 56 affine families

The second step uses [affine12.txt](affine12.txt).

* In §9.1 take the stated bands for $A=20,21,22$. For the
  extra row take $53183/10000<\nu\le53184/10000$, which
  follows from $\lambda=2723/512$, $B=-17$, $M\ge52$.
  The refinement now uses $j_*=52-k-l$ and
  $t=12+v_2(vm+w)$. All the bounds of §9.3 allow this
  increase by one bit, or one may increase their exponents by one.
* In §9.2 only $A=20$ is used as before, with $F=4096 B<2^{18}$.
  Use $z_2=12+v_2(m)$ or 11. For $k\ge43$, $j\ge100$
  in the integral case, put $r_2=v_2(m)\le16$. We have
  $|aD|\ge 2^{r_2}$ by $k-p\ge24$. Dividing the comparison
  in §2 by $2^{r_2}$ now gives the contradiction
  $$
       5/511^2\le(2^{12}+1)2^{-43}+2^{12-100}.
  $$
  At a pair tie $z_2=11$ suffices as before. At $j<100$
  the error bound following (7) remains below $2^{-R_*-60}$
  even with $F<2^{18}$ since $k\ge65536-99-37$.
  Rounding for $k\le42$ is unchanged.
* In §9.3 use $M=\mu+4t$. The code inputs $\mu-1$ in
  place of $\mu$ in the orbit calculation, with constant
  $\lambda$ in place of $A/4$, giving exactly
  $\lambda+4096 B\,2^{-\mu}16^{-t}$.
  It is the actual value of $\mu$ that relates $t\ge2^{14}$
  to $M\ge65536$. The small divisor and congruence tests
  are unchanged, including on the extra row.

Run `python3 -B verify_affine.py 12`. The 1,469 rows comprise
920 nonperiodic rows and 539, 7, 1 and 2 periodic rows at
$A=20,21,22,5446$ respectively. All affine exclusions pass
with the two mutations of §9.3. This proves Theorem 11.

**Corollary 12.** We have $h(N,3)=5\cdot2^{N-1}$ through
$N=53$, and for $M=N-1\ge49$,
$$
 h(M+1,3)<\frac{28}5 U-\max\{2^{37},699\sqrt U\}.
$$
Any remaining exception requires $e\ge13$, $M-e\ge40$
and hence $M\ge53$. As in Corollary 8 the constant saving
is immediate for $\nu<5.5999$ and for $e\ge14$. At $e=13$
use $t=14$ in Theorem 3 as $M\ge53$, giving
$D\ge5.5999\cdot2^{53}/(12\cdot2^{14})>2^{37}$.
For $49\le M<53$ the exact value suffices.

## 13. Finitely many affine families per valuation

**Theorem 13.** Keep $K,\delta,f,a,R$ from Theorem 10.
For every $e\ge12$ and $K\ge55R$, absence of an $M$-safe
triple implies at least one of
$$
 \begin{split}
 &q=5\cdot2^K+\delta,\qquad 1\le\delta<2^{27R},\\
 &q=(5+d/2^u)2^K+1,\qquad
      1\le u\le25R,\quad 0<d<0.6\cdot 2^u,\quad d\text{ odd}.
 \end{split}                                                  \tag{18}
$$
There is no primality assumption. Thus at each fixed valuation
the number of exceptions at any given $M$ is bounded by a
constant independent of $M$, and after a bounded initial range
the possible exceptions lie on a finite list of affine functions
of $U$. In particular the estimate $O(2^{27R})$ holds uniformly
for $K\ge55R$. This is a structural restriction, with large
constants. Theorem 10 can be sharper at moderate $M$.

Here is why we can remove $M$ from the bound. In the proof of
Theorem 10 we counted all ranks, even ranks that had no effect
on the relevant low bits. When $q-1$ is highly divisible by 2,
one can read a window of bits starting near $v_2(q-1)$ instead.
The window can be kept short by taking fewer candidates.

Assume (18) fails. Write
$$
       s=v_2(q-1)=v_2(\delta-1),\qquad q=1+2^s Q,\quad Q\text{ odd}.
$$
Then $\delta\ge2^{27R}$ and $K-s>25R$, since otherwise
$u=K-s$ and $d=(\delta-1)/2^s$ give the second formula.
Set
$$
 P=\begin{cases}26R&s<13R,\\11R&s\ge13R,\end{cases}
 \qquad Y=2^P,\quad D=f+P+4,\quad \eta=aY/(4q).
$$
Again take $b\equiv7q\pmod a$ with $|b/(4q)-7/5|\le\eta$.
There are at least $Y$ choices. We have $R\ge48$,
$R-f\ge30$ and $\eta\le\min(2^{-R},(\nu-5)2^{-15})$
by the lower bounds on $K$ and $\delta$. Sections 11.2–11.3
used only these upper bounds on $\eta$, $\delta>10$ and the
fact that there are at least half the interval length in units
of the spacing. They exclude all $k<f$ and lose less than
half the choices for $k\ge f$, $j\ge R$.

For $k\ge f$, $j<R$ use (17). Define the signed event
parameter $d=14t-10m'$ as before (separate from $d$ in (18)).
It is nonzero. From $|Tc_*-m'|\le a/H$,
$$
   |d|H\le10a+10tH\eta=10a+10aY/(\nu J)<4aY=2^{D-2}.
$$
Thus $l<D$ and $|d|<2^{D-2}$. Also $\log_2 t=K+2-j-l$,
so $2^D\mid t$ for $s<13R$ by $D\le27R$.
For $s\ge13R$ we have $D\le12R$ and $2^{s+D}\mid t$
by $K-s>25R$. For fixed $j,l,m',\rho$ the number of possible
$b$ is at most $J$ even if we know nothing of $W$ beyond
$0\le W\le(J-1)T$. This follows by dividing (17) by $t$ and
using the spacing $a$. If $\rho$ is left free, allowing the
extra width $2J$ in (17) still gives at most $2J$ choices
since $T\ge2^D$.

### 13.1. Low window

If $s<13R$, use the first $D$ positions of the congruence in
§11.1. Truncate $k-r_i$ at $D$, which does not affect any
of these bits, since digits at or above this cutoff are zero
modulo $2^D$. The nonincreasing truncated values have at most
$\binom{D+j}{j}\le\binom{28R}{R}<2^{7R}$ possibilities,
and the digits use at most $2^R$ further bit choices in total.
Here and below $\binom{bR}R\le(\exp(1)b)^R$.

Allow $3(2J+1)$ choices of event data as before. The run
argument gives at most $2^{2R+2+s}$ residues of $m$ modulo
$2^D$. Each has at most one lift since $|14t-10m'|<2^{D-2}$
and $m'-m$ is fixed. Allow $2^R$ choices of $b$ per lift.
The resulting count of lost candidates is at most
$$
    (27R+1)^2\cdot36\cdot 2^{25R}<2^{26R-1}=Y/2.
$$

### 13.2. Window around the exceptional valuation

Let $s\ge13R$. Write $h=5b-28q$, so (10) holds without
the old size restriction on $h$. Since $2^{s+D}\mid t$,
$$
 4d\,2^s Q\equiv 10W-(4-J)d-10J\rho\pmod{2^{s+D}}.           \tag{19}
$$
Consider only indices with
$$
                 s-j\le k-r_i<s+D .
$$
Larger values of $k-r_i$ give zero modulo $2^{s+D}$.
For the smaller ones,
$$
 |10X_i-14t|\le10\cdot2^{k-r_i}+|d|+10
                     <12\cdot2^{s-j}
$$
by (1), $s-j\ge D$ and $|10m-10m'|\le10$.
After multiplication by the weights, their total effect mod
$2^{s+D}$ can thus be represented by a number of magnitude at
most $12\cdot2^s$. The last two terms on the right of (19)
have combined magnitude less than $4\cdot2^s$ since
$J2^D\le2^s$, $D\ge10$, and $|d|<2^{D-2}$.

There are at most $D+j+2$ rank categories including the two
outside categories. Their ordered lists number at most
$\binom{15R}R<2^{6R}$. Within the window, at each fixed
$g=k-r_i$ the value of $\lfloor m/2^g\rfloor$ differs by
at most one from $\lfloor 14t/(10\cdot2^g)\rfloor$ since
$g\ge D$. Adding the bit in (1) gives at most four choices.
Thus there are at most $2^{8R}$ patterns of the window
contribution to $10W$.

For any such pattern (19), divided by $2^s$, locates
$4dQ$ modulo $2^D$ in an interval of radius 16 about a known
real centre, allowing wraparound. Even allowing 40 residues,
$Q$ odd gives at most 40 classes of $d$ modulo $2^{D-2}$.
Each has at most two lifts to the allowed range. Each $d$
determines $m'$ and we may allow $2J$ values of $b$. Thus
the total loss in these phases is bounded by
$$
   (12R+1)^2\cdot160\cdot2^{9R}<2^{11R-1}=Y/2.
$$
Both last numerical estimates follow at $R=48$ by substitution
and the exponential factor gains more than the quadratic at
each increment. This leaves a safe triple and proves Theorem 13.

## 14. A quadratic bound on slope denominators

**Theorem 14.** In the second alternative of (18) we can further
require, with $L=5\cdot 2^u+d$,
$$
       L\le\tfrac65(f+u+8)^2,\qquad 2^u<(f+8)^2.             \tag{20}
$$
In particular, for $K\ge55R$ the only possible exceptions
above $5U+2^{e+27R}$ are on at most $O(e^2)$ affine families,
all with intercept $2^e$. For every exception with $K\ge55R$,
$$
                5.6U-n>\frac{U}{5(f+8)^2}.               \tag{21}
$$

Suppose the first alternative fails, and take $L,u$ as in the
second. Thus $s=K-u\ge30R$, $q=1+2^s L$. Use the proof of
Theorem 13, now taking $P=14R$, $Y=2^P$, $D=f+P+4\le15R$.
All the size requirements before §13.1 hold. In particular
there are $N_b\ge Y$ candidates, and §11 leaves more than
half before the test with $j<R$, $l<D$. In fact the loss
before this test is less than $1/64$ by the explicit estimate
in §11.3 using $2^{R-f}\ge 2^{30}(f+2)^2$ and $R\le3f+34$.
In this test
$v_2(t)=K+2-j-l>39R$. Let
$$
           g_i=k-r_i,\qquad i=0,\ldots,j-1 .
$$

If at least three of the $g_i$ are at least $D$, there are
always at least three inactive digits in the low $D$ positions
of §13.1. Each run loses at most two bits since
$v_2(4q-2^v)=2$ for $v\ge3$. The number of rank patterns
is at most $\binom{16R}{R}<2^{6R}$. The same product as
in §13.1 is now at most
$$
     (15R+1)^2\cdot36\cdot2^{11R}<Y/16 .
$$

Assume at most two $g_i$ are at least $D$. Among the three
intervals
$$
       [b,b+R+6),\qquad b=D,\ D+R+6,\ D+2(R+6),
$$
one contains no $g_i$. Fix this $b$ temporarily as a cutoff,
writing $b_0$ for the actual initial second vessel to avoid a
notational collision. Put $c_1=b+R+6<30R$ and let $p\le2$
be the number of indices with $g_i\ge c_1$. They are the
initial indices by the order of the ranks. Write $d_*$ for
the event parameter $14t-10m'$, $h=5b_0-28q$.

For the other indices,
$|10X_i-14t|\le10\cdot 2^{g_i}+|d_*|+10<12\cdot 2^b$.
In (10) separate these digits, replacing each $10X_i$ by
$14t$ with this error. Rearranging gives
$$
 10\sum_{i<p}2^i X_i-
 \big(2th+4d_*(q-1)+14t\,2^p\big)
   =(4-J)d_*+10J\rho-\sum_{p\le i<j}2^i(10X_i-14t).
$$
The left side is divisible by $2^{c_1}$ because $t,q-1$
and the early digits are. The right side has magnitude below
$20 J2^b<2^{c_1}$, so it is zero. Dividing by $t$ gives
$$
 S=10\sum_{i<p}2^i X_i/t
        =2h+14\cdot 2^p + L d_* 2^{j+l-u}.                   \tag{22}
$$
Since $S$ is ten times a dyadic rational, it is zero
modulo 5. On the right of (22) use $2h\equiv-56q$,
$d_*\equiv14t$, $L2^{j+l-u}=4(q-1)/t$. This gives
$14(2^p-4)\equiv0\pmod5$, forcing $p=2$.
Substitution into (22) now gives the exact equation
$$
 S'=X_0/t+2X_1/t=b_0-4(q-1)m'/t.                           \tag{23}
$$
In particular $S'$ is a multiple of $2^{-u}$ since
$4(q-1)/t=L2^{j+l-u}$ and $j\ge2$. We have
$b_0\equiv S'\pmod L$ with modular division, even if
$5\mid L$.

We count the possible $S'$ **over all** $j,l,d_*$ and choices
of the cutoff at once. For $i=0,1$ put $z=r_i-f$. Then
$X_i/t$ is one of the two numbers
$$
             2^{-z}\left(\lfloor 2^z\cdot7/5\rfloor+
                          \epsilon_i\right).
$$
Indeed the floor uses $m/2^{g_i}$ and
$|m-7t/5|<(2^D+10)/10$. As $g_i\ge D+R+6$, the change
is less than $1/5$, sufficient for $z\ge0$. At $z<0$
both floors are zero since $0\le m/t<2$. Keep the endpoints
for $-f\le z\le u+4$ and replace every value for
$z>u+4$ by $7/5$. The resulting approximation to $S'$ has
error at most $3\cdot2^{-u-5}<2^{-u}/2$, uniquely determining
$S'$ on its grid. Each increase of $z$ introduces only one
new endpoint. Thus including $7/5$ there are at most
$2+f+u+4+1<f+u+8=A$ distinct choices per index.

Consequently at most $A^2$ classes of $b_0$ modulo $L$ can be
lost, and the candidate progression has step $a$ coprime to
$L$. If $L>6A^2/5$, the fraction lost is at most
$$
  A^2(1/L+1/N_b)<5/6+1/64 ,
$$
using $A\le27R$, $N_b\ge2^{14R}$, $R\ge48$.
Together with the losses of $1/16$ and $1/64$ already bounded,
this leaves a safe triple. This proves the bound on $L$.

If $u\ge f+8\ge18$ it would follow that $2^u<u^2$,
impossible at 18 and thereafter by the ratio of successive
terms. Hence $u<f+8$ and $2^u<(f+8)^2$. Summing the
number of allowed numerators over powers of two up to that
bound gives $O(e^2)$ slopes. Their distance below $28/5$
is at least $1/(5\cdot2^u)\ge1/(5((f+8)^2-1))$, and the
displacement in $\nu$ is $2^{-K}<1/(5(f+8)^4)$ by $K\ge55R$.
This proves (21) in the second case. In the first case
$\nu<5+2^{-28R}$ suffices.

## 15. A first vessel with odd part seven

**Theorem 15.** Let $e\ge12$, $R$ as in Theorem 10 and $K\ge55R$.
Suppose $q$ is prime,
$$
   5<\nu\le5+2^{-40},\qquad v_2(q-7)\le6R,
   \qquad S=q/2^K\bmod7\in\{2,6\}.
$$
Then the sum has an $M$-safe triple. In particular this eliminates
**all** $q=5\cdot2^K+1$ in this range of $e,K$, with composite
cases by G. Indeed $v_2(q-7)=1$ for this family. The three classes
$K=0,1,2\bmod3$ give $S=6,2,0$ respectively, and in the last
case $q$ is a proper multiple of seven.

The point of the odd factor is that the exceptional coefficient
in the lifting argument now involves $q-7$, so divisibility of
$q-1$ causes no difficulty. Choosing this factor also introduces
congruences for reversals where the odd part of the line denominator
is seven.

Use [mixed.txt](mixed.txt), in order for $S=2,6$, with parameters
$$
 \begin{array}{c|rrrrr}
 S&p&D&r&c&d\\\hline
 2&7&8&3&2&11\\
 6&7&16&17&49&61
 \end{array}
 \qquad
 D=2^h,\quad F=e-h,\quad a=2^F,\quad \beta=c/d.
$$
Take $Y=2^{21R}$ and all triples $(p a,b,n-p a-b)$ such that
$$
 b\equiv r q\pmod{p a},\qquad
 B=b/(Dq)=\beta+\xi,\qquad |\xi|\le\eta=p aY/(Dq)<2^{-32R}.
$$
They are positive and number at least $Y$. Use (1) with first
vessel $p a$, actual second slope $B/a$, and $\theta_0=0$, so
$T\theta=W/J$. Write $X=x/n=p/(\nu tH)$ with $t=T/a$, allowing
negative powers of two for now. Vertical lines remain impossible.

Use the primitive coordinates $(u,v,w)$ of a line in $x,y$
with $y$ always the original second label. For a reversal doubling
the third label, transform its line by
$(u,v,w)\gets(v-u,v,v-w)$. As before we have
$$
 \begin{split}
 Z&=tr-D(m+w/v),\\
 p W&=Zq+t(b-rq)+pJ(m+u/v),\\
 T\theta&=(tB-m-w/v)/X+m+u/v.                              \tag{24}
 \end{split}
$$
Here $y/n=tB-m(1-X)-T\theta X$. Whenever either other label
is at most $x$, we can also use
$$
 T\theta=(tB-m')/X+m'+\rho                                \tag{25}
$$
with $m'=m$ or $m+1$ and $\rho=-y/x$ or the third label
divided by $x$, as appropriate. Use $m'=m+1/2$, $\rho=0$ for
a tie of those labels. Then $|\rho|\le1$ and $0\le m'\le T$.

### 15.1. Before $k=F$

The other two entries have valuation $k$ for $k<F$. As in §6.1
the only possible direct tie has $j=0$, $k=F-1$, $y=(n-x)/2$.
It cannot hold since $B/2<0.41$ and $x/n=p a/n<0.01$.
For a reversal the same width proof as §6.1 gives
$l\ge e-k$ (otherwise $j\ge h$ and $2^{e-k}\mid v$).
Set $g=F-k$, $b_1=l-(e-k)$. Then $t=2^{-g}$ and
$X=p/(D\nu 2^{b_1})\le0.175$. As $tB<0.41$, we have
$m=0$ and the third entry exceeds $x$. Thus the reversing
label is $y$. We get $tB\le(T+1)X$ and
$TH\le2p a^2/(5B)<16a^2$, so $j>M-2F-4$.
Consequently $v y$ has valuation at most $l+1+k<2F+5$,
below that of $x$. As in §10.1 we obtain
$$
 w\ne0,\quad z=v_2(w),\quad
 v=2^{g+h+z}v_o,\quad v_o\text{ odd},\quad v<2H.
$$
Here and below $v_2$ is also used on nonzero rationals.
By (24), $v_o Z$ is an integer divisible by $p$. Indeed
$v_o J/v$ is integral, $t(b-rq)$ is divisible by $p T$,
$v_o Z$ is dyadic and $q$ coprime to $2p$.

If $Z\ne0$ put $P=\gcd(T,v_o Z)$. For $P<T$, (24) gives
$v_2(W)=\log_2 P$ since $j-l-1>k$. By (6),
$T\theta\le P(1+T/J)$, also true for $P=T$. Thus
$$
     (D\nu B/p)2^{b_1-g}\le1+P(1+T/J).
$$
For the first row $D\nu B/p>1.03$ and for the second it
exceeds 9. Since $T/J<2^{-40}$ and $P$ is a power of two,
$2^{b_1-g}\le P$ in the first row and $\le P/4$ in the second.
But
$$
 v_o Z=v_o t(r-DB)+D X\frac{v_o}v(v T\theta-u).
$$
The first term is positive and below $3.2P$ in both cases
since $v_o<2^{b_1+1}$ and $r-DB<1.55,4.16$ respectively.
For the second, $|u|,|v-u|,v\le2H$ by the coefficient width.
Thus $|v T\theta-u|\le 2H P(1+T/J)$, and the term is
at most $(2p/5)P(1+T/J)$ in magnitude. This contradicts
$|v_o Z|\ge pP$.

If $Z=0$ we have $w/v=tr/D$ and $v\ge D/t$.
The projected length argument in §10.1 gives
$u/v\le(w/v)2H/v$, whereas (24) requires
$u/v\ge t(r/D-B)/X$. These conflict since
$$
                 B<(r/D)(1-2p/(5D))
$$
for each row. This proves the early exclusion.

### 15.2. Reversals off the origin

Take $k\ge F$. Consider reversals where the original line in the
reversing label has nonzero right side $w_0 n$. Projection (2)
requires $t\le 2p/5$, so $t=1$ or 2. For these $t$,
$tB$ is at distance above $0.17$ from any integer. By (25),
$$
              |tB-m'|\le 2a/H ,
$$
using $(T+1)X\le2a/H$ since $a\ge256$. Thus $H<16a$ and
$j=K+h-\log_2(tH)$ is very large, in particular $j>4F+100$.
The cases $H\le256$ are tested in §15.4.

If $H\ge512$, write $w_*=w_0$ or $-w_0$ according as
the reversing label is the second or third. We have
$Z=tr-Dm'-Dw_*/v$. Since $0\le T\theta$, (25) gives
$m'\le(tB+X)/(1-X)$. Hence $m'=0$ except possibly in the
second row at $t=2$ where also $m'=1$ is allowed.
With $v_o=\operatorname{odd}(v)$, again $v_o Z$ is an integer
divisible by $p$ by (24).

First suppose $Z\ne0$. As in §15.1 let $P=\gcd(T,v_o Z)$.
Then (6), or the trivial bound if $P=T$, gives
$T\theta\le m'+P(1+T/J)$. Thus
$$
 P(1+T/J)\ge(5tH/p)(tB-m')-1.
$$
For the first row this gives $P\ge H/4,H$ at $t=1,2$.
For the second row it gives $P\ge H$ at $t=1$ and
$P\ge4H,H$ at $t=2$, $m'=0,1$ respectively. These follow
by rounding up to powers of two with $T/J<2^{-40}$.

In all cases $P>t$, so $v_2(v_oZ)>\log_2 t$, also true
with infinite valuation if $Z=0$. Since $r$ is odd and
$D\ge8$, this forces $v=(D/t)2^{v_2(w_0)}v_o$.
By the width bound and the reversing label being at most $x$,
$|w_0|\le4H X\le4p/(5t)$. Therefore
$$
 |v_o Z|\le (2Ht/D)|tr-Dm'|+4p/5 .
$$
For $Z\ne0$ this is strictly below $pP$ using the preceding
lower bounds. Indeed the coefficients of $H$ on the right
are $3/4,3$ for the first row and $17/8,17/2,9/2$ for the
second. For $Z=0$ we need $|tr-Dm'|\le4p/5$, ruling out
$m'=1$. At $m'=0$ the reversing label is the second, and
the same projected length argument as in §15.1 applies.

### 15.3. Direct ties and lines through the origin

We have $t\ge1$ and in these cases (24) reads
$$
  pW=t b-Dm'q+pJ(m'+\rho),\qquad Z=tr-Dm'.                 \tag{26}
$$
Here $pJ\rho$ and $pJm'$ are integral. For the former use
divisibility of the two other entries by $a$ and for the latter
use (26). Moreover $2H p\rho$ is integral. Indeed at a reversal
with $w_0=0$ the reduced denominator of $\rho$ divides $pJ$
and is below $2H$.

Take $j\ge R$, $t\eta\le2^{-20}$. Write $A=t\beta-m'$.
Since $d$ is odd and $c/d$ reduced with $d>1$,
$|A|\ge1/(2d)$, so
$$
  |tB-m'|\ge0.99|A|,\qquad |A|H\le3a
$$
by (25). We show $tH<2^{21}$. For $Z=0$,
$m'=tr/D$, so (25) and $r/D-B>0.18$ already give the
claim since $m'\le2t$. For $Z\ne0$ put $P=2^{v_2(Z)}$.
If $P\le t$, then $m'$ is a multiple of $P/D$ and
$|A|\ge P/(Dd)$. Otherwise $m'$ is a multiple of $t/D$
and $|A|\ge t/(Dd)$. Hence in the latter case
$P\le |Z|\le tr+D|A|\le(rDd+D)|A|$. In either case
$P<2^{15}|A|$. Thus $PH<2^{17}a$, giving $J/(2H)>P$.
For $P<T$, (26) gives $v_2(W)=\log_2 P$ since
$t(b-rq)$ is divisible by $T$. By nesting,
$|T\theta-m'|\le P+TP/J$, also true for $P\ge T$.
Equation (25) now requires
$$
      0.99|A|\,5tH/7\le 1+2^{15}|A|(1+a t/J),
$$
impossible for $tH\ge2^{21}$ by $J/a\ge2^{38}$ and
$1/|A|\le122$. This leaves the finite range.

### 15.4. The exact local test

We specify [mixed.cpp](mixed.cpp). It checks $tH<2^{21}$ for
the events of §15.3 and $t\le2,H\le256$ for §15.2. These have
$j=K+h-\log_2(tH)>4F+100$, so (24) implies, writing $v_o$
for the odd part,
$$
  z=vZ\equiv0\pmod p,\qquad v_o Z\in\mathbb Z,\qquad
   (z/p)S tH\equiv-Du\pmod{v_o},                            \tag{27}
$$
where now $S=q/2^K$ by modular division at each odd modulus.
Indeed multiply (24) by $v$ and reduce modulo $p$, or divide out
$p$ and reduce modulo $v_o$, using $JtH=D2^K$. Integrality
follows as in §15.1. If $z/p$ is not coprime to $v_o$, a common
prime must divide $w$ and by (27) also $u$, impossible.
We may discard any nonunit value of $S$ since $q>512$ is prime.

For $z\ne0$ put $P=2^{v_2(z)-v_2(v)}$, and otherwise use
$P=2^{45}$ as a numerical upper cutoff in the angular test.
Write $L=P\lfloor m/P\rfloor$. Test whether
$$
       m+u/v+(t\beta-m-w/v)\nu tH/p
       \in [L-2^{-16},L+P+2^{-16}]                         \tag{28}
$$
is possible at $5\le\nu\le5+2^{-40}$, checking both extrema by
integer scaling. For $z\ne0$, $P<T$, we have $v_2(W)=\log_2 P$
by (24) after multiplying by $v_o$, using $j-l-1>k$. Thus (6)
applies, with error at most $T^2/J$. When $P\ge T$ the
unexpanded interval contains $[0,T]$. The substitution of
$\beta$ costs at most $t\eta\nu tH/p$. The sum of errors is below
$2^{-16}$. In the case $z=0$ we have $m+w/v=tr/D$ and the
expression on the left, even with $B$ in place of $\beta$,
is below $2^{45}$ by $tH<2^{21}$, $r/D<2$ and the bounds
on $m,u,v$ below. This justifies the numerical cutoff also
when $T$ is larger.

Here are the loop details. They are independent of the inverse
segment search used to find the parameters.

* Skip $5tH<p$, when $X>1$. From $m(1-X)\le tB$ we can try
  $0\le m\le2t+2$ if $5tH\ge2p$, and otherwise $0\le m\le40t$
  since $5tH\ge10$ when the phase is possible.
* Test $(1,2,1)$ for the pair tie. For each other label take
  $m'=m$ or $m+1$. Use the interval version of (28) from (25),
  with $Z=tr-Dm'$, $|\rho|\le1$. For $H\ge512$ require this
  preliminary test to exclude all possibilities in this step.
  Otherwise test direct ties with $x$ when $5tH>2p$, using
  $(-1,1,0)$ in the corresponding label. No direct tie with
  $x$ is possible when $5tH<2p$, since then $2X>1$.
  Neither threshold on $5tH$ can be an equality.
* For reversals use §3's forward matrices through $s\le l\le8$,
  with projection checked at the favourable endpoints as in (2),
  replacing $a/T$ there by $p/t$. For lines through the origin
  use the preceding interval test, then try the lines with
  $0<-u/v<1$ and $v_o\mid p$ in the reversing label. For
  $w_0\ne0$ use $t\le2$ and require that the reversing amount
  $(w_0 n-u x)/v$ can lie between 0 and $n-x$, again using
  favourable endpoints. Transform the line to the second label
  as in (24) when necessary. In both cases apply (27)–(28).
* Record all forbidden unit classes from (27). For the first row
  these are precisely $1,3,4,5,6$ modulo 7, and for the second
  precisely $1,2,3,4,5$ modulo 7. The value required in each
  row is absent. The scaled angular tests use signed 128-bit
  integers. In particular $m\le40t$, $tH<2^{21}$,
  $|u|,|w|\le1024$, $v\le512$, $d\le61$,
  $|(tc-md)v-wd|tH<2^{65}$. Including the scale $2^{40}$,
  sums stay below $2^{110}$. Quantities before widening, including
  $z$, fit signed 64 bits. Matrix bounds are as in §3.

Run `python3 -B verify_mixed.py`. The two lists were checked,
and reducing $c$ by one in either row changed the corresponding
list and was rejected.

### 15.5. The remaining phases

Only (26) remains. We give the counting details to make explicit
that the finite check extends to unbounded $e$.

First take $j\ge R$ and $t\eta>2^{-20}$, so $t>2^{30R}$.
Argue as in §11.3 with $tB$ on an interval of length
$D_0=2t\eta$ about $t\beta$, with spacing
$\lambda=p a/(\nu JH)$. We have $|tB-m'|\le2a/H$.
Take
$$
 C=2^{v_2(Dm')},\qquad C_0=\max(D/2,J/(2H)),\qquad
 P=\min(C,C_0,t)
$$
with $C=\infty$ at zero. Now $m'$ is a multiple of $P/D$,
and $|t\beta-m'|\ge P/(Dd)\ge P/976$. Thus $P=t$ is
impossible since $t\eta+2a/H<t/976$. Use the following bounds
$|tB-m'|\le E$.

* At $P=C_0$, use $E=2a/H$, with $E/P\le4a/J$.
* Otherwise $P=C<C_0,t$, so $J/(2H)>C$ and $v_2(W)=\log_2 P$
  by (26). As in §11.3 we obtain
  $E=7P(1/t+a/J)/H$ from (25) and (6).

Thus $\lambda\le E\le P/2^{30}$. An event implies
$D_0/2+E\ge P/976$, so $D_0/P\ge1/1000$. There are
at most $D(D_0+2E)/P+1\le2048D_0/P$ possible multiples,
each accounting for at most $3E/\lambda$ candidates. Divide by
at least $D_0/(2\lambda)$ candidates as in §11.3. Summing the
fraction $12288 E/P$ gives at most
$$
 12288\big((36R+64)2^{f-R}+28(30R+1)2^{-30R}\big)<1/2 .
$$
Indeed for the first case sum over $l$ at fixed $j$ to get
at most $4(j+2)a/J$ before the factor 12288. For the second
use at most $\min(j,\log_2 t)$ levels, summing the $1/(tH)$
part over $t,H$ and the $a/(JH)$ part over $j,H$.
Use $2^{R-f}\ge2^{30}(f+2)^2$, $R\le3f+34$, $R\ge48$.

Finally take $j<R$. Let $b_*=F+21R+15\le22R$.
Since $tH=D2^K/J$, we have
$$
 0<|2ct-2dm'|H\le4da+2dp a Y/(\nu J)<2^{b_*-2}
$$
by (25). Thus $l<b_*$ and $2^{b_*}\mid t$ by $K\ge55R$.
In the low $b_*$ bits of (26) use §13.1, truncating $k-r_i$
at $b_*$. There are at most $\binom{23R}R<2^{6R}$ ordered
lists, $2^R$ bit patterns and $3(14J+1)$ choices of
$m'-m,\rho$. In the run argument of §11.1 the coefficient
with $v$ inactive digits is now $Dq-p2^v$. Its valuation
is at most 4 except at $v=h$ when it is $h+v_2(q-p)$.
Thus at most $2^{4(j+1)+6R}$ classes of $m$ are possible.
Each lifts uniquely if it lifts, by the bound on $|2ct-2dm'|$.
Each lift allows at most $J$ values of $b$ by (26),
$0\le W\le(J-1)T$ and spacing $p a$.
The loss is at most
$$
              (22R+1)^2\cdot720\cdot 2^{19R}<Y/2,
$$
by substitution at 48 and monotonicity of the ratio thereafter.
Thus a triple survives, proving Theorem 15.

## 16. Removing the upper sixth of the band for large $K/e$

**Theorem 16.** For $e\ge12$, $K\ge55R$, all residual sums with
$11/2\le\nu<28/5$ have an $M$-safe triple. In the second case
of Theorem 13 we can further require
$$
     L/2^u<11/2,\qquad 11/2-\nu>1/(f+8)^2 .
$$
Here $L$ is as in Theorem 14. No assertion that $K$ is always
this large is needed for the preceding theorems.

Suppose a sum is exceptional. Then $q$ is prime by G. In the
first case of Theorem 13 we have $\nu<5+2^{-28R}$, below the
claimed cutoff. In the second $q=L2^{K-u}+1$, $2^u<(f+8)^2$.
If $L/2^u<11/2$ its distance below $11/2$ is at least
$1/((f+8)^2-1)$ and the displacement $2^{-K}$ is smaller than
$1/(f+8)^4$. If $L/2^u=11/2$ then
$q=11\cdot2^{K-1}+1$. For odd $K$ this is a proper multiple
of 3. For even $K$, $S=q/2^K$ is 2 modulo 3 and either 2
or 4 modulo 5, covered by G Proposition 3. Thus we need only
consider
$$
      11/2+2^{-R}<\nu<28/5-2^{-R},
$$
by the grid bound and (21). Here $v_2(q-3)=1$, $v_2(q-5)=2$.

Apply §15 with the following two final rows of
[mixed.txt](mixed.txt). The last column gives every forbidden
class $(m,b)$, meaning $S\equiv b\pmod m$, from the local test.
$$
 \begin{array}{c|rrrrr|l}
 \text{condition}&p&D&r&c&d&\text{forbidden}\\\hline
 S=1\bmod3&3&4&3&6&11&(3,2)\\
 S=2\bmod3,\ S=1\bmod5&5&16&7&4&11&(3,1),(5,2)
 \end{array}
$$
All other unit cases are covered by G Proposition 3. We detail
the changes in the proof since the upper test has important
endpoint equalities.

* In §15.1 we still have $X\le0.175$ and $tB<0.41$.
  Both rows satisfy $D\nu B/p>1.03$, giving $2^{b_1-g}\le P$.
  In the first term of the bound on $|v_o Z|$ use
  $0<r-DB<0.82,1.19$ respectively. Thus even after adding
  $2pP(1+T/J)/5$ the sum is below $pP$. At $Z=0$ use
  $B<(r/D)(1-2p/(D\nu))$. For $p=3$ the right side equals
  $6/11$ at $\nu=11/2$ and has derivative greater than $1/100$
  up to $28/5$, so the margin dominates $\eta$. For $p=5$
  the right side exceeds $0.38$.
* In §15.2 only $t=1$ is possible since $t\le2p/\nu$.
  The distance of $B$ from an integer exceeds $0.35$, so the
  same initial bound $H<16a$ holds. For $H\ge512$, $m'=0$.
  At $Z\ne0$ the lower bound on $P$ gives $P\ge H$ for
  $p=3$ and $P\ge H/4$ for $p=5$. Thus $P>t$ and
  $|v_o Z|\le(2r/D)H+4p/5<pP$ in both rows. At $Z=0$
  use the preceding projection test.
* In §15.3 replace the denominator 7 in the lower bound
  by $p\le7$, which only strengthens it. For $Z=0$ use
  $r/D-B>0.07$, enough since
  $0.07t\cdot5tH/7\le2t+1$ would still imply $tH<2^{21}$.
  The argument in §15.5 holds without change since $p\le7$,
  $D\le16$, $Dd\le976$, $h\le4$ and $v_2(q-p)\le6R$.
* In §15.4 take the endpoints $11/2,28/5$. Skip $X>1$ when
  $28tH<5p$, and use direct ties with $x$ only when
  $28tH>10p$ (equality is impossible). Use the same bound on
  $m$, since now $1-X\ge1/11$ even for $p=5,tH=1$.
  For reversals with $w_0\ne0$ check the necessary
  $0\le w_0\nu tH-u p\le v p$ in the reversing label,
  using favourable endpoints. This uses the upper bound $x$
  on the reversing label.
* In (28) and its interval preliminary test use the unexpanded
  angular interval, including equality for a constant affine
  expression. For a nonconstant expression require intersection
  with its range over the **open** band. This is valid because
  after multiplying by $A=vpd$ the expression is affine with
  integer coefficients, and the interval endpoints are integers.
  If a nonconstant expression misses for the entire open band,
  its distance in these units at the true $\nu$ is at least
  $2^{-R}$, including the case of contact at an endpoint.
  For a constant miss it is at least one. But
  $A(T^2/J+t\eta\nu tH/p)<2^{-R}$ since $tH<2^{21}$,
  $J\ge 2^{55R-21}$, $F<R$, $A<2^{18}$. The same reasoning
  covers the preliminary interval with $v=1$. The implementation
  multiplies the two endpoint comparisons by ten to use only
  integers. The integer bounds of §15.4 suffice.

The same independent verifier and command as in §15.4 check
these two short lists and reject the two additional numerator
mutations. Each row avoids its entire forbidden list under its
stated condition, so Theorem 16 follows.

## 17. All offsets in two residue classes

**Theorem 17.** For $e\ge12$, $K\ge55R$, an exceptional
residual sum in the first case of (18) must satisfy
$$
            q/2^K\bmod7\in\{1,3,4,5\}.
$$
In particular $\delta\not\equiv1\pmod7$. The same conclusion
on $q/2^K$ holds for any exception with $\nu\le5+2^{-40}$.

Indeed suppose $S=2$ or 6 modulo 7. In the second case of
(18), $v_2(q-7)=1$, so Theorem 15 suffices for the last assertion
there. In the first case,
$\nu<5+2^{-28R}$ and $\delta\ne7$ since 7 would give $S=5$.
Thus $s=v_2(q-7)=v_2(\delta-7)<27R$.
We adapt the two windows of Theorem 13 to (26).

Use the first two rows of [mixed.txt](mixed.txt) as in §15.
Set $Y=2^{26R}$ if $s<12R$ and $Y=2^{10R}$ otherwise.
With $\eta=paY/(Dq)$ we still have $\eta<2^{-27R}$.
Sections 15.1–15.4 apply unchanged, since for the fixed local
tests only $t\eta\nu tH/p$ in the tolerance needs to be small,
and $tH<2^{21}$. For $j\ge R$, $t\eta>2^{-20}$, replace
$30R$ throughout the estimate of §15.5 by $26R$ and the loss
remains less than half. It remains to bound the loss at $j<R$.
Put $b_*=F+\log_2 Y+15$ and
$$
             A_*=2ct-2dm' .
$$
As in §15.5 we have $0<|A_*|H<2^{b_*-2}$, $l<b_*$.

If $s<12R$, we have $b_*\le27R$ and
$v_2(t)=K+h-j-l\ge b_*$. The number of rank patterns
in the low window is at most $\binom{28R}R<2^{6.3R}$
since $28\exp(1)<2^{6.3}$. Allowing $4(j+1)+12R$ lost bits
in the run argument, the same product as in §15.5 bounds the
loss by
$$
           (27R+1)^2\cdot720\cdot2^{25.3R}<2^{26R-1}.
$$

Now $12R\le s<27R$, $b_*\le11R$, $Q=(q-p)/2^s$ odd.
Then $v_2(t)>s+b_*$ and $s-j\ge b_*$. By (26),
$$
 DA_* 2^s Q\equiv
  2dpW-p(D-J)A_*-2dpJ\rho\pmod{2^{s+b_*}}.                 \tag{29}
$$
Keep the indices with $s-j\le g_i=k-r_i<s+b_*$.
Digits above this window vanish in the congruence. For those
below it,
$$
 |2dX_i-2ct|\le2d\,2^{g_i}+|A_*|+2d<130\cdot2^{s-j}.
$$
Consequently the contribution below the window to $2dpW$
is represented modulo $2^{s+b_*}$ by a value of magnitude
less than $910\cdot2^s$. The other two right-hand terms of
(29) together have magnitude below $100\cdot2^s$, by
$J2^{b_*}\le2^s$, $|A_*|<2^{b_*-2}$ and $b_*>10$.

As in §13.2, there are at most $\binom{13R}R<2^{5.2R}$
ordered category lists including the two outside categories.
For any fixed $g_i$ in the window, each $X_i$ has at most
four choices since $|m-t\beta|<2^{b_*}$, giving at most
$2^{7.2R}$ window patterns. For each, divide (29) by $2^s$
to locate $DA_* Q$ modulo $2^{b_*}$ within distance 1024 of
a specified real centre. Thus at most 2050 residues of $A_*$
modulo $2^{b_*-h}$ are possible, each with at most 16 lifts
in the indicated range. Each fixes $m'$, allowing at most
$3J$ choices of $b$ even with $\rho$ free by (26), the bound
$0\le W\le(J-1)T$ and the spacing $p a$. The loss is at most
$$
     (11R+1)^2\cdot2050\cdot16\cdot3\cdot2^{8.2R}<2^{10R-1}.
$$
Both numerical comparisons hold at $R=48$ and the right-hand
side grows faster thereafter. Thus a triple survives. Finally
$\delta\equiv1\pmod7$ would give $S=6,2,0$ at the three
classes of $K$ as in Theorem 15, proving the assertion.

## 18. Two further complete prime bands

**Theorem 18.** All residual sums with $q<2^{44}$ have an
$M$-safe triple. Consequently
$$
             h(N,3)=5\cdot2^{N-1}\qquad(1\le N\le55).
$$

By Theorem 5 it remains to treat the two additional bands
$K=M-e=40,41$, for prime odd parts. Use exactly the verification
in §5 with [b40.txt](b40.txt) and [b41.txt](b41.txt). The sieve
now constructs odd primes below $2^{22}$, including for the
smaller bands where those with square too large are skipped.
This suffices for $q<2^{44}$. We have $10000q<2^{58}$,
the sieving products are below $2^{45}$ and the within-block
indices including overshoot are below $2^{23}$. In §5's
forward comparison the two extra bits give a bound of $2^{125}$
on the largest scaled term, still in signed 128 bits.

The result of the full check is as follows.

| $K$ | Primes in the open band | Supplementary rows |
|---:|---:|---:|
| 38 | 5,888,826,845 | 519 |
| 39 | 11,493,185,649 | 1,020 |
| 40 | 22,444,322,810 | 2,021 |
| 41 | 43,854,513,318 | 4,046 |

The replay command is `python3 -B verify_bands.py 38 41 4`.
The independent forward proof of the supplementary rows is
separate from the inverse search. The key calculation uses
`--keys` to write all $(B,q)$ left by the original G families,
without consulting any supplementary rows. Then `--table`
checks the rows and removes these keys as in §5. In addition
to the numerator mutations, deleting the first row from each
table is tested for an uncovered prime. Only the temporary
key list is needed between the two steps.

An exception now requires $e\ge13$ by Corollary 12 and
$K\ge42$ by the new bands, hence $M\ge55$. This proves the
claim using the earlier reductions.

## 19. A later return of the binary orbit

**Theorem 19.** For $N=M+1\ge50$ we have
$$
     h(N,3)<\frac{28}5 U-
        \max\{525000000000,\ 1001\sqrt U\}.
$$
More precisely for any counterexample sum with $\nu\ge5.5999$,
writing $E=2^e$ and $D=5.6U-n$, we must have
$$
                D\ge 2^{23} E,\qquad D>0.11958\,U/E.         \tag{30}
$$

Keep the first inequality from Corollary 4. This alone implies
the second for $M\le2e+14$. Suppose $M\ge2e+15$, $e\ge13$,
and take the least $t\ge e+1$ congruent to 2 modulo 3.
Use the witness of Theorem 3 with the new slope
$$
     \beta=5/14+A/2^t,\qquad
     A=\begin{cases}
      1/28 & t=e+1\text{ or }e+2,\\
      41/672 & t=e+3.
     \end{cases}
$$
We show it works if $\beta\nu>2$. The proof through $k=0$ is
unchanged. We have $\beta<0.35715$.

Let $f=\{T\beta\}$ for $k\ge1$. Before $t$ use the orbit
from §4 and add $A2^{k-t}$. There is no wrap. Starting at
$k=t$, in the first case the orbit is
$$
        13/28,\quad 13/14,\quad 6/7,\quad 5/7,\quad 3/7,
$$
then the last three repeat. In the second case it is
$$
       47/96,\quad 47/48,\quad23/24,\quad11/12,
             \quad5/6,\quad2/3,\quad1/3,
$$
then the last two repeat. Use
$$
            \theta=\beta+(T\beta-m')(\nu H-1/T)+\rho/T
$$
as in §4. For either other entry at most $x$, a positive
difference gives more than 1 by $f\ge1/3$. For a negative
difference and $k\ge5$, unless in the second case at
$t+1,t+2$, it gives at most
$0.35715-(5.5999-1/32)/14+1/32<0$.
At $1\le k\le4$ substitute $1-f>1/4,1/2,1/8,1/4$
respectively as in §4.

For an other-pair tie, again $m=\lfloor T\beta\rfloor$ is
necessary, and $f\ge2/3$ is impossible. Apart from $t$,
all remaining phases have $f\le0.43$ except possibly $t-3$.
Indeed before $t-3$ the last perturbation of $3/7$ is at most
$A/64$. Since $k\ge2$ for these low fractions,
$0.35715-0.07(5.5999-1/4)<0$ excludes $f\le0.43$.
At $t-3$ use $f\le335/768$ and
$0.35715-(49/768)(5.5999-1/2048)<0$.

At $t$ in the first case, $f-1/2=-1/28$ excludes $H\ge2$
and gives $\theta<0.16$ at $H=1$. As in Theorem 3,
$v_2(W)=e-1\le k-2$ and $j\ge e+13$, forcing
$\theta\ge(1-2^{e-1-j})/4>0.16$.

For the second case, at $k=t$ an other-pair tie gives
$\theta\le0.35715-(5.5999H-1/T)/96$. At $t+1,t+2$
the still possible small entry would be the third, with
$m'=m+1=\lceil T\beta\rceil$. Here replace 96 respectively
by 48 and 24, adding $1/T$ to the upper bound. Thus throughout
these cases $\theta<0.30$ and $H\le4$. At a reversal, $w=0$
by (2) for the reversing label and $a=1$, so $\rho$ is dyadic
of denominator at most $2H$ since $x=J$. This also holds for
direct ties. The identity
$$
               W=T b-m'n+J(m'+\rho)
$$
now gives $v_2(W)=k-4$. In fact $m'$ is a strict half-integer
at $t$ and the next two ceilings are its double and quadruple.
Thus $v_2(m'n)=k-4$ in all three cases, whereas $j\ge e+8$
makes the last term divisible by $2^{e+5}$.
With $z=k-4\le e+1$, every digit from index $z$ onwards
is at least $2^z\lfloor m/2^z\rfloor\ge5T/16$ by (1)
and nesting, since $m=\lfloor T\beta\rfloor\ge5T/16$.
Hence $\theta\ge(1-2^{z-j})5/16>0.30$. This finishes the
proof of safety.

A counterexample requires $\beta\nu\le2$, so
$$
 D/U\ge(14/5)A\nu/2^t
       \ge (41/1920)\,5.5999/E>0.11958/E .
$$
This proves (30). We have $2^{23}\cdot0.11958>1001^2$ and
$U/E=2^K\ge2^{42}$, with $0.11958\cdot2^{42}>525000000000$.
For $\nu<5.5999$ and $M\ge55$ the deficit already exceeds
$10^{-4}U$, more than the claimed savings. The exact values
in Theorem 18 suffice at $49\le M<55$.

## 20. Eliminating all the remaining slopes above five

**Theorem 20.** Let $e\ge12$ and $K\ge32R/5$, with
$R=e-2+2\lceil\log_2 e\rceil+30$ and $P_*=\lceil22R/5\rceil$. Any exceptional residual
sum must have
$$
      q=5\cdot2^K+\delta,\qquad 1\le\delta<2^{R+P_*},
      \qquad \delta\text{ odd}.                     \tag{31}
$$
Thus at every fixed valuation the candidates are confined to a
bounded interval **in integer units** above $5U$. In particular
the entire second alternative of (18) is eliminated. At
$K\ge10R$ Theorem 22 below also gives $q/2^K\bmod7\in\{1,3,4,5\}$.
The interval bound uses only the paper arguments, including
the general identities and estimates from §15. It needs none
of the finite tests or conclusions of Theorems 13–17. We write $s=v_2(q-1)$ throughout this section.

Use the first entry $a=2^e$, so that in the notation of §15
$p=D=r=1$, $F=e$. This choice has a special advantage. The
coefficient in the lifting argument is $q-2^v$ with $v$ the
number of inactive digits. It is odd as long as a single digit
is inactive. With no such digit, the only candidate slope
contribution analogous to (23) can be bounded modulo the odd
part of $q-1$.

Suppose $\delta\ge2^{R+P_*}$. Let $Y=2^{P_*}$ and take
$$
   b\equiv q\pmod a,\qquad
   B=b/q=2/5+\xi,\qquad 0\le\xi\le\eta=aY/q .
$$
There are at least $Y$ consecutive choices on the progression,
all giving positive triples. We have
$$
     \eta<2^{-R-36},\qquad \eta<2^{-30}(\nu-5)
$$
by $K\ge32R/5$, hence $K\ge2R+P_*$, and $R-e\ge36$. Use (24)–(25) with $X=1/(\nu tH)$,
$t=T/a$, $T\theta=W/J$.

### 20.1. Early reversals at the new scale

For $k<e$ the two other entries have valuation $k$.
Neither can equal $aJ$. For a tie between them, comparing
$k+1$ with the valuation of $n-aJ$ forces $k=e-1$ and $j>0$. When $j>0$
and $k=e-1$, a pair tie by (25) would have
$$
     T\theta=(B/2-m-1/2)/X+m+1/2.
$$
If $m\ge1$ the right side is even smaller than at $m=0$.
Here $X=2/(\nu H)<0.4$, so even at $m=0$ it is negative
and it decreases with $m$. At $j=0$ the valuation alone suffices.

For reversals $l\ge e-k$, because otherwise the line would
require $2^{e-k}\mid v$ while $0<v<2^{l+1}$ by §6.1.
Hence $X<1/5$ and
$tB\le0.201$ give $m=0$ and the reversing label must be $y$.
As in §15.1, $TH<16a^2$, $j>M-2e-4$ and we have
$$
  g=e-k,\quad b_1=l-g,\quad
  w\ne0,\quad z=v_2(w),\quad v=2^{g+z}v_o<2H,\quad
  Z=t-w/v,\quad v_o Z\in\mathbb Z .
$$
Indeed $tB\le(T+1)X$ bounds $TH$, so $k+l<2e+4$.
Thus $v_2(vy)\le l+k+1<e+j$, forcing $w\ne0$ and the
displayed form of $v$ with $v_o$ odd. Multiplying (24) by
$v_o$ now gives integrality of $v_o Z$ since it is dyadic,
$t(b-q)$ is divisible by $T$, $q$ is odd and $j-l-1>k$.
If $Z=0$ then $w/v=t$, $v\ge1/t$. The projection argument
of §10.1 gives $u/v\le t\cdot 2H/v\le2t^2H$, whereas (24)
requires $u/v\ge t(1-B)/X>2t^2H$.

Otherwise $P=\gcd(T,v_o Z)$ gives $T\theta\le P(1+T/J)$.
For $P=1$ we have the sharper $T\theta\le1$. Indeed if
$T>1$ then $W$ is odd, so $X_0$ in (1) is odd. Its rank
must be $k$, forcing all digits to be 0 or 1 since $m=0$.
At $T=1$ the trivial bound suffices.
We claim $2^{b_1-g}\le P/2$. Otherwise, since $B\nu>2$,
$$
    2P<tB/X\le 1+T\theta.
$$
This is impossible at $P=1$, and for $P\ge2$ use $T/J<1/4$.
Thus $v_o t\le(2^{b_1+1}-1)t\le P-t$. By (24),
$v_o Z=v_o t(1-B)+X(v_o/v)(vT\theta-u)$. The absolute
value of the parenthesis is at most $2HP(1+T/J)$ by
$|u|,|v-u|,v\le2H$ and the bound on $T\theta$. Consequently
$$
 |v_o Z|\le v_o t(1-B)+(2/\nu)P(1+T/J)
     \le 0.6(P-t)+0.4P(1+T/J)<P .
$$
The last strict inequality uses $P\le a$ and $J>a^2$.
This is a contradiction.

### 20.2. The phases with $j\ge R$

Let $k\ge e$. All reversal lines have $w_0=0$ in the
reversing label by (2). We have
$$
 W=tb-qm'+J(m'+\rho),\qquad
 T\theta=(tB-m')\nu tH+m'+\rho.                              \tag{32}
$$
Here $J\rho,2H\rho$ are integral as in §15.3, and
$|tB-m'|\le a/H$. At $j\ge1$ a pair tie is impossible
since $q-J$ is odd, so $m'$ is an integer.

Suppose $j\ge R$ and $t\eta\le2^{-20}$. If $m'\ge t$,
the expression for $T\theta$ is at most
$-0.599m'\nu tH+m'+1<0$. Otherwise take
$P=2^{v_2(t-m')}\le t$. The distance $|2t/5-m'|$ is
at least $P/5$ since $P$ divides both $t$ and $m'$.
Thus $|tB-m'|>0.199P$, $PH<6a$ and $J/(2H)>P$.
As $T>P$, (32) implies $v_2(W)=\log_2 P$. By (6),
$$
       0.995PtH-1<|T\theta-m'|\le P+TP/J .
$$
This excludes $tH\ge4$ by $J/a\ge2^{36}$. For $t=1$
we have $m'=0$, $P=1$, and as above $T\theta\le1$.
Yet $T\theta\ge B\nu H-1>1$.
At $t=2,H=1$, $m'=0$ gives $T\theta\ge4B\nu-1>7$,
again impossible. At $m'=1$ the value is at most
$$
        2-0.4\nu+4\xi\nu<0
$$
by the bound on $\eta/(\nu-5)$. This proves the short exclusions.

For $j\ge R$, $t\eta>2^{-20}$ we use §15.5. The interval
now has length $D_0=t\eta$ starting at $2t/5$, and
$t>2^{R}$. Take $C=2^{v_2(m')}$, infinite at 0,
$C_0=\max(1,J/(2H))$ and $P=\min(C,C_0,t)$.
The grid of $m'$ is in multiples of $P$, at distance
at least $P/5$ from $2t/5$. This excludes $P=t$.
Here $t\eta+a/H<t/5$, so the grid distance suffices
even at the left endpoint. For $P=C_0$ bound
$|tB-m'|$ by $E=2a/H$ as in §15.5. Otherwise $P=C<C_0,t$
gives $v_2(W)=\log_2 P$ by (32), since $J/(2H)>P$.
By (6) and (32) we may take $E=7P(1/t+a/J)/H$ as before.
The spacing is $\lambda=a/(\nu JH)$. Both estimates have
$\lambda\le E\le P/2^{30}$. Any event requires
$D_0+E\ge P/5$, so $D_0/P\ge1/1000$ still holds.
Use the sum at the end of the large-$j$ calculation in §15.5,
replacing $f$ there by $e$ and $30R$ by $R$.
It is below $1/4$ by $2^{R-e}\ge2^{28}e^2$.
This bounds the fraction lost in these phases.

### 20.3. The low bits and the remaining residue

Take $j<R$, $b_*=e+P_*-j-l+5$. As in §15.5,
$$
  0<|4t-10m'|H\le10a+10aY/(\nu J)<3aY/J.
$$
Thus $b_*\ge4$, $|4t-10m'|<2^{b_*-2}$, $j+l<R+P_*$ and
$v_2(t)=K-j-l>R$. Use the reduced representations of §10.3,
which minimize the sum of ranks for the same $W$. We have
$v_2(t)-b_*=K-e-P_*-5\ge R+31$.

Suppose exactly $p_0\ge0$ initial indices have $g_i=k-r_i$
at least $b_*$. In the congruence (32) modulo $2^{b_*}$
they disappear. For the remaining $j-p_0$ digits, record
rank increments from $k-b_*$ and then from the preceding rank,
with one bit for each zero increment. A zero increment gives
the selected ordinary endpoint of (1), while a positive
increment at $g_i=g$ necessarily gives
$$
         X_i=2^{g+1}\lfloor m/2^{g+1}\rfloor+2^g .
$$
This is the new midpoint. It still applies to the first
positive increment past $k-b_*$, by minimality with respect
to the true preceding rank. Thus all these functions preserve
congruences of $m$ modulo every power of two. There are at
most
$$
       3(24/5)^{j-p_0}(5/4)^{b_*}
$$
records. Indeed apply the group count of §10.3 at $z=4/5$.
Here $V=24/5$ and $G(z)=6$. The first retained increment,
if present, is positive with the single midpoint choice, even
at the reset. So the constant factor for a nonempty record is
at most $G(z)/(V-2)<3$. The total increment is at most $b_*$,
giving the factor $(5/4)^{b_*}$. For every fixed $m$ we can
use the reduction before recording any digits. The run length
restriction on the resulting records is independent of $m$.

For $p_0\ge1$ and fixed record, $m'-m$ and $\rho$, (32) determines at most
one residue of $m$ modulo $2^{b_*}$. Indeed if two arguments
first differ at bit $i<b_*$, the term $(q-J)m'$ differs at
that bit since $j\ge1$ and $q$ is odd. All retained digits
have even weights and cannot affect this difference, since
their unweighted values agree modulo $2^i$. This is the
odd-coefficient case of the lifting argument. There is at
most one lift by the bound on $|4t-10m'|$. With $m$ known,
only the first $p_0$ digits can vary. Their sum with weights
lies in $[0,(2^{p_0}-1)T]$, so by (32) at most $2^{p_0}$
candidates spaced by $a$ are lost.

For $p_0=0$ suppose first that $s\le R$. Each record
for fixed event data still determines at most one $m$, hence
one $b$. Indeed if $j>0$ the first rank is positive, so its
digit is a midpoint with $g=g_0$. If two values of $m$ differ
first at a bit below $g_0+1$, their digit at index zero
agrees modulo $2^{g_0+1}$. As in the previous paragraph the
odd term $(q-J)m'$ forces a contradiction at the differing
bit. Thus their difference is divisible by $2^{g_0+1}$.
Every digit then changes by precisely the difference in $m$
since all $g_i\le g_0$. Taking the difference in (32) gives
$t\mid(q-1)\Delta m$. At $j=0$ the same conclusion follows
immediately, including for a fixed half-integer event type.
Hence $2^{b_*}\mid\Delta m$ by $v_2(t)-s\ge b_*$.
The size bound again forces equality.

Since $J\rho$ and $2H\rho$ are integral, at most
$15\cdot2^{\min(j,l)}$ choices of $m'-m,\rho$ suffice.
Summing $(5/12)^{p_0}$ over $p_0\ge0$ costs less than 2.
The loss counted so far in §20.3 is bounded by
$$
 \begin{split}
 90(5/4)^{e+P_*+5}
   \sum_{j<R}(96/25)^j\sum_{l\ge0}2^{\min(j,l)}(4/5)^l
 &\le124(5/4)^{e+P_*+5}(768/125)^R\\
 &<Y/4 .
 \end{split}
$$
Indeed the inner sum is at most $7(8/5)^j$ by splitting at
$l=j$. Use $630/(768/125-1)<124$, $e\le R-36$,
$(5/4)^{27/5}(768/125)<2^{22/5}$ and $124(5/4)^{-31}<1/4$.
Rounding $22R/5$ up only decreases the ratio to $Y$.

It remains to consider $p_0=0$ when $s>R$. In this case
(32) gives
$$
      tb=(q-1)m'+E_*,\qquad
      E_*=\sum_{i<j}2^i(X_i-m')-J\rho,\qquad
      |E_*|<2^{b_*+j+1}.                                     \tag{33}
$$
Indeed $|X_i-m'|\le2^{g_i}+1$ and $g_i<b_*$. Set
$L=(q-1)/2^s$. Since $5\cdot2^K\le q-1<5.6\cdot2^K$ we
have $s\le K$ and $L\ge5$. When $E_*=0$, $L$ divides
$b$ even if $m'$ is a half-integer. Across all phases this
costs a fraction at most $1/5+1/Y$ by the oddness of $L$.

For $E_*\ne0$, note that
$$
       v_2(t)\ge b_*+R+31>b_*+j+1 .
$$
Both summands of $tb-(q-1)m'$ are divisible by
$2^{\min(v_2(t),s-1)}$, allowing for half-integers.
Since $0<|E_*|<2^{v_2(t)}$, this gives $2^{s-1}\mid E_*$. For each $j,l$ there are fewer than
$2^{b_*+j+3-s}$ nonzero possibilities. Each fixes $b$ modulo
$L$ since $t$ is invertible there. The fraction lost is at most
$$
 2^{b_*+j+3-s}(1/Y+1/L)
 \le 2^{e+8-s}+2^{e+P_*+8-K}
 \le 2^{e+9-R}.
$$
There are at most $6R^2$ pairs $j,l$. Since
$2^{R-e}\ge 2^{28} e^2$ and $R\le4e$, this costs less
than $1/8$. Together the losses are strictly below one.
This proves Theorem 20.

## 21. Additional strips at the upper end

**Theorem 21.** For $42\le K\le52$, every residual sum with
$$
                0<(28/5)2^K-q\le2^{36}
$$
has an $M$-safe triple, uniformly in $e$. Consequently
$$
      h(N,3)<\frac{28}5 U-\max\{2^{49},1001\sqrt U\}
               \qquad(N\ge51).
$$

It suffices to cover prime $q$. We repeat §§5 and 18 with two
changes to the sieve, keeping a superset of the primes. With
$B=2^K$, $E=\lfloor(28B-1)/5\rfloor$, replace the even left
boundary $5B$ by $E-(E\bmod2)-2^{36}$, leaving the right end
unchanged. This includes every odd value in the strip and
possibly one extra odd value below it. Stop sieving at $2^{18}$.
Each prime in the strip survives since it is larger than
every sieving prime. Test all survivors against the exclusion
lists from G, then check a supplementary row for each remaining
key using [upper.txt](upper.txt). Only for actual primes do we
invoke the sufficiency of G's tests. The supplementary verifier
checks coprimality with $a$ itself.

For the new angular comparisons use the interval with endpoints
$\lfloor 2^{37}q/B\rfloor$ and $\lfloor 2^{37}q/B\rfloor+1$
in units of $2^{-37}$. This encloses the true ratio and keeps
both scaled endpoints below $2^{40}$, so §5's bounds suffice.
The congruences use the exact $q,B$. The quantities $q<2^{55}$,
$28B$, the block words and indices, and $bB$ for any excluded
residue $0\le b<2048$ fit the same types as before. Products
$10000q$, $2^{37}q$ and the subtraction $q-Bb$ for the new
chain tests are taken in signed 128-bit arithmetic.

The independent sieve and forward check give these results.
The middle column counts survivors before testing any of G's
rows, including possible composites.

| $K$ | Sieve survivors | Supplementary rows |
|---:|---:|---:|
| 42 | 3,088,864,405 | 8 |
| 43 | 3,101,801,606 | 9 |
| 44 | 3,111,261,930 | 7 |
| 45 | 3,117,818,795 | 19 |
| 46 | 3,121,707,744 | 17 |
| 47 | 3,123,286,187 | 11 |
| 48 | 3,122,825,770 | 4 |
| 49 | 3,120,549,082 | 11 |
| 50 | 3,116,684,213 | 15 |
| 51 | 3,111,398,097 | 10 |
| 52 | 3,105,211,502 | 10 |

Run `python3 -B verify_bands.py 42 52 4` for the complete
calculation. The inverse search gave 121 rows. As in §18 the
verifier enumerates the keys independently of the supplement.
Increasing its first numerator by one gives a chain collision,
and deleting the first row leaves an uncovered key.

An exceptional sum now has $e\ge13$, $K\ge42$. Up to $K=52$
the new strips give $5.6U-n>2^{36+e}\ge2^{49}$. Above this
range use (30) to get $5.6U-n>0.11958\cdot2^{53}>2^{49}$
if $\nu\ge5.5999$. Otherwise the deficit exceeds
$10^{-4}\cdot2^{66}>2^{49}$. The lower endpoint $5U$ has
deficit $0.6U>2^{49}$ for $M\ge50$. Combining with Theorem 19
proves the bound.

## 22. Moving the residue restriction down to $K=10R$

**Theorem 22.** For $e\ge12$, $K\ge10R$, any exceptional
residual sum satisfies
$$
        1\le\delta<2^{\lceil27R/5\rceil},\qquad
        S=q/2^K\bmod7\in\{1,3,4,5\}.
$$
In particular $\delta\not\equiv1\pmod7$.

By Theorems 17 and 20 take $10R\le K<55R$ and
$1\le\delta<2^{6R}$, so $\nu<5+2^{-40}$. We may assume
$q$ prime. Suppose $S=2$ or 6, so $\delta\ne7$. Put
$s=v_2(q-7)=v_2(\delta-7)<6R$.

Use the first two rows of §15 with $Y=2^{8R}$. Then
$\eta=paY/(Dq)<2^{-R-36}$, since $F=e-h$, $h\ge3$.
The proofs in §§15.1–15.4 apply as written. In particular
$K\ge10R$ gives $j>4F+100$ at the local tests, and
$t\eta\nu tH/p<2^{42-R-36}$ there. For $j\ge R$ and
$t\eta>2^{-20}$ we have $t>2^R$. In the first half of
§15.5 replace $30R$ by $R$ in the minimum exponent for $t$
and in the sum. We still have $t\eta+2a/H<t/976$ and
$E/P\le2^{-30}$ there. The loss is below $1/2$ by the
same geometric sums.

For $j<R$ set
$$
 b_*=F+8R+10-j-l .
$$
By §15.5,
$$
 0<|2ct-2dm'|H\le4da+2dp aY/(\nu J)<256aY/J.
$$
Thus $|2ct-2dm'|<2^{b_*-2}$, $b_*\ge3$, $j+l<9R$,
and $v_2(t)=K+h-j-l>b_*+R$.

### 22.1. A short run of exceptional coefficients

Use the least ranks as in §20.3. Write $g_i=k-r_i$ and
$d_i=\min(b_*,g_i+\epsilon_i^*)$ where $\epsilon_i^*=1$ for
a positive rank increment and zero otherwise. Before truncation
this counts the bits discarded in computing the digit as a
function of $m$, using the midpoint formula at a positive
increment. These counts are nonincreasing, since among equal
ranks only the first can be a midpoint. Set $d_i=0$ for
$i\ge j$. We first count all cases with
$$
        s\le2R\qquad\text{or}\qquad d_{h-1}-d_h\le2R .
$$

As in §20.3 let $p_0$ count the initial $g_i\ge b_*$,
so the corresponding digits vanish modulo $2^{b_*}$.
For each record of the remaining increments and bits, all
$d_i$ are fixed. At fixed $m'-m,\rho$, reduce (26) modulo
$2^{b_*}$. The number of residues of $m$ is at most
$2^{14+2R}$. Here is the lifting argument in detail.

* Below position $d_h$, if the interval is nonempty then
  $j>h$ and the first $h+1$ digits are constant modulo
  $2^{d_h}$ for the fixed record. The potentially unrecorded
  digits are zero there. If two inputs differ first at a bit
  $i<d_h-h$, their right sides in
  $tb=(Dq-pJ)m'+pW-pJ\rho$ differ at bit $i+h$, because
  $v_2(Dq-pJ)=h$ and all later digits preserve congruences
  and carry weights divisible by $2^{h+1}$. Thus at most
  $2^h$ choices of these low $d_h$ bits are possible.
* From $d_h$ to $d_{h-1}$ the coefficient for differences
  agreeing below the start of the run is $Dq-p2^h$ as in
  §11.1. For midpoint digits the discarded bits have been
  included in $d_i$, so active digits change by the input
  difference exactly and inactive digits are constant modulo
  the end of the run. We lose at most
  $\min(h+s,d_{h-1}-d_h)\le h+2R$ bits.
* On all higher runs the coefficients $Dq-p2^v$, $0\le v<h$,
  cost at most $\sum_{v<h}v\le6$ bits in total.

This proves the residue bound since $h\le4$. Each residue lifts
at most once by the size bound for $2ct-2dm'$. Given a lift,
at most $2^{p_0}$ candidates are lost by the same range and
spacing calculation as in §20.3, with both the coefficient of
$W$ and the candidate spacing multiplied by $p$.

Put $z=8/9$. The rank record count is at most
$10^{j-p_0}z^{-b_*}$ since $G(z)=10$. There are at most
$87\cdot 2^{\min(j,l)}$ choices of event data by
$pJ\rho,2Hp\rho\in\mathbb Z$. Summing over $p_0$ costs a
factor at most $5/4$. The loss in this case is bounded by
$$
 \begin{split}
 87(5/4)2^{14+2R}z^{29-9R}
   \sum_{j<R}(10z)^j\sum_{l\ge0}2^{\min(j,l)}z^l
 &\le 87(5/4)2^{14+2R}z^{29-9R}\,
       \frac{11(20z^2)^R}{20z^2-1}\\
 &<Y/8 .
 \end{split}
$$
Indeed $F+8R+10\le9R-29$, and for the inner sum the
multiplier of $(2z)^j$ is at most
$1/(2z-1)+1/(1-z)<11$. The final ratio to $Y$ is bounded
by $2^{16}(20z^{-7}/64)^R$, less than $1/8$ at 48 and
decreasing.

### 22.2. A long run

Now $s>2R$ and $z=d_{h-1}>d_h+2R$, reusing $z$ as an
integer. Here $j\ge h$. Fix the ranks and ordinary endpoint
bits of the first $h$ digits. There are at most
$[2(k+1)]^h\le(114R)^4$ choices since $K<55R$.
All these $g_i$ are at least $z-1$. Group $m$ by
$\lfloor m/2^{z-1}\rfloor$, so the first $h$ digits are
fixed within each group. For fixed $m'-m$ there are at most
$2^{b_*-z+2}$ groups by $|2ct-2dm'|<2^{b_*-2}$.

Rewrite (26) as
$$
 tb=D(q-p)m'+p\sum_{i<h}2^iX_i+E_*,
 \qquad E_*=p\sum_{h\le i<j}2^i(X_i-m')-pJ\rho.
$$
All $g_i$ in the last sum are at most $z-2R$ because
$d_h<z\le b_*$. Thus $|E_*|<2^{j+z-2R+5}$ by (1).
Also $E_*$ is divisible by $2^w$, $w=\min(s,z-1)$,
by the displayed identity, even for half-integral $m'$.
This gives at most $1+2^{j+z-2R+6-w}$ possibilities.

Within each group and for fixed $E_*$, the congruence
modulo $t$ forces differences of $m$ to be multiples of
$2^{\max(0,v_2(t)-h-s)}$. There are at most
$1+2^{z+s+h-v_2(t)}$ choices, each determining $b$.
This estimate uses no record for the remaining digits and
does not require fixing $\rho$.

To check the total, write
$$
 A=F+10-j-l-z,\qquad B=j+z-2R+6-w,\qquad C=z+s-K+j+l .
$$
The fraction lost per fixed $j,l,m'-m$ and first $h$ choices
is at most $4\cdot2^A(1+2^B)(1+2^C)$, dividing by $Y$.
Each of $A,A+B,A+C,A+B+C$ is at most $e+7-2R$.
For $A$ use $z>2R$, for $A+B$ use $w\ge2R$, and for
$A+C$ use $K-s>4R$. For the last sum, if $w=s$ use
$j+z\le F+8R+10$, and if $w=z-1$ use $j<R$ and $K-s>4R$.
The total fraction is therefore at most
$$
        27R^2(114R)^4\cdot16\cdot 2^{e+7-2R}<1/8 .
$$
Use $e\le R-36$ and compare at $R=48$, after which the
exponential dominates each successive increase in $R^6$.
This leaves a safe candidate, a contradiction. The conclusion
on $\delta\bmod7$ follows just as in Theorem 17.
