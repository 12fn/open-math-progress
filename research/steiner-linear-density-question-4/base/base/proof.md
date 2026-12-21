# Cyclic block avoidance in Steiner triple systems

Write $L_c(v)$ for the maximum cyclic goodness over Steiner triple systems
of order $v$ and cyclic orderings. A Steiner triple system (STS) consists
of triples on a point set, with each unordered pair of distinct points
in exactly one triple. Identify points with positions modulo $v$ by any
given ordering. Cyclic $k$-goodness means that none of the windows
$s,s+1,\ldots,s+k-1$ contains a whole triple. We take $v\equiv1,3\pmod6$.

**Theorem.** For each admissible $v\ge37$,
$$
 U(v)-2\le L_c(v)\le U(v),\qquad
 U(v)=\left\lfloor\frac{5v+19}{18}\right\rfloor.
$$
In particular
$$
 L_c(18t+7)=5t+3\quad(t\ge2),\qquad
 \lim_{\substack{v\to\infty\\v\equiv1,3\pmod6}}L_c(v)/v=5/18.
$$
We first prove the universal upper bound and the exact progression.
Section 3 supplies the other constructions and proves the limit.
All intervals below are inclusive integer intervals.

## 1. The upper bound

Let $H=(v-1)/2$. The three clockwise gaps of a triple, sorted as
$a\le b\le c$, are positive integers summing to $v$. The shortest
containing window has $v-c+1=a+b+1$ positions. The complementary
arc of a largest gap gives this many, counting both endpoints. Conversely
trim a containing window at both ends to points of the triple. The arc
omitted from last to first is a gap, so at least $v-c$ steps remain.
Since $2b\le v-1$, the shorter distances on the three pairs are
$a,b,d$ with $d=\min(c,a+b)\ge b$.

Put $v=18t+r$, $t\ge2$, $0\le r<18$, and set
$$
 K=\lfloor(5v+19)/18\rfloor+1,\quad M=H-2t,\quad
 B=4M-2t,\quad C=B-6t=4M-8t.
$$
Here $C>0$ since $M\ge7t$. We have $t<K\le M$ by substitution
(see table below), and $K\le(5v+37)/18\le v/3$.
Give a pair of shorter distance $i$ weight
$$
 w(i)=\begin{cases}
 \max(-C,6i-B)& i<K,\\
 \max(C/2,2B-6i)& i\ge K.
 \end{cases}
$$

In a cyclically $K$-good ordering each block has $a+b\ge K$, while
$c\ge v/3\ge K$. Thus $d\ge K$. If $b\ge K$, the pairs at $b,d$
each weigh at least $C/2$, and the other pair weighs at least $-C$.
If $b<K$, the sum of weights is at least
$(6a-B)+(6b-B)+(2B-6d)=6(a+b-d)\ge0$.

Yet $6t-B=-C$ and $2B-6M=C/2$, so summing first on $[1,t]$,
then $[t+1,K-1]$, $[K,M]$, and $[M+1,H]$ gives
$$
\begin{aligned}
 S&=\sum_{i=1}^H w(i)\\
  &=-Ct+(K-1-t)(3(t+K)-B)\\
  &\qquad +(M-K+1)(2B-3(K+M))+(H-M)C/2.
\end{aligned}
$$
The two constant portions cancel. Substituting
$M=7t+(r-1)/2$ and $B=26t+2(r-1)$ yields

| $r$ | $K-5t$ | $S$ |
|---:|---:|---:|
| 1 | 2 | $-12(t-1)$ |
| 3 | 2 | $-2(t-1)$ |
| 7 | 4 | $-18t$ |
| 9 | 4 | $-8t-4$ |
| 13 | 5 | $-6t-6$ |
| 15 | 6 | $-14t-16$ |

Each distance $1\le i\le H$ occurs on exactly $v$ pairs. Indeed
$\{s,s+i\}$ runs through them without repetition since $2i<v$.
Summing the block inequalities counts every pair once by the STS
property. This gives $0\le vS<0$, a contradiction. Longer good
windows would also imply $K$-goodness. The argument used no
automorphism hypothesis.

## 2. Attainment on the progression

For odd $v$ it suffices to give triples (starters) whose pair distances,
with multiplicities, partition $[1,H]$. Develop each starter by all
$v$ translations. Each starter pair covers exactly once all pairs of
its distance, as just proved, so all pairs are covered exactly once,
including multiplicities. Thus the developed triples are distinct
and form an STS. Translations preserve goodness. For a triple having
a pair at distance at least $k$, every containing window takes at
least $k$ steps, so this triple is safe for cyclic $k$-goodness.

Let $v=18t+7$, so $H=9t+3$ and $M=7t+3$. For $0\le j\le2t$ use
$\{0,x,x+y\}$ where
$$
 x=t+1+j,\qquad y=3t+2+((j+t)\bmod(2t+1)).
$$
The $x$ and $y$ values respectively exhaust $[t+1,3t+1]$ and
$[3t+2,5t+2]$ without repetition. For $0\le j\le t$ the sum
is $5t+3+2j$. For $j=t+1+h$, $0\le h<t$, it is $5t+4+2h$.
Thus the sums partition $[5t+3,M]$. All these numbers are at most
$H$, hence are the actual shorter distances. Each starter has a
distance at least $5t+3$.

We record the endpoint construction also for use at other orders.
For any positive $s$ with $H>3s$, put $N=H-2s$. There are pairs $(a_i,b_i)$ with $b_i-a_i=i$ for $1\le i\le s$
partitioning $[1,2s]$ when $s\equiv0,1\pmod4$, and
$[1,2s-1]\cup\{2s+1\}$ when $s\equiv2,3\pmod4$.
This is the content of the
[Skolem and hooked Skolem existence theorems, 2.1–2.2](https://arxiv.org/pdf/1303.3421#page=3).
The appendix gives explicit formulas and a verification.
Use starters $\{0,i,N+b_i\}$. Their differences before folding
are $i,N+a_i,N+b_i$. The only possible value exceeding $H$ is
$H+1$, which occurs once in the hooked case in place of $H$.
Its shorter distance is $v-(H+1)=H$. Thus the distance multiset
is exactly $[1,s]\cup[N+1,H]$, each once, with two distances at
least $N+1$ per starter.

Apply this with $s=t$ and $N=M$. Together the starters give a
cyclically $(5t+3)$-good STS. Section 1 gives the matching upper
bound. The upper bound divided by $v$ and the attained ratios on
this progression both tend to $5/18$, proving the limsup assertion.

## 3. Uniform lower bound and the full limit

In fact for every admissible $v\ge37$,
$$
 \boxed{\lfloor(5v+19)/18\rfloor-2\ \le\ L_c(v)\ \le \lfloor(5v+19)/18\rfloor.}
$$
This answers [Blackburn–Etzion, Question 5](https://arxiv.org/pdf/2001.09103#page=36)
through all admissible orders.

The endpoint starters from Section 2 allow a fixed number of changes
in the middle distances. We use $s=t$ except at $r=1$, where $s=t-1$.
In particular $s\ge1$ and $H>3s$. Put $N=H-2s$. When $3\mid v$,
reserve $q=v/3$ and include exactly the $q$ cosets of
$\{0,q,2q\}$. They cover precisely the pairs at distance $q$, once
each. Indeed the endpoints of such a pair belong to the same coset,
and any two members of one coset have that distance. In all cases
it remains to partition the multiset
$$
 T=[s+1,N]\ \text{ with }q\text{ deleted if }3\mid v.
$$
The thresholds $k$ below satisfy $k\le N+1$ and, where applicable,
$s<k\le q\le N$, directly from $t\ge2$. Thus the endpoint starters
and cosets are safe.

### A family of rows

Write $(x,y,z)$ for the distances of a starter $\{0,x,x+y\}$
with $1\le x,y,z\le H$ and either $z=x+y$ or $z=v-x-y$.
We ensure $z\ge k$.

For $e\in\{0,1\}$ and $0\le j\le 2t$ put
$$
 l=(j+t+e)\bmod(2t+1),\qquad m=3t-j-l,\qquad
 X=s+1,\quad Y=s+2t+2+g,\quad Z=X+Y+t.
$$
Each of $j,l,m$ runs through $[0,2t]$ once. For $e=0$ this follows
for $m$ from the two parities of $j+l-t$ in Section 2. For $e=1$
the pairs $(j,l)$ exchange coordinates with the pairs for $e=0$,
since $t+1\equiv-t\pmod{2t+1}$. Choose $(u,w)$ according to
the type and let $p$ be the unused coordinate.

| Type | $u$ | $w$ | $p$ |
|---|---|---|---|
| A | $j$ | $m$ | $l$ |
| B | $j$ | $l$ | $m$ |
| C | $m$ | $l$ | $j$ |

Take the rows
$$
 R_j=(X+u,\ Y+w,\ Z+2t-p).
$$
The third entry equals the sum of the first two, since $u+w+p=3t$.
Before making changes, the entries taken with multiplicity form
$$
 F=[X,X+2t]+[Y,Y+2t]+[Z,Z+2t],
$$
where $+$ denotes multiset addition. These intervals may overlap.
Case numbers indicate $r=v\bmod18$. In the table, E means $t=2n$, O means $t=2n+1$. In case 9E use
$n\ge3$ for now. Omit the indicated indices $J$.

| Case | Type | $g$ | $e$ | $k-5t$ | $J$ |
|---|---|---:|---:|---:|---|
| 1 | C | $-2$ | 1 | 0 | $t-1,t,2t$ |
| 3 | A | $-2$ | 1 | 1 | $2t$ |
| 7 | B | 0 | 0 | 3 | none |
| 9E | A | $-2$ | 1 | 1 | $n-2,n,2n,3n,4n-2,4n$ |
| 9O | A | 0 | 0 | 2 | $0,n+1$ |
| 13E | A | 0 | 0 | 3 | $n$ |
| 13O | A | 1 | 0 | 4 | $n$ |
| 15E | B | 0 | 0 | 3 | $0,n,n+1,3n+1$ |
| 15O | B | 0 | 0 | 3 | $0,n+1,3n+2,3n+3$ |

The displayed indices are strictly increasing in $[0,2t]$.
We have $Z\ge k$ except in case 1, where $Z=5t-1$ and the unique
index attaining $Z$ is $j=2t$, omitted. The remaining rows therefore
have third entry at least $k$.

### Replacements and verification

Insert the following rows. Each has $z=x+y$ except the last row in
each of 1, 9E, 13E, 15E and 15O, which has $x+y+z=v$.
In particular all third entries are at least the indicated $k$,
by substitution of $t$ and $n$.

| Case | Inserted rows |
|---|---|
| 1 | $(t,5t-1,6t-1)$, $(t+1,6t,7t+1)$, $(4t-1,7t,7t+2)$ |
| 3, 7 | none |
| 9E | $(3n-1,11n+2,14n+1)$, $(3n+1,10n,13n+1)$, $(4n+1,8n,12n+1)$, $(5n+1,6n-1,11n)$, $(6n+4,8n-1,14n+3)$, $(8n+3,14n+2,14n+4)$ |
| 9O | $(2n+2,8n+5,10n+7)$, $(3n+3,11n+8,14n+11)$ |
| 13E | $(3n+1,11n+3,14n+4)$, $(8n+2,14n+5,14n+6)$ |
| 13O | $(3n+2,11n+10,14n+12)$, $(6n+5,8n+8,14n+13)$ |
| 15E | $(2n+1,12n+3,14n+4)$, $(3n+1,7n+2,10n+3)$, $(3n+2,9n+2,12n+4)$, $(5n+2,9n+3,14n+5)$, $(8n+2,14n+6,14n+7)$ |
| 15O | $(2n+2,12n+9,14n+11)$, $(3n+3,7n+5,10n+8)$, $(5n+4,7n+6,12n+10)$, $(5n+5,9n+7,14n+12)$, $(8n+6,14n+13,14n+14)$ |

Here is a multiset check. In each row the signed difference $T-F$
is the positive column less the negative column. It is also the
multiset of inserted entries less the entries of the omitted rows.
For the first calculation cancel common intervals using $X,Y,Z$.
For the second use $l=j+t+e$ for $j\le t-e$ and $l=j-t+e-1$
otherwise, and cancel equal entries. A dash is empty.

| Case | Positive | Negative |
|---|---|---|
| 1 | $[7t,7t+2]$ | $3t-1,3t,5t-1$ |
| 3 | – | $3t,3t+1,q$ |
| 7 | – | – |
| 9E | $[7t+2,7t+4]$ | $3t,3t+1,q$ |
| 9O | $7t+4$ | $q$ |
| 13E | $[7t+4,7t+6]$ | – |
| 13O | $3t+2,7t+5,7t+6$ | – |
| 15E, 15O | $[7t+4,7t+7]$ | $q$ |

For example in 9E the omitted rows are
$$
\begin{array}{rrr}
 3n-1&8n+3&11n+2\\
 3n+1&8n-1&11n\\
 4n+1&10n&14n+1\\
 5n+1&8n&13n+1\\
 6n-1&6n+4&12n+3\\
 6n+1&6n&12n+1 .
\end{array}
$$
All their entries except $6n,6n+1,12n+3$ reappear in the insertions,
which add $14n+2,14n+3,14n+4$. The original intervals were
$[t+1,3t+1],[3t,5t],[5t+1,7t+1]$, exactly accounting for the
overlap, the reserved $q=12n+3$ and the three missing top entries.
The multiset equalities in every case give precisely $T$, so all
entries used are valid shorter distances, with no repetition.

For 9E at $t=2,4$ replace the entire middle construction by these
pairs $(x,y)$ with $z=\min(x+y,v-x-y)$.

| $t$ | Pairs | Third entries in order |
|---|---|---|
| 2 | $(5,9),(3,8),(6,7),(10,17),(4,12)$ | $14,11,13,18,16$ |
| 4 | $(5,19),(6,15),(7,23),(11,14),(8,20),(10,12),(9,17),(13,16),(18,31)$ | $24,21,30,25,28,22,26,29,32$ |

These exhaust $[3,18]$ minus 15 and $[5,32]$ minus 27 respectively,
with third entries at least $5t+1$.

Developing all the ordinary starters and including the cosets when
applicable now gives cyclically $k$-good systems. Comparing the
$k-5t$ column with $K-5t$ in Section 1 gives $K-3\le k\le K-1$,
proving the boxed bounds. Besides case 7 we obtain equality at
$r=3$ and at $r=13$ for odd $t$. Dividing both bounds by $v$ proves
$$
 \lim_{\substack{v\to\infty\\v\equiv1,3\pmod6}}\frac{L_c(v)}v
 =\frac5{18}.\qquad\square
$$

## Appendix. Explicit position pairs

Here is a self-contained way to supply Section 2's position pairs,
so even the classical existence results can be dispensed with.
For $s=1,2,3$ use, respectively,
$$
 ((1,2)),\qquad ((1,2),(3,5)),\qquad ((2,3),(1,4),(5,7)).
$$
Write $s=4a+b$, $0\le b\le3$, $a\ge1$. A run $(x,y,L)$
gives the pairs $(x+j,y-j)$ for $0\le j<L$, allowing empty runs.
Add two single pairs as shown, then index every pair by its difference.

| $b$ | Four runs | Two single pairs |
|---|---|---|
| 0 | $(a+1,3a-1,a-1)$, $(5a+1,7a-2,a-1)$, $(2,4a-1,a-1)$, $(4a,8a,a+1)$ | $(1,2a),(3a,7a-1)$ |
| 1 | $(a+2,3a,a-1)$, $(5a+3,7a+2,a)$, $(1,4a,a)$, $(4a+2,8a+2,a)$ | $(a+1,5a+2),(2a+1,4a+1)$ |
| 2 | $(a+3,3a+2,a)$, $(5a+4,7a+4,a)$, $(1,4a+3,a+1)$, $(4a+4,8a+3,a-1)$ | $(a+2,5a+3),(6a+4,8a+5)$ |
| 3 | $(a+2,3a+3,a+1)$, $(5a+5,7a+5,a)$, $(1,4a+3,a)$, $(4a+4,8a+5,a)$ | $(a+1,5a+4),(6a+5,8a+7)$ |

To verify the positions, the two intervals of a run are
$[x,x+L-1]$ and $[y-L+1,y]$. Number the runs 1 through 4
and denote their intervals by $P_i,Q_i$. In every row the order
of these intervals, ignoring the single pairs, is
$P_3,P_1,Q_1,Q_3,P_4,P_2,Q_2,Q_4$.
Substitution gives the following missing positions in $[1,2s+h]$,
where $h=0$ for $b=0,1$ and $h=1$ otherwise. For differences each
run gives $[y-x-2L+2,y-x]$ in steps of two. The right column
lists the missing differences in $[1,s]$. Equivalently, in the four
runs combine the two odd progressions and the two even ones.

| $b$ | Positions outside runs | Differences outside runs |
|---|---|---|
| 0 | $1,2a,3a,7a-1$ | $2a-1,4a-1$ |
| 1 | $a+1,2a+1,4a+1,5a+2$ | $2a,4a+1$ |
| 2 | $a+2,5a+3,6a+4,8a+4,8a+5$ | $2a+1,4a+1$ |
| 3 | $a+1,5a+4,6a+5,8a+6,8a+7$ | $2a+2,4a+3$ |

The single pairs fill exactly these differences and all listed positions
except $2s$ in the hooked cases. The four runs have $s-2$ pairs
altogether, which also rules out repetition.
