# The minimum ordinary Sombor index of benzenoid systems

## 1. Statement and answer

We use the standard benzenoid convention of Chen, Wu and Li, [MATCH 94 (2025), 263–285](https://match.pmf.kg.ac.rs/electronic_versions/Match94/n1/match94n1_263-285.pdf), pp. 264–265, 272 and 278–282. Here is **Conjecture 1, p. 281**, with the mathematical typesetting normalized.

> If $H_1 \in HS_h$ with $`n_i(H_1)<2h+1-\lceil\sqrt{12h-3}\rceil`$, then there exists an $H_2\in HS_h$ with $n_i(H_2)>n_i(H_1)$ such that $`SO(H_2)<SO(H_1)`$.

It is false. In fact the following gives an exact rule for all $h\ge2$. Set

```math
S=\lceil\sqrt{12h-3}\rceil,\qquad
C(s)=\lfloor(s^2+3)/12\rfloor,\qquad
T(j)=\sum_{i=1}^j\lceil i/6\rceil,\qquad
B(D)=\max\{j\ge0:T(j)\le D\}.
```

Our capital $B(D)$ is a numerical function, distinct from the paper's number of unweighted bays $B(H)$. Put $q=2\sqrt{13}-5\sqrt2>0$, $\lambda=11+2\sqrt{26}$ and define

```math
M(d)=B(C(S+d)-h)-\lambda d.
```

**Theorem.** Maximize $M(d)$ over nonnegative integers $`220d<S`$. The winner $`d_*`$ is unique. The minimizing systems are exactly those with

```math
n_i=2h+1-S-d_*,\qquad b=B(C(S+d_*)-h),
```

where $b$ counts perimeter edges with both ends of degree three. These parameters are realized. All minimizers have interval intersections with rows in each of the three lattice directions. The minimum is

```math
9\sqrt2 h+12\sqrt2-6\sqrt{13}+q(\lambda S-M(d_*)).
```

Conjecture 1 holds at $h$ iff $`d_*=0`$. Its first failure is $7905$ and its last success is $159166$. In particular it fails for all sufficiently large sizes. Moreover

```math
d_* = \left(\frac{\lambda}{\sqrt{\lambda^2-1}}-1\right) S+O(S^{1/3}).
```

This order of error is attained in the worst case in each sufficiently large fixed-$`S`$ block.

The maximum-interior bound is due to Harary and Harborth. **Cruz, Gutman and Rada** ([2021](https://doi.org/10.1016/j.amc.2021.126018), credited also on p. 282 of Chen–Wu–Li) have uniqueness at $h=3k(k-1)+1$. **Cruz, Duque and Rada** ([2022](https://doi.org/10.1016/j.amc.2021.126798), Theorem 4.4 and Procedure 5.1) already give the maximum of $b$ on the $d=0$ level and a construction. Indeed for $D=C(S)-h$ and $w=\lfloor\sqrt{D/3+1/4}-1/2\rfloor$, $T(6w)=3w(w+1)$, so $B(D)=3w+\lfloor D/(w+1)\rfloor$. We give independent arguments to cover the comparisons **between** levels.

## 2. Graph and lattice accounting

A system is a finite 2-connected plane graph with congruent hexagons as its bounded faces, in the ordinary regular honeycomb geometry of benzenoids. This convention matters. Arbitrary distorted hexagonal tilings would not give the degree and lattice identities in the question. Every edge borders a bounded face and the outer face has a simple boundary. The bounded faces form an edge-connected disk (join interior points by a path in the disk avoiding vertices). Propagating a regular hexagon across a shared side forces the honeycomb. Conversely an edge-connected hole-free patch gives such a graph. Its boundary is a single cycle since at a honeycomb vertex any two cells share an edge, and its graph is 2-connected by adjoining face cycles along edges in a spanning-tree order. Deleting any vertex leaves each such union connected.

The centers have integer coordinates in a unit basis at $60^\circ$, with neighbor differences $\pm(1,0),\pm(0,1),\pm(1,-1)$. Normalize area by the determinant of this basis. Write $2s$ for the number of perimeter edges. By cell-edge incidence and Euler, the graph has $3h+s$ edges and $2h+s+1$ vertices. Thus $n_i=2h+1-s$. Interior vertices have degree three. The perimeter has $s-3$ vertices of degree three and $s+3$ of degree two by the degree sum. Internal edges always have two degree-three ends. Counting along the cycle gives

```math
(m_{22},m_{23},m_{33})=(6+b,\ 2(s-3-b),\ 3h-s+b).
```

In particular $r=m_{23}/2=s-3-b$ in the paper. Summing $\sqrt{d_u^2+d_v^2}$ over edges gives

```math
SO=9\sqrt2 h+12\sqrt2-6\sqrt{13}+q(\lambda s-b).
```

Indeed $(2\sqrt{13}-3\sqrt2)/q=\lambda$, with $`21<\lambda<22`$. This agrees with Theorem 2 of Chen–Wu–Li and uses no local-move or later lower-bound formula.

### Bounding hexagon

Take the smallest closed strips in $x,y,x+y$ containing all centers and let $P$ be their intersection. Let $a,A,F$ count the integer levels of these coordinates, respectively. All levels occur by connectivity. Each component of a row of sites contributes two exposed sides perpendicular to its direction. Thus

```math
p=a+A+F\le s,\qquad e=s-p
```

counts the extra row components over one per occupied row in all three directions. The boundary length of $P$ in lattice steps is $p-3$. Indeed the total variation of each coordinate around the convex polygon is twice its range and each unit step contributes two to the sum. Count a segment twice in the degenerate case.

After translation take $`0\le x<a`$, $`0\le y<A`$ on lattice sites. The excluded lower and upper tails for $x+y$ have $l,u$ levels with $l+u=a+A-1-F$. Each is at most $\min(a,A)-1$ since all four box supports are attained. The number $N$ of sites in $P$ satisfies

```math
N=aA-\binom{l+1}{2}-\binom{u+1}{2},\qquad
12N=p^2+3-2[(a-A)^2+(A-F)^2+(F-a)^2]-3(l-u)^2.
```

Hence $h\le N\le C(p)$, so $S\le p\le s$. Write $d=s-S$, giving $0\le e\le d$. Also $N=\mathrm{area}(P)+(p-3)/2+1$ by Pick's theorem or by subtracting the continuous triangles of legs $l,u$ from the rectangle of sides $a-1,A-1$. This remains true for a segment.

## 3. Direct refutations

For $h=C(S)$ any system with $s=S$ fills its bounding polygon. It has $b=0$. Indeed on any support containing a center, two consecutive outward neighbor directions are missing, and for a full polygon any missing neighbor direction comes from one of the tight supports there. Thus no missing direction is isolated between occupied directions, which is precisely what a perimeter $(3,3)$ edge would require.

At $h=10981$, $S=363$ and $12h=S^2+3$. Equality forces $a=A=F=121$, $l=u=60$ and the full patch $|x|,|y|,|x+y|\le60$. This also proves directly the cited uniqueness in this case (the same proof works with $60=k-1$). For the 10,981-cell challenger extend just $x\le60$ to $x\le61$ and impose

```math
\min(120+x-y,120+2x+y,120+x+2y,
121-x+y,121-2x-y,120-x-2y)\ge4.
```

The added column contains 60 sites. Each of the six cuts removes ten. At $h=7905$, $S=308$, $C(308)=7905$. Start the challenger with $|x|,|y|,|x+y|\le51$ and cut the corners to depths $4,4,4,4,3,3$ cyclically, meaning require the sum of the two adjacent support slacks to be at least the indicated depth. This removes $4\cdot10+2\cdot6=52$ of $7957$ sites.

The following are direct graph counts from the row certificates. The construction proof in §5 also explains the cuts.

| $h$ | $s$ | $n_i$ | $b$ | $m_{22}$ | $m_{23}$ | $m_{33}$ |
|---:|---:|---:|---:|---:|---:|---:|
|7905|308|15503|0|6|610|23407|
|7905|309|15502|22|28|568|23428|
|10981|363|21600|0|6|720|32580|
|10981|364|21599|24|30|674|32603|

In each pair an improvement in interior count from the second row forces the first row's parameters. The changes from first to second are $107\sqrt2-42\sqrt{13}$ and $117\sqrt2-46\sqrt{13}$, both strictly negative by squaring. This already settles the conjecture independently of the remaining optimization.

## 4. A bound allowing gaps in rows

**Lemma.** With $z_+=\max(z,0)$,

```math
T((b-4e)_+)\le N-h+e/2+e^2.\qquad\text{(1)}
```

**Proof.** Follow the perimeter counterclockwise, writing for each successive edge its incident cell center. Suppress cyclic consecutive duplicates. This closed walk $W$ takes one unit step across a pair of adjacent cells at each degree-three perimeter vertex, so has length $s-3$. Its signed area is $n_i/2=h-1-(s-3)/2$. To see this, draw the positively oriented unit center triangle at each interior molecular vertex (three incident cells). On an edge joining two adjacent centers there is one such triangle on each side for which the corresponding end of the shared cell side is internal. Two cancel. With one triangle, the remaining directed edge is exactly the traversal at the other, external end, since the triangle is to the left. With zero triangles there are two opposite traversals. Summing signed areas proves the assertion even for repeated edges. Each perimeter $(3,3)$ edge gives a right turn of $60^\circ$ in $W$. Indeed the two neighboring cells across its flanking sides lie in directions separated by $120^\circ$ about its incident center, with the missing neighbor between them on the exterior. The edge is a one-edge run of this cell, so these marked turns are distinct.

Choose on each of the six oriented sides of $P$ a contact with a cell center, including for length-zero sides. Mark on the molecular perimeter the outward vertex of that hexagon in the support normal direction. This is a global maximum for that normal on the molecular disk (the same hexagon is translated to every center). It is a degree-two corner between two exposed edges. These marks occur in cyclic normal order. In detail, they lie on the boundary of the convex hull of the disk, in support order by convexity. They are distinct, as a degree-two vertex belongs to only one cell and the normals select different corners. A simple polygon visits its convex-hull contacts in hull order. For example, disjoint arcs joining alternating contacts inside the hull are impossible by the Jordan curve theorem (push any extra boundary contacts of the arcs slightly inward). Orientation agrees by the interior side at a supporting edge or extreme corner. This reasoning also works for collinear centers since the molecular disk has positive area.

Split the walk at these marks, assigning each step to the perimeter arc where it occurs. Zero-step arcs are allowed. No marked right turn is split, since a one-edge run cannot contain a marked degree-two corner. For each arc use as basis the incoming and outgoing side directions of $P$ at the intervening corner. These are consecutive directions $60^\circ$ apart, determinant one, even when a side vanishes. Start at $(0,0)$, end at $(a',b')$, with the corner at $(a',0)$, $a',b'\ge0$. Throughout, $x\le a'$ and $y\ge0$ by the two supports. Call $(1,0),(0,1)$ good steps. The arc excess
```math
E=\text{length}-a'-b'=\sum(1-\Delta x-\Delta y)
```
is nonnegative and bounds the number of other steps, the number of negative $x$ steps and the number of negative $y$ steps separately. The six excesses sum to $e$ since the comparison paths via the corners traverse $P$ once.

The contribution to the area of $P$ minus the signed area of $W$ is $`\int_{\rm arc} y\,dx`$. This follows by closing against the corner path (its integral is zero), using $`-\oint y\,dx`$ for signed area. Pair every negative $x$ step with a distinct later positive $x$ step. This is possible scanning backwards since every suffix has nonnegative net $x$ displacement. Their combined integral is the later midpoint height minus the earlier one, at least $-E$ by total downward motion. Thus paired steps cost at worst $-E^2$. All remaining contributions are nonnegative.

Of $m$ marked right turns on this arc at least $m-2E$ use two good steps and hence are north then east. At most $E$ of those east steps have been paired. In the remaining list the $i$-th east step has height at least $i-E$ since the associated north steps are distinct. Consequently the integral is at least
```math
\binom{(m-4E)_++1}{2}-E^2.
```
Summing, the six nonnegative arguments of the triangular costs total at least $(b-4e)_+$. The cheapest distribution of $j$ units over six triangular costs is balanced, by moving one unit from any pile exceeding another by two or more. Its cost is $T(j)$. Finally the area difference is $N-h+e/2$ and $\sum E^2\le e^2$. This proves (1).

**Competitive levels.** Put $D=C(s)-h$. If $e=0$, (1) gives $b\le B(D)$. If $e>0$ and $b>21d$, we claim the stronger $b+1\le B(D)$. For $j=6v+r$, $`0\le r<6`$,

```math
12T(j)=j^2+6j+r(6-r),\qquad B(D)=\lfloor\sqrt{12D+9}\rfloor-3.\qquad\text{(2)}
```

Indeed $T(j)=\lceil(j^2+6j)/12\rceil$. By (1), $`e\le d<b/21`$ and $12h>(S-1)^2+3$,

```math
\frac{(17b/21)^2}{12}+\frac{17b}{42}
\le T(b-4e)
< \frac{s(d-e+1)}6+e^2+e/2
\le \frac{sb}{126}+\frac{b^2}{441}+\frac b{42}.
```

Here $(s-e)^2-(S-1)^2\le 2s(d-e+1)$. Thus $`277b+2016<42s`$. Adding $4e+1$ increments of cost at most $b/6+1$ to (1) gives

```math
T(b+1)\le \frac{(s-e)^2+3}{12}-h+e^2+e/2+5e(b/6+1)
<\frac{s^2+3}{12}-h.
```

The last inequality follows from $s/6>13e/12+5b/6+11/2$, immediate from the preceding linear bound and $`e<b/21`$. Integrality proves the claim.

### 4a. A universal bound by sorting chords

In fact **every** benzenoid satisfies
```math
h+T(b)\le C(s).\qquad\text{(4)}
```
This alternative argument makes the optimum value and the transition results independent of the gap estimate (1). We retain (1) for the assertion that all minimizers have $e=0$.

Write $L=s-3$ and use the same center walk and signed area $A_W=h-1-L/2$ as above. Partition its steps by the maximal runs of consecutive degree-three vertices on the original perimeter. Such a run walks around one absent cell. Indeed at a degree-three vertex both perimeter sides border the same missing cell. Successive steps in a run turn right by $60^\circ$. The run length is at most four, since five steps would put all six neighbors of that missing cell in the system, making a hole. Write $f,g,c,k$ for the counts of lengths $1,2,3,4$. Thus
```math
L=f+2g+3c+4k,\qquad b=g+2c+3k.
```

Replace each run by its directed chord. A diagonal means the sum of two consecutive unit lattice directions. A length-one run gives a unit vector, length two a diagonal, length three twice a unit vector and length four a diagonal. The respective gains in signed area are $0,1/2,3/2,5/2$. To verify the table, the gain is minus half the sum of the determinants of earlier-later vector pairs in the run. The determinant is $-1$ at separations one and two and zero at separation three. The chord types follow by adding successive clockwise unit vectors starting at $(1,0)$. There are $K=g+k$ diagonals, and after counting each diagonal as two steps the new length is $L'=L-E$, $E=c+2k$.

Among closed walks with the prescribed chord vectors, putting the vectors in counterclockwise direction order maximizes signed area. Here is a proof. In any maximizing permutation, interchanging two consecutive blocks with displacements $U,V$ cannot improve the area. The old minus new area is $\det(U,V)$ by the pair-sum formula. This works also across the cyclic origin. Hence every cyclic triple of vertices has nonnegative orientation. If all are collinear the assertion is immediate. Otherwise every directed edge supports the hull with the hull on its left. The walk therefore travels forward on its boundary. It cannot traverse twice, since one could select three noncollinear hull corners in reversed order over two circuits. Thus the order is the stated one, allowing ties.

In this sorted walk replace each group of $\delta_i$ diagonals in direction $i$ (one of six intermediate directions) by $\delta_i$ copies of the preceding unit direction followed by $\delta_i$ of the following one. This adds $\delta_i^2/2$ to the area, by the same determinant formula. The resulting polygon is convex, possibly degenerate, with the six lattice directions and length $L'$. Its area is at most $L'^2/12$ and also at most $C(L'+3)-1-L'/2$. Indeed it is the intersection of its supporting strips, so both follow from §2 applied to its lattice vertices and all enclosed sites. A segment just has area zero.

If $c=k=0$, then $L'=L$ and $K=b$. Using the rounded bound gives
```math
h+\sum_{i=1}^6 \binom{\delta_i+1}{2}\le C(s).
```
Balance the six counts to get (4). Otherwise use $\sum \delta_i^2\ge K^2/6$ and the unrounded bound to get
```math
12 h\le s^2+3-b^2-6b-\Delta,\qquad
\Delta=(2L-E)E+K^2-b^2+6c+12k .
```
Since $L\ge2K+3c+2k$ and $b=K+2(c+k)$, the first three terms of $\Delta$ together are at least $4Kk+c^2+4ck$. Thus $\Delta\ge7$: if $c\ge1$ then $c^2+6c\ge7$, and if $k\ge1$ then $12k\ge12$. In passing from $s^2+3$ to $12C(s)$ we lose at most seven, and $12T(b)-(b^2+6b)\le9$ by (2). Hence $12(h+T(b)-C(s))\le9$, proving (4) by divisibility.

## 5. Attainment where it matters

For $s\ge18$ take $a,A,F$ to be the integer parts of $s/3,(s+1)/3,(s+2)/3$, respectively. Split $a+A-1-F$ as evenly as possible into $l\le u$. The full polygon has $C(s)$ sites. In the formula for $12N$ the subtracted correction is at most $4+3=7$. The six lengths are $l,A-1-l,a-1-u,u,A-1-u,a-1-l$ in cyclic order up to reversal. Each is at least $m=\lfloor s/6\rfloor-1$ by substitution (adding six to $s$ adds one to every length). The lattice sites are row intervals in all three directions, connected and hole-free. For instance the vertical intervals have endpoints changing by zero or minus one at each step, so consecutive columns touch, and any omitted site escapes along its row. Thus the semiperimeter is $s$.

Let $j=B(D)$ with $D=C(s)-h$. Distribute $j$ as six depths $t$ differing by at most one. Write $z=D-T(j)$, so $0\le z\le\lfloor j/6\rfloor$. If $j=0$, $D=0$ and nothing needs doing. Otherwise at each corner use as coordinates $(u',v')$ the distances along the two side rays (basis angle $120^\circ$). Locally the sites are the nonnegative quadrant with steps along the axes and the simultaneous diagonal $\pm(1,1)$. Remove, for $i=0,\ldots,t-1$, the first $L_i=t-i$ sites of row $v'=i$, starting at $u'=0$. At just one positive-depth corner increase $L_0$ by $z$. This removes $D$ sites.

Here are details guaranteeing validity if $m\ge2w$, where $w=\lceil j/6\rceil+z$. The square $[0,w]^2$ in these coordinates lies in the triangle spanned by the first $2w$ steps on the sides. Squares from different corners can meet only at their outer limits. Indeed the lattice distance from the corner is $\max(u',v')$, and any two corners are at distance at least $m$. For adjacent corners this is the side length, for two sides apart the sum of two lengths, and for three sides apart project on a lattice coordinate increasing by one on the first two directions and constant on the third. Removed sites have distance at most $w-1$ from their corner, hence no other corner's removal touches the square.

Delete in increasing row order and then increasing $u'$. Each deleted site has its three negative neighbors already gone or outside the polygon, and exactly its three positive neighbors present. They are consecutive and connected, so connectivity survives. Each deletion opens to the exterior, creates no hole and leaves the perimeter unchanged (three edges lost and three exposed). For each row the remaining site $(L_i,i+1)$ has missing diagonal neighbor $(L_i-1,i)$ and both flanking neighbors $(L_i-1,i+1),(L_i,i)$ present by strict decrease, with the next length taken as zero at the end. This gives one perimeter $(3,3)$ edge per row. The edges are distinct even if squares touch since their missing neighbors belong to disjoint cuts. Hence $b\ge j$.

We check the size condition in two situations.

* For $d=0$, $D\le C(s)-C(s-1)-1\le s/6-1/2$ since the remainder of $s^2+3$ modulo 12 is at most seven (squares modulo 12 are $0,1,4,9$). Thus $m\ge D-1$. For $1\le D\le6$, $w=1$ and $m\ge2$. For $D=7,8$, $w=2$. For $D\ge9$, $2w\le 2j/3+2\le 2D/3+2\le D-1$. The remaining small cases $`5\le S<18`$ are the certified patches for $2\le h\le24$ in §8. Here $D\le2$ so $B(D)=D$.
* For $d\ge1$ and $j>21d$, $`(j^2+6j)/12\le D<s(d+1)/6`$. Thus $s>j(j+6)/(2(d+1))\ge21(j+6)/4$. In particular $s\ge18$ and $m\ge s/6-2>2j/3+2\ge2w$.

By §4 the realized $b$ equals $j$ in both cases, and $e=0$. This proves attainment and also proves that the maximum possible interior count is $2h+1-S$.

## 6. From the bound to the winner

Minimization is equivalent to maximizing $b-\lambda d$. The attained level at zero gives $j_0=B(C(S)-h)\ge0$. A positive level that can tie or improve must have $b>21d$, so §4 applies. Conversely whenever $M(d)\ge j_0$ for positive $d$, §5 realizes it. The strict improvement in §4 for $e>0$ excludes such gaps in any minimizer.

Suppose $M(d)\ge j_0$ with $d\ge1$. Then $B(C(S+d)-h)\ge j_0+21d+1$. Since $C(S)-h\le T(j_0+1)-1$ and the increments of $T$ are nondecreasing,

```math
\frac{2Sd+d^2+7}{12}\ge C(S+d)-C(S)
\ge T(j_0+21d+1)-T(j_0+1)+1\ge T(21d+1).
\qquad\text{(3)}
```

Using (2), $2Sd+d^2+7\ge441d^2+168d+7$, proving $`220d<S`$. No two levels have equal scores by irrationality. This proves the optimization formula. If the winner is zero, a minimizer beats every system with fewer interior vertices. Otherwise a minimizer itself violates the conjecture.

### First failure and eventual failure

For $S\le308$ only $d=1$ can compete above zero. By (3) it requires $C(S+1)-C(S)\ge T(22)=52$. For $S\le307$ the upper bound $(2S+8)/12$ is strictly less than 52. At $S=308$ the gain is 52. If $`h<C(308)`$ then $j_0\ge1$ and the middle lower bound in (3) is at least $T(23)-T(2)+1=55$. Thus the first failure is precisely the example in §3.

In fact a block of fixed $S$ contains a failure **iff** $G=C(S+1)-C(S)\ge52$, and then $h=C(S)$ fails. For $S\le308$ this follows from the preceding argument and §3. For $S=309$ the gain is $C(310)-C(309)=8008-7957=51$, and (3) still precludes a failure. For $S\ge310$, $G\ge S/6-1/2>51$ by the remainder bound, and at $h=C(S)$ the first positive level gives $B(G)\ge22>\lambda$.

Here is a direct last-success proof as well. Put $D_0=C(S)-h$. Always $G\ge S/6-1/2\ge D_0$. If
```math
G\ge T(j_0+22)-T(j_0),
```
then $M(1)>M(0)$. For $j_0\le49$ the right side is at most $T(71)-T(49)=456-225=231$. For $j_0\ge50$ it is at most $T(j_0)\le D_0$, since $T(72)=468=2T(50)$ and $\lceil(i+22)/6\rceil\le 2\lceil i/6\rceil$ for $i\ge51$. Thus every $S\ge1384$ gives failure as $G>230$.

For $S=1383$, $C(S)=159391$ and $G=230$. At $h\ge159167$ within this block, $D_0\le224$ gives $j_0\le48$ and $T(70)-T(48)=444-216=228$ suffices. At $h=159166$, $D_0=225$, $j_0=49$ and $B(455)=70$, so level one loses. For any $d\ge2$ a competitive level would require $T(50+21d)\le C(S+d)-h$. But
```math
12[T(50+21d)-(C(S+d)-h)]\ge100-540d+440d^2>0
```
by (2) and $S^2+3=12C(S)$. This proves the last success independently of the level table.

An explicit infinite family in the same style is also immediate. For every integer $t\ge4$, put $R=3t(t+1)$, $h=3R(R+1)+1$, $S=6R+3$. The radius-$`R`$ patch is the unique maximum-interior system by Cruz, Gutman and Rada (also §2). Extend the upper $x$ support by one, gaining $R$ sites. The polygon has side lengths at least $R-1$ (intersect the six support lines), $s=S+1$, and $C(s)=h+R$. Use six depth-$`t`$ cuts as in §5, so $b=6t$, $d=1$. It wins against the full patch since $6t>\lambda$. This is a witness family, without an assertion of optimality for every member.

## 7. How far from maximum? A sharp error order

In fact the error in the leading term has sharp uniform order $S^{1/3}$. All constants in this section are absolute. Set
```math
L=\sqrt{12h-3},\quad \mu=\sqrt{\lambda^2-1},\quad
\alpha=\lambda/\mu,\qquad f(x)=\sqrt{x^2-L^2}-\lambda x.
```
The maximum over real $x\ge L$ is $f(\alpha L)=-\mu L$, by differentiation. The integer problem maximizes
```math
J(s)=M(s-S)+3-\lambda S
=\left\lfloor\sqrt{s^2-L^2+9-r_s}\right\rfloor-\lambda s,
\quad r_s=(s^2+3)\bmod 12
```
over integers $s\ge S$, by (2) and §6. In particular $J(s)\le f(s)+3$. Write $x_0=\alpha L$, $`s_*=S+d_*`$. On $`L<x\le 2L`$,
```math
f''(x)=-L^2/(x^2-L^2)^{3/2}\le-1/(3^{3/2}L).
```
Thus $f(x_0)-f(x)\ge (x-x_0)^2/(2\cdot3^{3/2}L)$ there, extending by continuity. For large $L$, both $x_0$ and $`s_*`$ are in this range, endpoints allowed, by §6. Rounding $x_0$ up costs at most $\lambda$ in $f$, and $J(s)\ge f(s)-1$. Hence $`s_*=x_0+O(\sqrt L)`$. Throughout this neighborhood the radicand without $9-r_s$ is bounded below by a positive constant times $L^2$ since $\alpha>1$. Consequently $J(s)\le f(s)+O(1/L)$ there, and $|f''|=O(1/L)$.

We need the elementary fact that the largest circular gap among $\lambda s\bmod 1$ over any $n$ consecutive integers is $O(1/n)$. Indeed $|\lambda-p/q|\ge c/q^2$ for integers $p,q$, $q>0$, and an absolute $c>0$. For distance at most one use the nonzero integer $(p-11q)^2-104q^2$ and factor, bounding the other factor by $(4\sqrt{26}+1)q$. Larger distances are immediate. Pigeonholing the $n+1$ fractional parts for $0,\ldots,n$ in $n$ equal bins gives $1\le q\le n$ and $|q\lambda-p|\le1/n$. Reduce the fraction, retaining this inequality. Then $q\ge cn$, and the first $q$ multiples (starting at zero) lie within $1/n$ of the corresponding multiples of $p/q$, a complete grid. Translation gives the asserted gap bound.

Take $n=\lfloor L^{1/3}\rfloor$ consecutive integers starting at $\lceil x_0\rceil$. On this block $0\le f(x_0)-f(s)\le A/n$ for some fixed $A$ by the second derivative bound. The gap bound gives a member for which the fractional part of $\lambda s+f(x_0)$ lies between $(A+1)/n$ and $(A+1+C)/n$, with $C$ a sufficiently large fixed constant and $L$ large. Hence $\lambda s+f(s)$ has at least the same integer part. Since $9-r_s$ is positive, this proves $`J(s_*)\ge f(x_0)-O(1/n)`$. Combining with the upper estimate for $`J(s_*)`$ and curvature gives
```math
|s_*-\alpha L|=O(L^{1/3}).
```

For sharpness, fix any sufficiently large integer $S$ and let $h$ vary over integers with $`S-1<L\le S`$. There are $S/6+O(1)$ choices. The preceding estimates imply that the distance of $`\lambda s_*-\mu L`$ to an integer is at most $K S^{-1/3}$ for an absolute $K$, since $`J(s_*)+\lambda s_*`$ is integral. For each fixed integer $s$, the values $\lambda s-\mu L$ range over an interval of length at most $\mu$ with consecutive spacings at least $6\mu/S$ by differencing squares. At most $O(S^{2/3})$ choices of $h$ can therefore have $`s_*=s`$, uniformly in $s$. Those with $`|s_*-\alpha S|\le\epsilon S^{1/3}`$ occupy at most $2\epsilon S^{1/3}+1$ integer levels. For sufficiently small fixed $\epsilon>0$, this accounts for fewer than all choices for every sufficiently large $S$. Thus the maximum of $`|d_*-(\alpha-1)S|`$ in each such block is $\Theta(S^{1/3})$.

## 8. Finite verification

Run `python3 check.py` and `python3 mutate.py` with the supplied certificates. No output of the generator is assumed correct.

* A row $[x,l,r]$ denotes all cells $(x,y)$ for $l\le y\le r$. A vertex is keyed by the unordered triple of lattice sites meeting there, including absent cells. The checker takes all six sides per cell and deduplicates unordered endpoints. It checks face adjacency connectivity, the Euler count (exactly $h$ bounded faces, already accounted for by the cells), and one simple exposed cycle. Thus §2 gives 2-connectivity. It counts vertices off this cycle, edge types by actual degrees and perimeter $(3,3)$ edges. For $h=2,\ldots,24$ it verifies the realizations in §5. For §3 it also independently checks all sorted spans of sum at most $S$ that have sufficient capacity by taking the longest diagonals in a rectangle. Permuting the three coordinates up to signs is a lattice symmetry, as is clear using $(x,y,-x-y)$. At both sizes every successful capacity is full. The explicit edge counts and strict signs are checked without radicals.
* The level certificate lists inclusive intervals and a proposed $`d_*`$. The checker covers every $h$ from 2 to $C(1600)=213333$, computes $S$ by integer inequalities and builds the inverse of $T$ by summing marginal costs. It compares the proposed winner with every other $0\le d\le\lfloor S/100\rfloor$, a superset by §6. The sign of $x-y\sqrt{26}$ is tested by signs and integer squares. It checks both transition endpoints and that both displayed challengers actually attain the minimum. This is an independent arithmetic cross-check of the transitions proved in §6.
* Mutations remove a cell, substitute the regular patch for its challenger while retaining the size, and change the first failing level to zero. The test requires rejection for the intended reasons.

## 9. Extension to other edge weights

Here is one consequence beyond ordinary SO. Let $f_{22},f_{23},f_{33}$ be fixed real edge weights, $q_f=2f_{23}-f_{22}-f_{33}>0$, and $\rho=1+f_{22}/q_f>2$. For every sufficiently large $h$ (depending on the weights, with a threshold that grows as $\rho$ approaches 2), the exact minimizing semiperimeters for this index are **all** the maximizers of
```math
B(C(s)-h)-\rho s,\qquad s\in\mathbb Z,\quad s\ge S,
```
and at each the required bay count is $B(C(s)-h)$. In particular all these minimizers have
```math
s=\frac{\rho}{\sqrt{\rho^2-1}}\sqrt{12h-3}+O_\rho(h^{1/4}).
```

Indeed by §2 the varying part of the index is $q_f(\rho s-b)$. Apply (4) for the upper bound on $b$. The displayed numerical maximum exists since $B(C(s)-h)\le s$ and $\rho>2$. Put $L=\sqrt{12h-3}$. As in §7 the numerical objective differs by at most four from $\sqrt{s^2-L^2}-\rho s$. Its real comparison function peaks at $`x_0=\rho L/\sqrt{\rho^2-1}<2L`$. For $x\ge2L$ the function is decreasing and at $2L$ the loss is a strictly positive constant times $L$ by scaling $x$ by $L$. Hence every numerical winner is below $2L$ for large $L$, by comparison with rounding $x_0$ up. The same curvature argument as in §7 gives $s=x_0+O_\rho(\sqrt L)$. Thus $j=B(C(s)-h)$ satisfies $`j/s\to1/\rho<1/2`$ by (2).

To attain $j$, modify the residual step in §5. Add one site to the deletion length of each of the first $z$ rows at a single corner of maximum depth. This is possible since $z\le\lfloor j/6\rfloor$. Strict decrease is preserved and the square only needs $w=\lceil j/6\rceil+1$. Now $2w\le\lfloor s/6\rfloor-1$ eventually by the strict limiting ratio. The proof of §5 gives $b\ge j$ and (4) gives equality. This proves attainment at every numerical winner, hence the assertion including possible ties.
