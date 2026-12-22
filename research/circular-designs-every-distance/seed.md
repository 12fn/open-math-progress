# Affine-plane seed lemma

For every fixed positive lag bound $`\ell`$, all sufficiently large $`d`$ admit one circle on $`3^{2d}`$ letters covering exactly all ordered unequal pairs at each lag $`1,\ldots,\ell`$.

This is the seed used once, at one order, in [proof-every-distance.md](proof-every-distance.md). It uses only the switch calculations of [§1 there](proof-every-distance.md) with $`k=\ell`$. An earlier and longer version of the argument, with explicit bounds and for every odd prime, is in [prime-power-orders.md](prime-power-orders.md) and is not needed here. The affine permutations in that section simplify the first stage and allow the exceptional component to be a single original node at the level of net routing.

## Lines and coordinates

Let $`q=3^d`$, $`F=\mathbb F_q`$, $`g`$ a generator of $`F^*`$, $`q-1>\ell`$. Letters are points of $`F^2`$. For each affine line and each center $`C`$ on it take the circle
```math
C+g^i e\qquad(i\bmod q-1),
```
where $`e`$ is any nonzero direction vector for the line. Its choice affects only rotation. Call this original circle a node. An ordered pair of distinct points determines its line. At lag $`j`$ the difference divided by $`g^j-1`$ determines $`g^i e`$, then the first point determines $`C`$. This proves exact coverage and excludes equal pairs.

First group the nonvertical nodes by first center coordinate $`c`$. Each group has parameters $`(b,r)\in F^2`$ and the letters at offset $`i`$ are
```math
(c+g^i,b+rg^i).
```
For the second stage group the nonhorizontal nodes by second center coordinate $`b`$, using parameters $`(c,s)`$ and letters
```math
(c+sg^i,b+g^i).
```
Vertical lines have $`s=0`$, and where both descriptions apply $`s=1/r`$. In either group each offset gives a function of $`H_{g^i}`$, and different offsets in an interval shorter than $`q-1`$ give independent forms.

## Spacing and a vertical counter

Let $`B=3^{1+\ell(\ell+1)}`$, $`C_0=1+64B^2`$, $`R=\lceil C_0(1+2\log q)\rceil`$. Reserve the first
```math
J=2\ell(17+16dR+16)
```
offsets in each orientation, and in the second stage exclude all nodes with
```math
s\in E=\{g^{i-j}:0\le i,j<J\}.
```
Here $`J=O_\ell(d^2)`$ and $`|E|<2J`$. Thus for large $`d`$, $`2J<q-1`$, $`|E|+2<q`$, and condition (2) of §1 holds even with this $`E`$. It does not contain zero. On a node in both stages the first-coordinate displacements in the two reserved intervals are disjoint, since equality would imply $`s=g^{i-j}`$. In particular every allowed second-stage interval lies completely on the outside arc from the end of a first-stage interval to its next entrance, or on a previously uncut vertical node.

We describe a routing available at each fixed $`b`$ in the second stage. In $`16dR`$ boundaries it cycles the $`q`$ vertical indices $`(c,0)`$ and has identity net routing on the other indices. Choose an $`\mathbb F_3`$-basis of $`F`$, and view $`c`$ as a base-three counter. Process digits from most significant to least, incrementing each digit modulo 3 precisely when every lower digit is 2. Those lower digits still have their original values, so this adds 1 cyclically. Each digit operation is a family of disjoint translates of one 3-cycle. The translating vectors have zero second coordinate.

To implement one digit, take 16 boundaries and use the arbitrary-triples argument for a prototype, avoiding $`E`$. Translate its supports for all the requested triples. A support union of size at most $`8B`$ intersects at most $`(8B)^2`$ other translates since the difference of their translating vectors belongs to the difference set of the union. Greedy selection therefore executes at least a fraction $`1/C_0`$ of the triples in parallel. Use fresh boundaries and a fresh prototype on the remaining triples. The desired net triples are disjoint even if auxiliary supports in different rounds overlap. After $`R`$ rounds fewer than $`q^2(1-1/C_0)^R<1`$ are left. Unneeded boundaries are identities.

## Connectivity

In the first stage use the 17-boundary single cycle of §1 for each $`c\ne0`$. For $`c=0`$ use just the primitive multiplier of §1, centered at $`(b_0,r_0)`$ with $`b_0=0`$, $`r_0\ne0`$, $`1/r_0\notin E`$. The number of excluded values permits this choice. There are now $`q+1`$ circles on the nonvertical nodes. At $`c=0`$ one uses the outside arc of just the fixed node, and the other, called the common circle, uses the outside arcs of all remaining nodes at that $`c`$. The 17-boundary intervals can be padded with identities.

Apply the vertical counters in the second stage. There is now one vertical circle per $`b`$. On nonvertical indices the net routing of each counter was identity, so positions reserved just after the counter are still on their designated first-stage circles.

Assign the $`q`$ first-stage circles other than the common circle bijectively to values of $`b`$, with the fixed-node circle assigned $`b_0`$. In each second-stage group choose one vertical index, an index on the common circle and one on its assigned circle. For the latter two choose nonzero $`r`$ with $`1/r\notin E`$. At least two such slopes exist, so the common circle can avoid the fixed node, and that node itself is allowed. At $`c\ne0`$ all slopes belong to its single circle. In the final 16 boundaries use the arbitrary 3-cycle on the three chosen indices, avoiding $`E`$.

The groups have disjoint intervals. In any order each 3-cycle joins the common circle and two as yet unjoined circles. All auxiliary paths return to the prescribed exits by §1. This leaves one circle, with every lag list preserved, and proves the lemma. $`\square`$

