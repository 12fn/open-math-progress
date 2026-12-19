# Cup stacking on complete binary trees

This continues `research/cup-stacking-binary-trees/` and its `allv2/`
at commit `4b4bab0f0285435e5f7a6cb89e4187e816a97a47`.
The question is Conjecture 30 of Fay–Hurlbert–Tennant with the lower
bound on height corrected to 4. The argument below is computer-assisted.

## 1. Statements and conventions

Use the rules in the question. Each vertex starts with one cup. A move
transfers an entire positive stack to an occupied vertex at distance
equal to the size of the stack. In the complete binary tree of height
h (root depth 0), a vertex at depth t has height e = h − t. Write
A(h,t) for solvability of such a target. Automorphisms are transitive at
each depth.

Use the notation of [allv2](../allv2/proof.md). In Z(m,l,c), the root
g of a complete tree of height m is at distance c from an occupied
sink. In addition to the tree there is one cup at each of the l vertices
directly above g on the path to the sink, with 0 ≤ l < c. These vertices
form the tail. All other intermediate vertices start empty. The objective
is to send everything to the sink. X has l = 1 and Y has l = 0. Put
w = m + c. A vertex in the tree at height j needs a stack of size w − j
to jump to the sink. The **weight** of a stack is its size plus its height.

We also use **Z⁺**, which requires every jump onto the sink to have its
source in the tree itself, excluding the tail. It is essential in the
construction below.

Write B(w,K,s) for a conversion that works on just the bottom K+1
layers of a tree of height s, starting with one cup at each of their
vertices and ending with every surviving stack of weight w. The play
uses only those layers as endpoints. It can be lifted to any larger
tree by repeating it in disjoint copies at the original height.

We prove the following with W = 2^16.

* **Export theorem.** If w ≥ W and m ≥ w/4, Z⁺(m,l,c) holds for
  every admissible l.
* **Band theorem.** For w ≥ W there is a B(w,3,s) with s ≤ w/4.
  Its stacks occur only at heights 0 and 1, with at least one tenth
  at each height.
* **Finite export result.** If 56 ≤ c ≤ 32768, m ≥ c−2 and m+c < W,
  then X(m,c) holds.
* **Main theorem.** Every vertex of every complete binary tree of
  height h ≥ 4 is a solvable target.

Here is the main idea. To export at a very large weight, split down to
a much shorter tree of the same weight. In each half reserve some
15-cup blocks to host the final stacks. Almost all other cups form
much smaller stacks which jump across the root to those receivers.
Two ways of dividing a 15-cup block let us adjust the number of cups
needed at one height by one, repeatedly. This resolves divisibility.
The upper part of the tree is itself exported across the root by the
induction hypothesis. Omitting that part gives a band conversion.
This proves the two large-weight statements together.
For the remaining weights, we give certificates using a finer packing
rule based on residues modulo three. They need only supply some small
heights of X in each column c. Removing four or seven layers at a time
then fills the column.

### Ingredients and elementary rules

The construction uses the shaving principle of [the parent proof](../proof.md)
and the splitting and descent rules of [allv2](../allv2/proof.md).
We give their arguments here. The proof uses existing finite plays
and band certificates. The simultaneous induction avoids any dependence
on the parent asymptotic estimates or even the mixing lemma. No new
argument here has been checked in Lean.

Only the endpoints of a move matter. A play on a set of vertices can be
transported by a distance-preserving injection. Other vertices on the
paths can have arbitrary contents. A vertex that only receives may start
with extra cups. These facts follow move by move from the rules. In
particular empty vertices stay empty and the final target never moves
in any solution.

A consecutive path of n occupied vertices, one cup each, can be collected
at either endpoint. Inductively collect the other n−1 at the far endpoint,
then jump n−1. For any interior target apply the endpoint rule on its
two sides including the target, which only receives and so can carry
extra cups on the second play. In particular an interval [a,b] of
ancestor indices measured from a target, a ≥ 1, can jump to that target
in one final move if its length k belongs to [a,b]. Collect it at index k.

In Z or Z⁺ one may split a tree of height m ≥ 1 into the
two child trees, each at distance c+1 from the sink. Give the first
the old tail plus g as a tail of length l+1, and the second no tail.
The two exports imply the original one by disjointness except at the
sink. Splitting preserves w. In doing this we need only the two child
exports, with no constraint on the contents of unused path vertices.
Child Z⁺ plays imply Z⁺ since each child tree is inside the original tree.

## 2. Packing integer packets

Suppose a list of positive integer packets of sizes at most P has mass
equal to the sum of n positive integer demands. Suppose there are at
least nP packets **of each** of two consecutive sizes u and u+1,
and each demand exceeds 2P². Then the packets can be partitioned
exactly as demanded.

Reserve P packets of each of these sizes per demand. The remaining
demands are positive. Line up the remaining packets in any order. For
each prefix sum of the remaining demands, take the longest packet prefix
of mass at most that sum. The deficit at each cut lies in [0,P−1],
and at the two ends is zero. Consecutive cuts give a distribution with
each individual error of absolute value less than P. Pair units of
excess with units of deficit. For each pair, swap a reserved size u+1
in the excess bin with a reserved size u in the deficient bin. Each
bin has enough distinct reserved packets, proving the assertion.

## 3. Simultaneous induction at large weight

Use strong induction on the integer w ≥ W. Prove the band theorem at
level L(w) and the export theorem for all m ≥ L(w), where

    L = 45                                   if W ≤ w < 2^20,
    L = 100                                  if 2^20 ≤ w < 2^46,
    L = max(W/2 + 2, 4 ceil(log₂ w))          if w ≥ 2^46.

For exports it suffices at each w to handle height exactly L, with
every allowed tail. For larger heights use repeated splitting, then
the height L case. Set J = 2^L, P = 2L and T = 15J/16. Each half of
the tree has mass T in its bottom four layers. For the band set H = T,
and for the export set H = J. Thus T ≤ H ≤ J.

### 3.1. Resources

For each j = 0,1 we need a conversion of the bottom four layers to
weight P−j at a common level s ≤ L−1. We require a fraction at least
f of the stacks at each of two consecutive heights. The heights only
need to be consecutive within each conversion.

* At L = 45 take s = 12 and the two checked conversions [F1] for
  weights 90 and 89. Use heights 1,2 with f = 1/4.
* At L = 100 use the checked conversions [F1] for weights 200 and 199
  at levels 14 and 13 respectively, lifting both to s = 14. Use
  heights 1,2 with f = 1/10.
* In the last range W ≤ P−j < w by the bounds on P below. Use the
  band induction hypothesis and lift to the larger of the two levels,
  so s ≤ L/2. Use heights 0,1 with f = 1/10.

A group consisting of the bottom four layers of a height s subtree
has mass Q = 15·2^(s−3). We record the bounds

    w ≥ 8P²,       H ≥ 30w²,       H/w ≥ 4000Q.                    (1)

At L = 45 use Q = 7680, P = 90 and H ≥ 15·2^41. For both remaining
ranges we have the stronger w ≥ 25P². At L = 100 use
2^20 ≤ w < 2^46, H ≥ 15·2^96 and Q = 30720.
In the last range, 25·(2·(W/2+2))² ≤ 2^46. For n = ceil(log₂ w),
we have n ≥ 46 and 25·(8n)² ≤ 2^(n−1), by checking n = 46 and using
(n+1)² ≤ 2n². Thus the maximum in L satisfies the claimed bound on P.
Here J ≥ w^4, H ≥ 15J/16 and Q ≤ 32 sqrt(J), giving both remaining
bounds since sqrt(J)/w ≥ w. In particular L ≤ w/4 throughout.
The bound on P uses only the formula for L, so its use in selecting
the two smaller weights is independent of the bound on Q.

The second resource is Z⁺(L−5,t,L+1) for every 0 ≤ t ≤ L. At L = 45 and 100
this is [F2] for all those tails directly. Otherwise its weight
v = 2L−4 lies in [W,w) and L−5 ≥ v/4 ≥ L(v), so it follows by
strong induction. Finally [F3] gives four plays on a single T_3.
The possible resulting lists of (size,height) used here are

    [(15,0)],  [(15,1)],  [(6,0),(9,1)],  [(7,0),(8,1)].

### 3.2. The upper cups and the assignment of final stacks

For the band we have no upper cups, so set both incoming supplies U
and both offsets δ to zero and skip to the choice of k below.

For the export consider Z⁺(L,l,w−L) with any 0 ≤ l < w−L.
Each half has H/16−1 cups in its upper tree of height L−5. We send the
upper cups of each half to **leaves of the other half**, counting the
root and tail with the left half.

For l < L give the upper left tree the tail of length l+1 (g and the
old tail), and use the second resource of Section 3.1. Map only the
tree and tail of the export to those vertices. Their mutual distances
are unchanged. The path from the upper left root to any right leaf
has length L+1. For a jump onto the auxiliary sink, substitute any
such right leaf. This preserves its length since **the source belongs
to the upper left tree** by Z⁺. In particular this argument does not
require preserving distances from the tail to the auxiliary sink,
which would generally be false. In the other direction use tail
length zero.

For l ≥ L use tail length zero on both sides. Write N=l+1. Number
g and its tail by indices 0,...,N−1 going upwards. Each is at
distance L plus its index from any right leaf. If N ≤ 3L, collect
these cups at index N−L, then jump the packet to a right leaf.
Otherwise put a = floor((N−L)/2), so a ≥ L and N−a ≥ L+a.
Collect indices 0 through a−1 at index a−L, and indices a through
N−1 at index N−a−L. These locations lie in the indicated intervals.
The two packets jump to **distinct** right leaf receivers.
Each of the one or two path packets has size at most w/2 + 1.
Indeed 3L ≤ w/2 by (1), and for the two-packet split the larger size
is N−a = ceil((N+L)/2) with N ≤ w−L.

We can prepare the upper packets before the final jumps across the
root. Defer all moves onto the auxiliary sinks. The sinks never move,
and a departing source could never have appeared again in the original
play since it would have been empty. Thus the deferred moves have
distinct sources which retain their required stacks. Apart from the possible separate path packets, all
packets have size at most P since each final source lies within an
upper tree and has depth at most L−4 from g.

Thus the upper supplies incoming to the two halves have masses

    U_left = H/16−1,      U_right = H/16+l.

Set δ_left = −1, δ_right = l in this case.

**Choice of k for both constructions.** We send equal masses of bottom
cups in opposite directions. The final stacks on side d must therefore
total T + U_d = H + δ_d. On each side take k stacks, where k is a
nearest integer to H/(w−1/2). For that side put

    n_1 = kw − H − δ_d,     n_0 = k − n_1.

Then n_0 w + n_1 (w−1) = H + δ_d. We have

    0.99 H/w ≤ k ≤ 1.01 H/w,       0.44 H/w ≤ n_j ≤ 0.56 H/w.      (2)

Indeed k divided by H/w differs from 2w/(2w−1) by at most
w/(2H) ≤ 1/(60w). Also
|n_1 − k/2| ≤ (w−1/2)/2 + |δ_d| ≤ 3w/2 ≤ H/(20w).
Since n_0 = k−n_1 this proves (2). These counts are positive integers.

### 3.3. Resolving divisibility

In each half partition the bottom into groups of mass Q as above.
Reserve the same number of whole groups on both sides for receivers.
Specifically take q individual T_3 blocks, where q is the least multiple
of Q/15 at least 3k/4. This is possible because (1),(2) give
k ≥ 3900Q, so 3k/4 ≤ q ≤ 3k/4 + Q/15 ≤ 0.76k and 15q < T.
Put b = k−q.
On each side use b blocks with two receivers (one of each height),
n_0−b blocks with one leaf receiver and n_1−b blocks with one height 1
receiver. These counts are nonnegative and sum to q. Write R_j for the
total initial load of the height j receivers after their block plays,
so R_0 + R_1 = 15q. By [F3] we may vary R_1 by ones over an interval
of length b ≥ Q by choosing the two-receiver plays. Choose independently
on each side so that

    D_1 = n_1(w−1) − R_1        is divisible by Q.
    D_0 = n_0 w − R_0 − U_d

is then divisible by Q as well, since D_0+D_1 = T−15q, the mass
of the **other** side's unreserved groups. Both D_j are at least 0.37H
by (2), since R_j ≤ 15k and U_d ≤ H/16 + w. More explicitly,
D_j/H ≥ 0.44(1−1/w) − 15·1.01/w − 1/16 − 1/(30w) ≥ 0.37.
Assign D_j/Q unreserved groups on the other side to supply height j
receivers on this side. This uses each unreserved group exactly once.

### 3.4. Filling the receivers

In each assigned group run the conversion of Section 3.1 for P−j.
A resulting stack at height i has size P−j−i. This equals its distance
to every assigned receiver of height j across the root. The groups
for this side and height give at least D_j/P packets in total,
and thus at least f D_j/P of each of two
consecutive sizes by Section 3.1. This gives at least n_j P of each
by (1),(2), since 0.37·8/4 and 0.37·25/10 both exceed 0.56.

Direct any separate path packets in Section 3.2 to distinct right leaf
receivers (there are more than two by (1),(2)) and deduct each such
packet from its receiver's demand. The remaining demand of each receiver
is its final size w−j minus its own block load and any such subtraction.
It is at least w−1−15−(w/2+1), which exceeds 2P² by (1).
For each side and height the ordinary packets available from the
groups, together with the remaining upper packets for height 0, have
total mass exactly the sum of these demands. Apply Section 2 separately
to the four lists. All indicated jumps are legal since only the receivers
are reused, and those stay occupied. Every cup used so far belongs to a
stack of size w−j at height j, with j = 0 or 1.

For the band these plays are confined to the bottom four layers, and
(2) gives a fraction at least 0.44/1.01 at each of heights 0 and 1.
For the export every stack can now jump to the true sink, with no
such jump originating on the tail. This completes both inductions.

## 4. How the finite certificates work

All certificate checks use integers. The numerical bounds in Section 3
are also cross-checked with exact rational arithmetic. The certificate
reader `verify.py` extends `../allv2/check.py`. The larger constructions
are verified by `arithmetic.py` and `packing.py`.

### 4.1. Direct and recursive populations

In `bank/` the filename gives w, m, and a code. A nonnegative code l
requests Z(m,l,w−m). Code −1 requests the bottom four layers of T_m,
and −2 the bottom seven. For a band of width d we use the convention
B(w,d−1,m) of allv2. At completion each stack in the band must have
weight w. Nothing else is touched. A band conversion can be lifted to
any higher level by repeating it on disjoint subtrees. In `wide/` the
filenames give a weight, level, total stack count and a search label.
These are four-layer bands too, with the same verification.

Data are gzipped JSON lists of instructions. Each instruction produces
a position with a specified multiset of (size,height) pairs, all at
heights 0 through 3. Only the last instruction has to produce uniform
weight. The set of cups used in a position is either a band, or the
whole tree plus its tail, initially one per vertex. The sink is left
out of these instructions.

* A two-field row gives the code and an explicit move list at height 7.
  Number vertices as in a heap with root 1, and number the tail vertices
  above the root 0, −1, −2, ... . Their depths are −1, −2, −3, ... .
  Distances between comparable vertices are depth differences. Replay
  checks the exact moving stack size and both endpoints.
* A three-field row gives two earlier rows and a list of operations.
  Play the two positions in the child subtrees. Their heights must
  agree. Bands must have the same width. For whole trees the left tail
  includes the new root, and the right tail is empty. This covers
  exactly the required cups. In an operation (d,r,j,I), reserve a
  size-r receiver at height j on side d and for each i in I a stack
  of size 2h−i−j at height i on the other side, h being the parent
  height. Every reservation removes an object from its inventory, with
  no replacement until all operations are finished. Thus the movers
  have the required sizes since their paths cross the root. Their
  successive jumps to the receiver give one final object on side d
  of the new size at height j. Retain unused objects.
* A row beginning with `tail` takes the previous whole tree with no
  tail, and adds a tail of length l. For a designated receiver of size
  n at height j, check l ≥ h−j+1. Collect the tail at the vertex
  l−h+j steps above the root and jump onto that receiver.

This is an induction proving the existence of the recorded populations.
The checker recomputes mass, code, tree height and final weights. A
whole-tree population can jump directly to the specified sink,
establishing Z⁺ because the final heights are 0 through 3 and m ≥ 7. The
expanded check also replays the combined moves (including the final
jumps for exports) independently of the inventory calculation.

### 4.2. Removing layers, and the upper supplies

For Z(m,l,c), suppose m ≥ d, and we have a band B(m+c,d−1,s) with
s ≤ m. Lift the band to m. Each stack of height j then has size m+c−j,
its distance to the sink, and can jump there. The remaining tree is
Z(m−d,l,c) with extra cups at the sink. Consequently the latter export
implies the former. This is the shaving rule of allv2. We keep track
of the sizes of the packets going to the sink when needed. A band used
in this way contributes its population repeated 2^(m−s) times, and
the shorter export contributes its own packets. This preserves Z⁺ if
the shorter export has it, since all removed stacks jump from the tree.

**Inherited bands.** For completeness, the old checker supplies bands
by the following special case of the population calculation. Within
a tree of height L0 it checks explicit plays in blocks T_K, with
positive multiplicities summing to 2^(L0−K). The resulting multiset
is the union of their outputs. At each larger height a step specifies
a receiver (b,j), a mover height i, a number k of movers and a
multiplicity. Each child must make available the specified number of
receivers and k times that many movers (2h−i−j,i) at parent height h.
The multiplicities include the powers of two prescribed by the file.
All inventories are checked jointly, before adding back outputs.
Match receivers to movers in the opposite child in both directions.
Thus each child replaces its reserved objects by the specified number
of (b+k(2h−i−j),j), and the new population doubles this result.
This proves the rule by induction from the replayed blocks. Levels
after the last step merely double counts and can be dropped without
affecting uniform weight. This is the rule of `old.check_shave`.

The large finite records use a height L and the same two halves as
Section 3, with P = 2L. Each half contains T = 15·2^(L−4) cups in
its bottom four layers. The following table specifies the **additional**
upper cups and how to send them across to the leaves of the other side.
The first column gives the record type.

| Type | Goal | Base mass H per half | Offsets δ for incoming supply |
|---|---|---|---|
| 0 | B(w,3,L) | T | 0 |
| 1 | X(L,c) with w=L+c | 2^L | −1, +1 |
| 2 | B(w,6,L) | 127·2^(L−7) | 0 |

Here a side gets H+δ−T upper cups. For type 0 there are none. For type 1
use Z⁺(L−5,1+δ,L+1) as in Section 3.2. These exports are built only from
`bank/` by shaving, tracking the actual packet sizes. To reproduce
the choice, try a direct entry first, then widths 4 and 7 in that
order, trying band levels from 7 through min(12,current height) and
recursing on the shorter tree. Use the first success. For type 2
the additional layers are the bottom three of a tree of height L−5
in each half. Use an existing B(2L−4,2,s) at s ≤ L−5 there.
A stack at local height i has global height i+4 and size 2L−4−i,
exactly the distance to any leaf across the root. These supplies are
computed by `Stock.upper`. In types 0 and 2 the data are symmetric,
so only one side needs checking.

### 4.3. Certificates for the larger weights

The files `bands.gz`, `xs.gz`, `sevens.gz` contain records for types
0, 1, 2 respectively. A record supplies the type, weight (distance c
for type 1), L, a group level m, k, q, and packing parameters.
The same k,q apply to both sides. The packing parameters are triples
in order of height 1 then 0, first for δ = −1 then +1 if type 1.
For other types the same two triples apply to both sides. The first
step is the receiver construction of Section 3 with the following
integer checks in place of the estimates.

* The receiver region on each side uses q blocks of 15, filling whole
  groups of mass Q = 15·2^(m−3) with 7 ≤ m < L. Put b = k−q.
  Of k receivers, n = kw−H−δ are at height 1 and k−n are at height 0.
  There are b paired blocks and n−b and k−n−b single blocks as before.
  In x paired blocks put sizes (6,9) at heights (0,1), in the rest
  (7,8). The checker computes x by reduction modulo Q so that
  n(w−1)−15(n−b)−8b−x is a multiple of Q. It checks 0 ≤ x ≤ b,
  and all block and receiver counts. Specifically, for least nonnegative
  residue r of that expression with x = 0, it takes
  x = r + Q floor((b−r)/(2Q)).
* Deduct those initial sizes from the final sizes w−j. For height 0
  also subtract the upper supply, one packet at a time conceptually.
  Process sizes in decreasing order. For each size apply as many
  full rounds over all these receivers as possible, distributing extras
  to distinct receivers in descending order of remaining demand.
  This is done with integer multiplicities.
  All final remaining demands must be positive. For each j their sum
  must be g_j Q, with g_0+g_1 exactly the number of groups available
  on the opposite side.
* For each height j use those g_j groups to make packets of weight
  p = P−j. A triple of parameters gives a bias used to select packet
  counts per receiver, a group packet count k' and a remainder r.
  Use g_j−r certified groups of k' packets and r groups of k'+1,
  at the stated weight and level from `wide/` with label 20.
  The resulting total counts of heights
  i = 0,1,2,3 are the supply vector. Such packets have size p−i, so
  all can jump to any receiver in this class across the root.

Here is the exact packing criterion used in `Stock.match`. A bin of
remaining demand d is assigned n packets and needs total packet height
h = pn−d. To specify n compactly the certificate gives one integer bias
z for the entire class. Compute

    n' = floor((6d + 3p − 9 + floor(zd/p))/(6p − 9)),
    n  = min(floor(d/(p−3)), max(ceil(d/p), n')).

Only the resulting values matter. We check n ≥ 1 and 0 ≤ h ≤ 3n.
The sums of n and h over all bins must agree with supply. In this bin initially prescribe one height 1 if h is
1 modulo 3, or one height 2 if h is 2 modulo 3. Write x,y for the
respective indicators. The two remaining quantities

    a = h−x−2y,       b = 3n−h−2x−y

must be nonnegative multiples of 3. Put s = min(a,b)/3. Adding one
pair (1,2) to the prescription decreases both quantities by 3 and
uses one unit of s. Adding three 1s or three 2s costs at most two
units, since it decreases one quantity by 3 and the other by 6.

Let A,B be the remaining supplies of heights 1,2 after all initial
prescriptions. Check they are nonnegative, that t = |A−B|/3 is an
integer, and that

    sum floor(s/2) ≥ t,       sum s ≥ 2t + min(A,B).

Thus distribute t triples of the more abundant height, at most
floor(s/2) per bin. Then distribute min(A,B) pairs in the remaining
capacity. Now finish each bin with a/3 packets of height 3 and b/3
of height 0 using its updated a,b. This is exactly the remaining number
of packets and height sum. The global supply of heights 0 and 3 is
therefore also used exactly, since their counts are determined by the
remaining packet count and total height. All prescribed jumps are legal.
This proves the soundness of every accepted large record.

There is a second check on every allocation. `packing.allocate`
constructs rows (d, multiplicity, (a_0,a_1,a_2,a_3)) by the preceding
procedure, combining identical assignments. The short function
`packing.verify` independently requires nonnegative packet counts,
a positive multiplicity, and

    a_0 p + a_1 (p−1) + a_2 (p−2) + a_3 (p−3) = d

in each row. It matches the entire demand multiset and all four supply
totals, so the resulting assignments alone suffice as witnesses.

## 5. The finite deductions

Here are all the finite hypotheses. Run `python3 check.py` in this
directory. The old checker is loaded from `../allv2/check.py`. The
only change to its module settings is to allow width 7 in addition to
widths 2,3,4 in the shaving search. It rechecks the parent files used
by these tables. Although the inherited loader also processes the
mix certificates, `Stock` resets the band table to the levels obtained
by `check_shave` alone before adding the new bands. The new computations
are as follows.

* **[F1]** The four donor populations in Section 3.1 are checked
  by `Stock.primers`. The first two come from `wide/` (weights 89,90,
  level 12, counts 88,87, label 35). The others come from `bank/`
  (weights 199,200 and levels 13,14). The required fractions are checked
  before lifting to the common level, which preserves them.
* **[F2]** For L = 45,100 and every t from 0 to L inclusive,
  `Stock.primers` derives Z⁺(L−5,t,L+1) from the whole-tree entries of
  `bank/` and removal of bands of width 4 or 7. For each t and L the
  heights m are processed in increasing order from 0 to L−5, using
  a band from `bank/` only when its weight is m+L+1, its level is
  at most m, and the shorter export has already been verified. No
  tail shortening step or general Z-to-Z⁺ inference is used.
* **[F3]** `verify_blocks` replays the four plays of `blocks.json`.
* **[F4]** `Stock.closure` establishes A(h,t) for 4 ≤ h ≤ 100 and
  0 ≤ t ≤ min(54,h), and the export condition G(m,c) defined below
  for 95 ≤ m ≤ 104 and 2 ≤ c ≤ 55. These are the Z, root and A tables
  of allv2 with additional direct exports and band levels. The rules
  are explicit plays, splitting, shaving, and the descent rule in
  Section 6. The root table uses the same shaving argument with the
  root as sink and excludes any removal leaving a tree with a missing
  root solution.
* **[F5]** For every 100 ≤ v < W the verified bands include a
  B(v,3,s) with s ≤ 100. Here and in [F6] the new large records are
  used only after `Stock.all_rows` checks them by Section 4.3.
* **[F6]** For each c in 56,...,32768 let M = 260 if
  267 ≤ c < 3000 and M = 130 otherwise. The table for X(m,c) starts
  with `bank/` and the verified type 1 records. For 7 ≤ m ≤ M in
  order, insert m if for some d in {4,7} it contains m−d and a
  verified B(m+c,d−1,s) has s ≤ m. The checks require **all**
  m from c−2 to M (an empty requirement if c−2 > M), and additionally
  all four m from M−3 to M.

For clarity, the band sets used by these searches combine the old
checker’s verified bands, the new band entries of `bank/` and the type
0 and 2 records. The latter records do not depend on any searches in
[F4]–[F6]. Their own inputs are just bottom group conversions, block
plays and the upper plays of Section 4.2. Thus, in particular, [F2] does
not depend on the inductive export theorem.

**Proof of the finite export result.** Fix c in [56,32768].
Use [F6] through M. For M < m < W−c, take the band of weight m+c
from [F5]. It fits since m > M ≥ 130. Shaving reduces to m−4, covered
initially by the last four checks of [F6] and thereafter by induction.
This gives the claimed range even when its first m exceeds M.

## 6. Finishing the proof

For a target of depth t let p_0,...,p_t be the path from the root to
the target, and for d < t let g_d be the child of p_d off this path.
Thus the subtree at g_d has height h−1−d and its root is at distance
t+1−d from the target. Write G(m,c) if for some
1 ≤ l ≤ min(6,c−1) we have

    Z(m,l,c)  and  (for every d with 1 ≤ d < l, Y(m−d,c−d)).

For l = 1 only X(m,c) is required. With m=h−1, c=t+1,
it gives the following descent. Solve the subtree at p_l by
A(h−l,t−l), export the trees at g_d for 1 ≤ d < l by the Y plays,
then the tree at g_0 with the l path vertices above p_l by the Z
play. This uses each cup once, with only the target shared. The
embedding for Z has the tail lying on the actual path to this target,
so ordinary Z suffices here. This is Lemma 1 of allv2.

For 2 ≤ c ≤ 55 we claim G(m,c) for m ≥ 100. For m+c ≥ W use
Section 3 since 3m ≥ c. Otherwise start at 100 through 104 by [F4].
For m ≥ 105 take the witness at m−4. For each of its exports, including
the one indexed by d=0, add four layers by [F5] at weight m+c−2d.
Indeed m−d ≥ 100 and 100 ≤ m+c−2d < W since d ≤ 5 and c ≥ d+2.
This proves the claim by induction.

We finish by strong induction on h ≥ 4. For 0 ≤ t ≤ 54 and h ≤ 100
use [F4]. For a root target with h > 100, take a band of weight h
at a level at most h by [F5] if h < W, or Section 3 if h ≥ W.
Lift to h and jump every resulting stack to the root. The upper
tree of height h−4 has a root solution by induction, still valid
with extra cups at the root. If 1 ≤ t ≤ 54 and h > 100 the preceding
claim and descent apply, since h−l ≥ 95.
Finally suppose t ≥ 55. Now c = t+1 ≥ 56 and m = h−1 ≥ c−2. If
m+c ≥ W we have 3m ≥ c and Section 3 gives X(m,c). If m+c < W then
2c−2 < W, hence c ≤ 32768, and the finite export result gives X(m,c).
Descend with l=1, using the induction hypothesis at height h−1 ≥ 54.
This proves the main theorem.

## 7. Replay checks

Here is a short certificate for the first open leaf. The file
`z6_1_16.json` solves X(6,16) in 128 moves. Shave four layers at
weights 30 and 26 to reduce X(14,16) to that case, and descend from
the solution of the leaf of T_14. The depth-15 and depth-16 cases
on T_16 can use X(7,16) and X(7,17) after two four-layer removals
at weights (31,27) and (32,28), respectively.
The checker also reconstructs solutions independently of these descriptions
by the short tables and replays every depth of T_15 and T_16, plus the
two stored leaf lists. Each depth represents an automorphism orbit.

The optional `--expand` run replays every new recursive population in
heap coordinates. It also expands an entire level-21 example of each
large record type by `replay.py`, performing the packet assignments
from Section 4.3 on actual stacks. For type 1 this includes the final
jumps to the sink. These cross-checks supplement the general proof.

The separate `moves.py` run constructs and checks a solution for every
depth of every T_h with 4 ≤ h ≤ 20. It uses short exports from `bank/`
as additional inputs to the old move generator. Its final verifier
uses only the original game rules and the requested target.
