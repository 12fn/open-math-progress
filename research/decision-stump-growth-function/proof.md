# Exact growth of real decision stumps

## Claim and attribution

The source is Jean-Samuel Leboeuf, Frédéric LeBlanc and Mario Marchand,
[arXiv:2210.10781, §5.1, Theorem 7, (4) and following paragraph, p. 10](https://arxiv.org/pdf/2210.10781#page=10).

The [result summary](README.md) quotes their conjecture verbatim.

**Theorem.** For all positive integers $m,\ell$, the maximum number of distinct
unordered nonempty two-part partitions of an $m$-point sample in
$\mathbb R^\ell$ realized by one coordinate threshold is
```math
\pi_T^2(m,\ell)=\frac12\sum_{j=1}^{m-1}\min\left\{2\ell,\binom mj\right\}.
```
In fact, a single sample for each $(m,\ell)$ attains every rank bound simultaneously.
The binary growth is $2+2\pi_T^2(m,\ell)$ and the growth with $n$ available leaf
labels is $n+n(n-1)\pi_T^2(m,\ell)$ for $n\ge1$.

The authors gave the upper bound and equality for $m\le7$, $2\ell\le m$ and
$2\ell\ge\binom m{\lfloor m/2\rfloor}$, as well as the permutation model,
middle disjointness pairing and downward Hall argument in Appendix A.
Their [2020 work, Theorem 7, (6), p. 5](https://arxiv.org/pdf/2010.07374#page=5)
already stated this conjecture and these special cases and gave the VC
threshold in Corollary 8.
The issue here is the intermediate range. The supplied scout notes suggested
splitting vertices for a matching, symmetric weights and odd cuts. The proof below
uses a transposition to find a bipartition in a putative small odd cut.

## Orders and ranks

Put $X=[m]$, $r=\lfloor m/2\rfloor$, $W_j=\binom mj$ and $t=2\ell$.
Sort the sample separately on each coordinate, breaking ties arbitrarily.
Each possible nonconstant split has a prefix and its complementary suffix in
one of the orders. Thus the number of different sides of size $j$ is at most
$\min(t,W_j)$. Each partition contributes exactly two sides in total, even for
a balanced split. This gives (4). Conversely, any $\ell$ orders are realized
together by using the position of each example in each order as its coordinate.
All gaps are available to thresholds, and the sample points are distinct.
The two growth assertions follow by counting constants and assigning two distinct
labels to the parts, as in the paper's (1).

The case $m=1$ is immediate. Suppose $m\ge2$. We need $t$ chains of nested sets,
one set of each size $1,\ldots,r$ per chain, with
$\min(t,W_j)$ different sets at level $j$. We want the chains paired so their
two final sets are disjoint within each pair. To obtain an order, list the
successive additions of the first chain, then the remaining point if $m$ is odd,
then the additions of the second chain in reverse. Prefixes and suffixes give
exactly the desired sides through $r$. Complementation handles all larger ranks.
In particular, when $m=2r$ the two final sets are complementary and give just one
balanced partition per pair before removing duplicates.

## A matching lemma

Let $G$ be a finite undirected loopless graph of even order. Give each edge a
nonnegative weight so that each vertex has weighted degree one. Write $c(A)$
for the total weight from $A$ to its complement. Let a family of weight-preserving
graph automorphisms have these two properties.

1. If $A$ is disjoint from its image under some member, $G[A]$ is bipartite.
2. If $A$ is fixed setwise by every member, at least one of $G[A]$ and
   $G[V\setminus A]$ is bipartite.

Then $G$ has a perfect matching.

**Proof.** Any odd set inducing a bipartite graph has cut weight at least one.
Indeed, subtract the sums of weighted degrees in the two color classes.
Internal edges cancel, so the absolute difference in class sizes is at most
the cut weight and is at least one.

If any odd cut has weight below one, take an odd $A$ minimizing cut weight
and, among ties, minimizing cardinality. For any image $B$ of $A$ under
one of the automorphisms, either $A=B$ or $A\cap B=\varnothing$.
To see this, suppose they overlap but differ. If the intersection is odd, so
is the union, and
```math
c(A)+c(B)\ge c(A\cap B)+c(A\cup B).
```
If the intersection is even, both differences are odd, and
```math
c(A)+c(B)\ge c(A\setminus B)+c(B\setminus A).
```
These inequalities count respectively twice the weight between the two differences
and twice that between the intersection and the exterior as the slack.
In each case both terms on the right have to be minimal, including one on a
strictly smaller odd set. This is impossible.

If some automorphism moves $A$, property 1 now contradicts $`c(A)<1`$.
Otherwise property 2 does so, since the complement is also odd and has
the same cut weight. Thus every odd cut weighs at least one.
Deleting any set $U$ leaves odd components whose cuts go entirely to $U$.
Their cut weights sum to at most $|U|$ by the degree condition, so there are
at most $|U|$ odd components. Tutte's 1-factor theorem gives the matching. $\square$

## Routing through the wider ranks

First take $t\le W_r$. Choose $k$ one below the first positive rank with
$W_{k+1}\ge t$. Thus $`0\le k<r`$, $`W_k<t`$ (also $`W_0=1<t`$), and $W_j\ge t$
for $`k<j\le r`$, since $W_{j+1}/W_j=(m-j)/(j+1)$.

Use the following graph.

* Make $t$ start vertices, regarded as outputs. Use one for every $k$-set
  and $t-W_k$ free starts.
* For each $j$-set $S$, $`k<j\le r`$, make an input and an output joined by
  an internal edge.
* Join each output below $r$ to all next-rank inputs whose sets contain its
  set. Join each free start to all rank $k+1$ inputs.
* Join two rank $r$ outputs exactly when their sets are disjoint.

Its order is even since it has $t$ starts and two vertices per higher set. Give its edges the following weights.

* Each start sends one unit uniformly along its upward edges.
* At rank $j>k$, the internal edge weighs $1-t/W_j$. Each output below $r$
  distributes $t/W_j$ uniformly along its upward edges.
* At rank $r$ give each disjointness edge weight
  $t/(W_r\binom{m-r}{r})$.

These are undirected edge weights. The upward edges entering each rank carry
$t$ in total and divide it equally among the inputs by symmetry under
permutations of $X$. Each input and each output therefore has weighted degree
one. The top rule works also when there is only one disjoint neighbor.

Apply the lemma with all transpositions of $X$, acting on set labels and
fixing the free starts. If $A$ is disjoint from its image under $`(a\,b)`$,
it contains no fixed vertex, so every label in $A$ contains exactly one of
$a,b$. Color a vertex by the bit for membership of $a$ in its label, flipped
on inputs. Containment of two such labels forces the membership bits to agree.
Internal and upward edges thus join opposite colors. A disjointness edge
between two such labels forces the membership bits to differ, and both ends
are outputs. This proves property 1. If $A$ is fixed by all transpositions,
it contains either all top outputs or none, as any $r$-set can be changed into
any other by successive swaps. The side without top outputs has just
input-output edges. This proves property 2.

In a perfect matching each set above rank $k$ either uses its internal edge or
has an incoming matched edge and an outgoing matched edge (a pairing at the
top). Following the $t$ starts upward through the latter sets gives $t$
distinct sets at every higher rank. No two paths can merge at an input,
and every used set traces back to a start by descending one rank at a time.
The top matching therefore pairs the paths with disjoint ends.
Give every free start any $k$-subset of its successor. We have covered the
entire $`k`$th level and may ignore level zero if present.

## Saturation and downward completion

For $t>W_r$ one can use the paper's saturation result directly. Here is
a proof with the same lemma. Take just the disjointness graph on $r$-sets,
adding a universal extra vertex if $W_r$ is odd. Write $\epsilon=W_r\bmod 2$.
Each edge to the extra vertex weighs $1/W_r$. Give each disjointness edge
weight $(1-\epsilon/W_r)/\binom{m-r}{r}$. Degrees are one. Use the same
transpositions, fixing the extra vertex. Property 1 follows by the membership
coloring, and for property 2 one side has at most the extra vertex.
Remove the extra vertex after finding a perfect matching and pair its former
neighbor with any disjoint $r$-set, allowing repetition. This yields
$\lceil W_r/2\rceil$ pairs covering the level. Pad to $\ell$ pairs by repetition.

Whenever all sets of size $j+1\le r$ have been covered, match every $j$-set
to a distinct containing $(j+1)$-set. Indeed, $s$ sets of size $j$ have
at least $s(m-j)/(j+1)\ge s$ upper neighbors by counting incidences, so
Hall's theorem applies. Choose one chain occurrence of each matched upper
set and extend it down by its matched lower set. Extend all remaining chains
arbitrarily by deleting one element each. This preserves the pairings and all
higher ranks. Iterating to size one completes both constructions and the proof.
$\square$

The argument chooses a fresh system for each feature count. It implies no
simultaneous ordering in the feature count, and does not use the remark after
Theorem 9 about ordinal features.
