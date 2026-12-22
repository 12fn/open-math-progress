# Three exact values of 0.33 on caterpillars

## Statement

In the notation of Beaudou, Coupechoux, Dailly, Gravier, Moncel, Parreau and Sopena, [*Octal Games on Graphs*, arXiv:1612.05772v3, p. 21](https://arxiv.org/pdf/1612.05772#page=21),

> Conjecture 26. For all $`n\ge 4`$, there exists a caterpillar $`C`$ such that $`\mathcal G_{0.33}(C)=n`$.

**Theorem (finite instances).** For each $`g\in\{12,13,14\}`$, the following explicit caterpillar $`C_g`$ has $`\mathcal G_{0.33}(C_g)=g`$.

Take the path $`0,1,\ldots,p-1`$. For each entry $`a_j`$ of the list in its row, starting at $`j=0`$, add the new vertex $`p+j`$ with sole edge $`\{p+j,a_j\}`$.

| $`g`$ | $`p`$ | Parents $`a_j`$ in order | Order |
|---|---:|---|---:|
| 12 | 25 | 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 20, 22, 24 | 42 |
| 13 | 30 | 2, 3, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 26 | 47 |
| 14 | 33 | 2, 3, 4, 6, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 23, 25, 27, 29 | 52 |

Attaching leaves to a path gives a tree with every vertex at distance at most one from that path. The parents in each row are distinct, so even the maximum degree is at most three.

## Direct finite proof

Use [§§2.1 and 2.3, especially Definition 5](https://arxiv.org/pdf/1612.05772#page=4). Both nonzero digits equal $`1+2`$. From a connected graph one removes a singleton or the endpoints of an edge, leaving the induced graph on the remaining vertices either empty or connected. Play is normal. Write $`G(S)`$ for the value on the subset $`S`$ with all its induced edges. The empty position has value zero. For nonempty connected $`S`$, let $`D(S)`$ contain exactly those legal deletions. Then

```math
G(S)=\operatorname{mex}\{G(S\setminus d): d\in D(S)\}.
```

Here mex is the least missing nonnegative integer. This equation has a unique solution by induction on cardinality.

The finite calculation is certified by [check.cpp](check.cpp). Its complete mathematical algorithm is as follows.

1. Make the list of all vertex singletons and all edges in the original graph. Start a recursive evaluation at the full vertex set. Memoize by the entire set.
2. At set $`S`$, inspect every list member $`d\subseteq S`$. Accept an empty remainder immediately. Otherwise mark one remaining vertex, and repeatedly mark all still unmarked neighbours in the remainder of each marked vertex until none are pending. Accept if all remaining vertices are marked.
3. For each accepted deletion, recursively compute the child's number and mark that number present. Return the first unmarked number, starting at zero.
4. Compare all memoized values with the certificate in increasing order of vertex mask, check the root against the claimed number, and reject any extra or missing bytes.

A flood from one vertex marks exactly the reachable vertices, by induction on distance for coverage and by tracing each new mark to an earlier one for soundness. Step 2 therefore accepts exactly the deletions in the equation. A vertex or edge of an induced subgraph is already in the original list. Each call descends in cardinality, so Step 3 computes $`G`$ by the same induction, including zero on the empty set. Each position fits in a 64-bit unsigned mask, as the largest graph has 52 vertices. The mex in any visited state is at most its order by induction, since each option has smaller order. The implementation also checks for overflow of its mex array. The checker never uses certificate numbers to select moves or to compute values.

### Certificate coverage

Mask $`S`$ is the integer $`\sum_{v\in S}2^v`$. The gzip stream for each graph decompresses to **one unsigned byte per position**, with no header, in increasing mask order starting with the empty position. All connected induced subsets of a tree are reachable here. To see this, fix a nonempty connected target. As long as an outside vertex remains, choose an outside vertex farthest from the target. It has exactly one neighbour towards the target, because two such routes would give a cycle using the connected target. All other neighbours would have greater distance. Thus it is a leaf and can be removed singly. The empty set is also reachable by removing the final vertex.

The connected subsets containing path vertices have exactly a nonempty path interval $`[l,r)`$ and any subset of the leaves whose parents lie in that interval. The only other nonempty connected subsets are individual added leaves. Thus with $`b(l,r)=\#\{j:l\le a_j<r\}`$ and $`t`$ added leaves, the total including empty is

```math
1+t+\sum_{0\le l<r\le p}2^{b(l,r)}.
```

[makecert.cpp](makecert.cpp) enumerates those intervals and their submasks, sorting the resulting pairs by vertex mask. The independent graph recursion gives the following counts and agrees at every byte.

| Stream | Positions including empty | Root value |
|---|---:|---:|
| [12.bin.gz](12.bin.gz) | 848,269 | 12 |
| [13.bin.gz](13.bin.gz) | 3,766,450 | 13 |
| [14.bin.gz](14.bin.gz) | 13,246,880 | 14 |

### Final mex operations

The following are the full root calculations printed by the graph checker. For the long middle column, read left to right in vertex order $`p,p+1,\ldots,p+t-1`$. A dash means no such move. A pair in braces is removed together.

| Graph | Single path vertex → value | Single added leaf → values in order | Edge → value |
|---|---|---|---|
| $`C_{12}`$ | — | 0, 1, 4, 3, 8, 9, 9, 7, 6, 4, 11, 4, 10, 1, 4, 2, 2 | {0,25} → 5, {24,41} → 1 |
| $`C_{13}`$ | 0 → 0, 29 → 2 | 2, 4, 6, 8, 5, 10, 12, 11, 7, 4, 4, 9, 3, 8, 5, 4, 9 | {0,1} → 3, {28,29} → 1 |
| $`C_{14}`$ | 0 → 0, 32 → 5 | 2, 6, 3, 4, 7, 11, 6, 10, 13, 11, 10, 12, 5, 9, 6, 8, 7, 4, 1 | {0,1} → 5, {31,32} → 1 |

In row $`g`$ the set of numbers is exactly $`\{0,\ldots,g-1\}`$. This proves the theorem by certified finite computation. In particular, removing $`\{0,25\}`$ is essential to realizing 5 in the first row.

## Why the interval and Lean calculations implement the same game

Call a spine site together with its possible single pendant vertex a column. Record a connected position by a word of columns. The following moves suffice up to isomorphism.

* Remove any existing pendant.
* Remove the entire first or last column, whether of size one or two.
* Remove two consecutive columns at either end if both have size one.

Every listed move removes a connected set of size one or two and leaves a connected graph or nothing. For the converse, a deletion avoiding the spine must be a single pendant, since distinct pendants are nonadjacent. If some spine vertices are deleted and some remain, the deleted spine vertices form a consecutive block by connectivity of the deletion. The block must be at one end by connectivity of the remainder. No pendant of a deleted spine vertex can remain, since it would be isolated from the remaining spine. Conversely a pendant whose parent survives cannot be part of this deletion, because it would be isolated in the deleted set. Thus the deleted columns are whole. The size bound gives exactly the last two rules.

If all spine vertices are deleted there were at most two columns. If no pendant survives this is a whole-column move or two bare columns. If a pendant survives, it must be the sole remaining vertex. On a single decorated column, removing its pendant instead leaves an isomorphic singleton. On two columns the deletion must have taken the two spine vertices and there was exactly one pendant. Taking the decorated end column instead leaves a singleton. These exhaust the short exceptions. Isomorphic positions have equal values by induction, because any isomorphism transports deletions and their remainders in both directions. Repeated values do not affect mex.

This proves equality of the word and graph values by induction on order. The interval generator implements these three rules with local submasks. The Lean proof uses global bit indices, ignoring bits belonging to columns already removed. See [lean/faithfulness.md](lean/faithfulness.md) for the correspondence and the kernel checks. Both methods are independent of the candidate search. No enumeration cutoff, reduction by periodicity, or assumption about how high a value can be is needed for the theorem.
