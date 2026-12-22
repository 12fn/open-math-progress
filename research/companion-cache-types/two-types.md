# What changes with just two types and two shared slots?

> **Computer-assisted proof by the AI session that built this page, recomputed by a second AI referee with separate programs. No human review or Lean proof.** The AI referee had found a cycle for the missing-page adversary and bounds of 4.90 and $`89/18`$. The explicit period, the argument for arbitrary inputs and the matching lower check below were developed separately. [Earlier calculation and credit](bypassing.md#fewer-types).

Both players must store every miss. Neither may rearrange. There are exactly two types A and B and two shared slots. These results concern the **specified page sets**.

| Dedicated slots A, B | Pages A, B | Optimal deterministic ratio |
|---|---|---|
| 1, 1 | 3, 2 | 4 |
| 2, 1 | 3, 3 | $`89/18`$ |

In each row the whole page set fails to fit and deleting any one page makes it fit. Indeed the remaining pages can fill the dedicated slots first, leaving exactly two for shared storage. Yet in the second row the ratio is strictly less than the five slots. The number of slots alone does not give the answer.

## An online rule for the six pages

Name the A pages 0, 1, 2 and the B pages 3, 4, 5. Start a **virtual** cache with contents $`(0,1,3,2,4)`$ in slots A, A, B, shared, shared. Its only missing page is 5. Use this block of 89 digits.

```text
52014351201234532014531201254352012435201234532012453201254352012043501234532012045301254
```

Append the same block with 3 and 4 exchanged. Call the resulting word of length 178 $`W`$. Repeat it forever.

* Ignore hits in the virtual cache.
* On each virtual miss, the incoming page is the current digit. Evict the page named by the **next digit of the word** and load the incoming one in that slot. Advance one digit. The word is fixed in advance, so the rule needs no future input.

For example the first miss loads 5 over 2 in a shared slot. The next loads 2 over 0 in the first A slot. [The period check](checks/period.py) verifies every replacement, including the wrap to the beginning. It checks that the virtual cache returns to the same ordered placement. Thus the virtual misses on *any* input form a prefix of the repeated word.

**From empty.** On a real miss, load the page into the slot holding it in the virtual cache just after virtual service. Leave the real cache alone on a real hit. By [lazy simulation](proof.md#2-a-lazy-simulation), real cost is at most virtual cost plus five. The virtual rule runs on every input request, even when the real cache hits.

**Why other requests do not spoil the comparison.** Deleting requests cannot increase the offline minimum. Follow an optimal full run virtually, including its writes on deleted requests, and serve only retained requests for real. The same disagreement count starts at zero because both caches start empty. Every real miss cancels a disagreement and every virtual load creates at most one. Thus the cost on the retained subsequence is at most the full cost. This is why it suffices to lower-bound offline cost on the word of virtual misses.

## Offline cost of repeated periods

Keep a vector indexed by ordered physical caches, including partially empty ones. Initially only the empty entry is finite, with value zero. For each digit, send the cost of a hit to the same entry. On a miss send the cost plus one to **every** compatible single replacement. Take the minimum at each destination, treating absent entries as infinite. This is exact demand service.

Write $`v_j`$ for the vector after $`j`$ copies of $`W`$. The [integer check](checks/period.py) establishes

```math
\min v_1=40,\qquad v_2\ge v_1+36
```

coordinate by coordinate for the inequality. Both vectors have the same 496 finite entries. One period preserves inequalities and commutes with adding a constant to every entry. Induction gives $`\min v_j\ge 36j+4`$ for $`j\ge1`$.

If the virtual cache has $`178j+r`$ misses with $`0\le r<178`$, the input contains $`j`$ whole periods as a subsequence. Consequently $`\mathrm{OPT}\ge36j`$, also true when $`j=0`$. Real cost is at most

```math
178j+177+5\le (89/18)\,\mathrm{OPT}+182 .
```

For the five-page row [selective marking](proof.md#5-extension-to-unequal-capacities-and-more-types) already gives the upper bound 4.

## Lower bounds for both rows

Let $`K`$ be the number of slots and $`p/q`$ the claimed ratio. Fix a page $`z`$. While the online cache is short of full, ask for a missing page other than $`z`$. One exists since there are $`K+1`$ pages. Offline can serve this entire prefix for at most $`K`$ using the placement omitting $`z`$. If online fills, keep asking for its unique missing page. Every step costs one online.

For this suffix, [two_types.cpp](checks/two_types.cpp) uses the following finite calculation. A full placement consists of three pools of pages (dedicated A, dedicated B, shared) and one hole. Order within each pool is irrelevant. The cost $`\delta(C,D)`$ counts pages in destination pools that were absent from those same pools in $`C`$. One can keep each continuing page in place and write all newcomers into the remaining positions. This can be done successively along a whole path.

Start with zero cost for every full virtual offline placement. At each step the state records the full online placement and a normalized vector $`x`$ of minimum virtual writes. For the online hole $`u`$ compute

```math
w(D)=\min_{C\ni u}\{x(C)+\delta(C,D)\},\qquad
d=\min_D w(D),\qquad y=w-d.
```

Here $`C\ni u`$ means that the page is resident. Serve before writing. As in [§6](proof.md#6-relation-to-the-computational-certificate), the sum of the successive $`d`$ is the minimum total virtual writes. The online rule can replace **any** compatible resident. Each such choice gives an edge, carrying $`y`$ and the new online placement.

To make the graph smaller, use one reference online placement for each hole type. The dedicated counts are fixed, so the hole type determines the counts in shared storage too. Within each pool sort by page number, with all A names before B names. Matching positions, including the hole, gives a type-preserving permutation back to the reference. Apply the same permutation to **every** offline coordinate. It preserves service and distance. A single such permutation for each move suffices because the program explores all next moves. Nothing about the policy's memory is assumed.

Starting at both reference placements with zero vectors, the program inserts every successor until the list is closed. It then finds nonnegative integer labels $`H`$ by increasing them from zero and checks every edge separately for

```math
H(x)+q\ge p\,d+H(y).
```

Both initial labels are zero. Here $`x,y`$ include the online hole type. The final verification, independent of how many passes found the labels, gives these counts.

| Factor | Full placements | States | Edges |
|---|---|---|---|
| 4 | 18 | 56,649 | 169,947 |
| $`89/18`$ | 27 | 4,396,450 | 15,034,110 |

Adding the inequalities along a suffix of length $`t`$ gives $`p\sum d\le qt`$. Following the cheapest virtual path costs offline at most $`K+\sum d`$ from the prefix endpoint. For any total length $`T`$ we have forced $`T`$ online faults and offline cost at most $`2K+qT/p`$. This excludes every smaller factor.

Run `bash verify.sh` from the page folder to reproduce both calculations. The two-type state counts differ from the referee's because the referee minimized over more renamings.
