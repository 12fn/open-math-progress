# Referee audit: cubic neighbourhood design at order 34

**Verdict: SOUND WITH GAPS.** The headline claim, that a design exists at order 34, checks out completely. The gaps are documentation and coverage issues. None of them undermines the order-34 result.

## 1. Definition used

The definition is reconstructed from proof.md ("Statements" and "Reduction"). RESULT.md quotes only the exception clause of Thm 5.2. It does not quote the definition.

* **Points:** n labels.
* **Graph:** G, a simple cubic graph on the points.
* **Blocks:** the n closed neighbourhoods N[x] = {x} ∪ N(x), each of size 4, plus a set of extra 4-subsets (the remainder).
* **Balance:**
  * Every point has the same replication r = (n+2)/3.
  * Every pair that is an edge of G lies in exactly 2 blocks.
  * Every other pair lies in exactly 1 block.
* **Girth at least 5:** this follows from the balance condition. A triangle pushes an edge's count above 2, and a 4-cycle puts a non-edge in 2 blocks.
* **Counting:** this forces n(n-10)/12 remainder blocks, which is 68 at n = 34. I re-derived the reduction A_H = J + 2I − A − A² and the Gram identity MMᵀ = 8I + J − A − A² at n = 28. Both are correct.

## 2. Independent verification of cert/34.txt

The checker is `refcheck.py`. I wrote it from the definition above and shares no code with check.py. It finds girth by BFS and connectivity by DFS, counts all 561 pairs in a full matrix, and checks block distinctness and replication.

| Property | Result |
|---|---|
| 34 points, 51 edges, simple, cubic | pass |
| Girth | 5 (so at least 5) |
| Connected | yes |
| Blocks | 34 + 68 = 102, all of size 4, all distinct |
| Replication | 12 at every point |
| Edge pairs | all 51 lie in exactly 2 blocks |
| Non-edge pairs | all 510 lie in exactly 1 block |
| Claimed permutation s | order 4, preserves both the edges and the block set |

Mutation test (`mutate_ref.py`): every corruption was rejected. The corruptions were:

* a wrong header;
* a dropped block;
* a duplicated block;
* an extra block equal to a neighbourhood;
* a repeated point, an out-of-range label, and a 5-element block;
* a duplicated edge, and a loop;
* 240 random point swaps between remainder blocks (these keep replication unchanged);
* 283 random edge 2-switches (these keep the graph cubic).

Other checks:

* Their `check.py` passes.
* `lean/make.py --check` passes.
* I recompiled `lean/Order34.lean` on a scratch copy. It completes in about 5 s, and `exists_order_34` depends only on `[propext, Quot.sound]`.
* The Lean statement itself is faithful: cubic and symmetric adjacency, the common-neighbour girth test, a connectivity rank, and replication (n+2)/3 with multiplicity 2 for edges and 1 otherwise.

## 3. Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md, opening; proof.md, "Statements" | Medium (documentation) | The definition is paraphrased, not quoted. Only the exception clause of Thm 5.2 is quoted verbatim. I had no network access, so I could not confirm that Forbes–Rutherford §§2, 5 define the object exactly this way. In particular I could not confirm that Thm 5.2's "except possibly" refers to this construction (closed neighbourhoods of a cubic girth-5 graph plus a K₄-decomposition of the complement of G²) and not something stronger. Fix: quote the paper's definition, or the sentence of Thm 5.2 describing the construction, verbatim. |
| 2 | RESULT.md, order-28 bullets; proof.md, Thm B | Low (scope of audit) | I did not independently re-verify the three order-28 exclusions, the involution and orbit case analysis, or the completeness argument for the orderly quotient enumeration in verify28.cpp. I spot-checked these and found them correct: the spectral connectivity argument, the p ≥ 5 and p = 3 fixed-point reductions, and the degrees of fixed vertices under involutions. Their own audit.log shows the replays and mutations passing. Treat Thm B as computer-assisted and checked only by its authors. |
| 3 | RESULT.md, "Prior work" | Low | The prior-work search was partial: rate-limited endpoints, and Left to Solve only partially covered. RESULT.md says so honestly. Priority is not established. Email the authors before claiming it. |
| 4 | lean/Order34.lean, `Design` | Informational | `Design` does not require the remainder blocks to be distinct. faithfulness.md correctly argues that distinctness follows from the girth test, and my checker confirms it directly. |
| 5 | Folder root | Informational | `cubic-neighbourhood-designs.zip` is a 4 MB snapshot of the folder. It contains no paper copies or scrapes. |

## 4. Does RESULT.md claim exactly what is proved?

Yes.

* Order 34 is claimed settled. It is.
* Order 28 is explicitly called unresolved.
* The three exclusions are labelled joint necessary conditions, not a proof of nonexistence. RESULT.md also correctly notes that a graph automorphism need not preserve the remainder blocks, so graphs with symmetry are not all excluded.
* There is no overclaim about the other orders in Thm 5.2.

## Reproduce

From the folder:

~~~bash
python3 audit-opus/refcheck.py cert/34.txt
python3 audit-opus/mutate_ref.py
~~~
