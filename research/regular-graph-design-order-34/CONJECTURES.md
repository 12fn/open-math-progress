*Update, 21 December 2026: order 28 has since been excluded by computer search, see [cubic neighbourhood design spectrum](../cubic-neighbourhood-design-spectrum/README.md). The text below is the record from 20 December.*

# One conjecture

**There is no simple cubic graph on 28 vertices of girth at least five for which the complement of its square decomposes into copies of the complete graph on four vertices.**

I lean towards this negative answer, with limited confidence. The data behind that judgment are exactly these exhaustive restrictions at 28.

* Every graph with girth at least seven, all 21 isomorphism types, fails even when arbitrary blocks are allowed. The independent count with a labelled radius-three tree fixed is 486,144,000.
* Every bipartite graph meeting the degree and girth requirements fails, including disconnected cases. The 11,416 types account for 1,815,067,494,583,200 labelled systems. Among them 11,228 have explicit separating integer weights and 188 have complete negative block searches.
* All invariant completions under a prime-order permutation fail. The full ranges and counts for 2, 3 and 7 are in [cert/28.txt](cert/28.txt) with interpretation in [proof.md](proof.md). This includes involutions with fixed vertices. It covers every possible nonidentity symmetry of a completed design.

Run `./run ./audit.sh` to reproduce this evidence. These are different restrictions and are not a random sample. High girth avoids the short-cycle constraints, and symmetry supplied the construction at 34, so the failure of both routes at 28 weighs against existence. The bipartite calculations show that even a fractional relaxation can be restrictive. None of this rules out one exceptional asymmetric completion.

## Where the attempts stopped

* Random graph lifts with actions of order three and four suggested trying a systematic symmetry search. The prime-order argument completes this method but applies only if some automorphism survives in the block set.
* Rooted trees and incidence triples give tractable enumeration for high girth and bipartite graphs. At girth five or six the radius-three tree can have collisions. Without a bipartition the incidence enumeration no longer applies.
* For an arbitrary graph I tried direct minimum-column exact cover, a spectral filter from the incidence Gram matrix and iterative nonnegative least squares to find separating weights. The spectral condition is only necessary. Weight search can fail to separate, in which case a much more expensive integral search remains. I used no floating-point failure or timed sample as negative evidence. There is no complete traversal of the remaining graphs.
* On a pentagon the ten-point intersection bound in the proof forbids certain nearby edges and common neighbours. It does not eliminate pentagons with sparse second-neighbour intersections, and gives no contradiction at girth six.

No conjecture about arbitrary designs omitting the closed neighbourhoods is intended.
