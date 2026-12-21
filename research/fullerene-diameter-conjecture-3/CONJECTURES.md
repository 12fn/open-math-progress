# Patterns beyond the proof

**Unproven in general.** These are extrapolations, with no claim of novelty. Conjecture 3 itself is false. No universal formula below was used to check it.

## Data and reproduction

Let $D$ denote the diameter, $E$ the maximum distance with at least one endpoint incident with a pentagon, and $P$ the maximum with both endpoints incident with pentagons. All use distances in the entire graph. Write

$$H=\max(6i+4j,2i+6j)-1+\mathbf1_{j=2i}.$$

Run `python3 check.py` and `python3 audit.py` from the project root. For each row the checker verifies $P=E=H$ and checks the stated criterion for a strict excess in the sample. It prints the verified diameters. Subtracting $H$ gives this complete evidence table.

| $i$ | $j$ in order | $D-H$ |
|---|---|---|
| 1 | 1 through 8 | 0, 0, 0, 0, 0, 0, 0, 0 |
| 2 | 2 through 8 | 0, 1, 0, 1, 0, 0, 0 |
| 2 | 10 | 0 |
| 3 | 3 through 10 | 0, 1, 1, 1, 1, 1, 0, 0 |
| 4 | 4 through 13 | 0, 1, 1, 1, 2, 2, 1, 1, 0, 0 |
| 5 | 5 through 16 | 0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0 |

The [finite lemma](proof.md) gives the underlying $D$ values. A single case can be rerun with e.g. `python3 check.py 4 8`. The generator `python3 search.py` is optional. These computations are small in first index, so inferences about transition slopes are especially tentative.

## 1. Pentagon eccentricity

**Conjecture.** For all integers $1\le i\le j$, $P(i,j)=E(i,j)=H(i,j)$.

Evidence is the exact agreement at every pair above, including the extra unit at $j=2i$. By icosahedral symmetry the pentagon vertices form a single orbit when the pentagons are disjoint. It is plausible that the farthest point from such a vertex can be chosen on the opposite pentagon. The change of linear form at slope 2 is consistent with the degeneration of the parallelogram in MATCH Figure 5.

I compared the two restrictions on endpoints by inspecting the certified distance rows. That method proves exact values only on the finite sample. I also examined the parallelogram and block argument in the paper. A path drawn to a particular pentagon gives no upper bound to all other targets, and a planar minimum in one unfolding does not exclude a shorter path using another unfolding. I did not obtain a uniform comparison over all target positions and seams.

## 2. When pentagon vertices attain the diameter

**Conjecture.** For positive $i\le j$, $D>E$ if and only if $i<j<3i$ and $(i,j)\notin\{(1,2),(2,4)\}$.

The table shows the same cutoff at $3i$ in all five rows, with positive discrepancies extending to $3i-1$ for $i\ge2$ and occurring as early as $i+1$ for $i\ge2$. At slope 2 the first five diameters are $14,28,43,58,72$, with pentagon eccentricities $14,28,42,56,70$. This contradicts simply extrapolating the early values by scaling. For $j=i+1$ the verified values agree with the previously stated $10i+4$ of Dantas et al., Theorem 11. I treat this line as prior work, not a new conjecture.

The actual off-pentagon maximizing pair in $(3,6)$ shows what a proof based only on pentagons misses. I tested the consecutive-slope split $(2,3)$ as a predictor in the transition range. In index notation, $(1,2)+(1,3)$ and $(1,2)+(2,6)$ give the right totals at $(2,5)$ and $(3,8)$, but $(4,8)+(1,3)$ already fails at $(5,11)$. The cancellation proof only forces some split to fail. It says nothing about where diameter endpoints lie. The search and row checks do not give a formula for the excess in this range.

## Consequence suggested by both patterns

**Unproven generalization.** For all $j\ge3i>0$, $D(i,j)=6j+2i-1$. This would imply the proposed additivity whenever both integral slopes are at least 3, by substitution. MATCH Theorem 4 and equation (6) address integral slopes greater than 2. The generalization here includes every intermediate rational slope as well.

All sampled entries in that range have zero excess, including the points $j=3i+1$ for $2\le i\le5$. The same two linear terms then compose exactly under addition of indices. The homothetic picture alone cannot prove equality of shortest paths, and it does not justify the passage from one block to a sum of different slopes. I have no proof of the generalization. I saw no stable additional rule for the exact positive excess that I would put forward on these data.
