# Replaying the exact checks

Run the command in [README.md](../README.md) from the project root. The Python programs use integer and rational arithmetic with assertions enabled. The main theorem has an independent [paper proof](../proof.md).

## Dual vertices

[vertices.tsv](vertices.tsv) lists \(q,y_2,\ldots,y_{q-1}\) separated by tabs, in lexicographic order. The single field 2 represents the empty price vector. The following are counts of minimal groups and vertices.

| \(q\) | groups | vertices |
|---:|---:|---:|
| 2 | 0 | 1 |
| 3 | 1 | 1 |
| 4 | 2 | 2 |
| 5 | 5 | 2 |
| 6 | 7 | 3 |
| 7 | 15 | 4 |
| 8 | 21 | 7 |
| 9 | 36 | 7 |
| 10 | 52 | 12 |
| 11 | 91 | 18 |
| 12 | 109 | 22 |
| 13 | 200 | 40 |

[vertices.py](../vertices.py) splits the moduli among four cores. For each nontrivial pair in (11) choose one representative \(i\) and set \(x_i=2y_i-1\). The other member has twice-price \(1-x_i\). A fixed point has twice-price 1. The box and (12) give linear inequalities in these \(d\) variables. The code drops a subadditivity inequality only if its constant is at least the sum of absolute values of its coefficients, so it is implied by the box. At a vertex the tight rows must span the \(d\) directions, since otherwise one could move a small distance along the common kernel in both directions. Conversely a feasible intersection of \(d\) independent tight rows is extreme, since both endpoints of any segment through it must make those same rows tight. The program solves every such square system by integer elimination with a common denominator, skips singular choices, checks every retained inequality and deduplicates the answers.

[verify_vertices.py](../verify_vertices.py) instead constructs the original minimal lists and clips the box by their constraints. A sum-1 list is minimal exactly when no nonempty subset sums to 0. The recursion extends nondecreasing lists, stopping before adding any zero-sum subset or after reaching residue 1. This is exhaustive since a minimal list has no proper prefix with sum 1. It terminates by the partial-sum argument in §4. The verifier checks the pair list separately, imposing those equalities from the start.

At each cut, keep all vertices in the closed half-space and add intersections with edges that strictly cross the new boundary. To see completeness, a new vertex lies on the boundary. In its minimal old face, it is relatively interior. If that face had dimension at least two, there would be a nonzero direction in the face parallel to the cut and a segment through the alleged vertex. Thus a new vertex comes from an old edge. Conversely, a crossing point on an edge is extreme after the cut, since in a convex decomposition its endpoints would have to lie on the edge and on the boundary. Old surviving vertices remain extreme.

For the edge test, the inequalities tight at both candidate endpoints define their smallest common face. Indeed the midpoint satisfies every other inequality strictly, so is relatively interior in this face. It is an edge exactly when no third vertex satisfies all the common equalities, by the vertex description of a bounded polytope. Bit sets store these tight rows, including the nonnegativity constraints. A strict crossing on an edge inherits exactly the common equalities plus the new one. The two enumerations agree on every price vector.

## Type histograms and distance

[types.tsv](types.tsv) has one row for each \(2\le n\le20\), \(1\le h\le n\). Write \(a_p\) and \(b_p\) for conditional and uniform probabilities of each **full** breakpoint type. Columns three through five are
\[
 \mathrm{TV}=\frac12\sum_p |a_p-b_p|,\qquad
 \chi^2=\sum_p\frac{(a_p-b_p)^2}{b_p},\qquad
 \epsilon_{n,h}^2\text{ of (5)}.
\]
Cauchy–Schwarz gives \(4\mathrm{TV}^2\le\chi^2\). Taking \(F(p)=a_p/b_p-1\) in (5) gives \(\chi^2\le\epsilon_{n,h}^2\), including when \(\chi^2=0\). The verifier checks both inequalities exactly.

The last two columns, for \(n\ge4\), are the signed coefficient \(\beta_{n,h}\) in (18) and the exact squared norm \(\mathbb E_\nu\rho^2\). The verifier computes the coefficient from the chromosome marginals at \(n-1,n\) using the edge eigenvalues. It subtracts that multiple of the centered count of shared edges from the density difference. It checks that the residual has mean zero, has zero covariance with the shared-edge count, satisfies (17) and accounts for all of \(\chi^2-\beta_{n,h}^2v\). Dashes denote the five smaller rows outside the appendix's range.

[verify_types.py](../verify_types.py) uses two different recurrences from the supplied work. The [insertion code](../base/verify.py) computes the full type table while [matching contraction](../base/distances.py) recovers it by taking modulus \(n+1\). The resulting vectors distinguish all parts of size 1 through \(n\). The code compares both with literal matching enumeration through \(n=7\), checks (2), marginal totals and the bound for every row, and projects \(n=18,h=1\) onto the six residue inventories in the target. Each of those six total variations is below \(1/125\). The full-type distance there is larger than \(1/125\).

For every such \(n\) and every listed modulus it also checks \(0\le\min_{y\in Y_q}b\cdot y-f(b)\le q-2\) on every integer supply \(b\ge0\) with \(\sum_{r\in R}r b_r\le n\), using the base packing dynamic program. It checks the ceiling error on every type. To regenerate the histogram file, pass the flag `--emit` to the type verifier. The vertex generator writes the vertex file to standard output.
