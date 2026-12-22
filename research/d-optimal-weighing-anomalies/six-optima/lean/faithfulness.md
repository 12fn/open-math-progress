# What the Lean checks mean

Use Lean 4.33.1 with the built Mathlib in the formal-conjectures checkout. From the folder `six-optima` run `FC=/path/to/formal-conjectures bash lean/check.sh`. The script sets the import path without rebuilding or modifying the checkout. It runs one Lean worker at a time and prints the dependencies of the principal results.

## Reduction.lean

* In **Weighing.bipartite**, V is the vertex type, E is adjacency, weight is its zero-one indicator and degree is its row sum. The symmetry and no-directed-triangle assumptions hold for every simple undirected triangle-free graph. The condition high is $`5d(v)>2|V|`$ for each vertex. The result exhibits a predicate with opposite truth values on every edge. For the first family take $`|V|=2p`$, $`d(v)=p-3`$, $`p\ge16`$. The lemmas noFive, covers and independent implement the argument in [proof.md](../proof.md).
* **Weighing.shift** is a power-difference identity over a ring. In the bipartite comparison take $`A=M_1M_1^T`$, $`B=M_2M_2^T`$ for two cubic biadjacency matrices of side $`s`$, and $`C=(s-6)J`$. The complement Gram matrices are $`A+C,B+C`$ by expansion. All row and column sums of $`A,B`$ are nine, so $`CA=AC=CB=BC=9C`$. Taking traces and doubling gives preservation of differences of even adjacency traces. These matrix identifications and the trace step are on paper. Lean proves the ring implication under the stated commutation and equality hypotheses.
* **Weighing.eq3** and **Weighing.eq8** are exactly the denominator-cleared cancellations for the two design formulas over the integers. Here $`q=Q_v((pt+d)^2)`$, $`d=p-3`$, and the dense degree is $`d`$ or $`p+d`$, respectively. Both identities allow arbitrary integer parameters.

## Values.lean

The four theorems use `decide +kernel`. Each statement contains its own factor lists, descending coefficients of $`Q_v`$, and the even adjacency traces from length 2 through $`v`$. The program forms $`c=(u-9)Q_v(u)`$ and halves the traces to give power sums $`s_i`$ of a single Gram block. It checks the exact halving, the lengths and monicity, and
```math
 k c_k+c_0 s_k+\cdots+c_{k-1}s_1=0
```
for every $`1\le k\le v/2`$. The list dot product stops at the end of the reversed prefix of sums. The program also checks the sum of the factor degrees and equality with the product of the factor list in that statement at $`v/2`$ successive integers starting at zero. For $`v=34,38,40`$ that list is coarser than the factorization displayed in [proof.md](../proof.md), because some of the factors there are multiplied together. The interpretation via Newton's identities and interpolation is mathematical, external to Lean.

## Boundary

The printed dependency lists contain only propext, Classical.choice and Quot.sound or subsets. The enumeration would require formal verification of the labelled counting algorithms, their symmetry factors and the automorphism backtracking, or an equivalently large independent proof. It was not feasible to kernel-check this exhaustive argument here. The Lean statements do not assert graph coverage, trace data provenance, the cited eventual-optimality theorems or a formal derivation of the final six optimality claims.
