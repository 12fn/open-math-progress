# What the Lean theorem proves

The declaration **Coin.maximum_eigenvalue** states, for a natural number \(n\) with \(2\le n\) and a real \(p\) with \(1/2\le p\le1\), that \(2p\) is the greatest element of the set of real eigenvalues of the linear map of **Coin.Sigma p n**. Eigenvalues use Mathlib's **Module.End.HasEigenvalue**. **Coin.bound** separately proves the quadratic inequality for every vector. These cover the maximum in [Markaryan and Rosenberger, §4.3](https://arxiv.org/pdf/1010.0483#page=10).

## Probability model and indices

* The paper uses trials \(1,\ldots,n\). Lean uses \(0,\ldots,n-1\), with **Fin n** for the final matrix indices. The integer state before Lean trial \(i\) is the paper's \(D_i\), written \(S_i\) in the proof.
* In **Walk.lean**, **prob p s** is the probability of the positive assignment. Its three values for negative, zero and positive states are \(p,1/2,1-p\), as in §1. **Valid** contains exactly the parameter bounds. **bounds** proves the transitions lie in the unit interval.
* **avg p n s F** is finite expectation from state \(s\) for \(n\) trials. The base case evaluates the functional on zeros. The successor takes a weighted sum over \(+1,-1\), prepending that assignment with **push** and changing the state by the same amount. By expansion each history has precisely the product of its successive transition probabilities. **avg_const** proves normalization. A **Path** is a function from naturals to reals. The zero padding after the horizon is never queried in the covariance. This direct finite sum needs no background measure or assumptions about conditional distributions on null events.
* **cov** subtracts the product of means from the raw second moment of two path coordinates, always starting at zero. **Sigma** in **Efron.lean** is the matrix of these entries. The proof derives the formula from this definition, without assuming a covariance identity or an eigenpair.

## Dictionary of the proof

| Paper argument | Lean declarations |
|---|---|
| Ordinary and sign-of-assignment weighted transitions | **P**, **A**. For the latter the negative assignment contributes with a minus sign. |
| \(g_t=P^t\sigma\), oddness, zero at a tie, positivity and time monotonicity for nonnegative states | **iter**, **signAt**, **oddSign**, **tie**, **survival**. The last proof uses induction on time instead of a hitting time. |
| Conditional moments and (1) | **mean**, **diag**, **cross**, **pair**, **cov_formula**, **entry**. **K** is used only on its upper triangle, symmetrized by **symK**. |
| Two consecutive steps | **Kernel.lean**, **comm** evaluates \(PA-AP\) on \(g_t\) at every state. **coeff** is \(p(2p-1)\) times the indicator of distance one. |
| \(m_i\), \(D_{ij}\), (3) and the diagonal | **mass**, **diff**, **diff_eq**, **budget**, **capacity**, **drop_pos**, **drop_decr**. **budget** is the pointwise bound in §3. |
| Interval weights and telescoping | **Squares.lean**, **ends**, **w**, **ind**, **positive_w**, **left_sum**, **right_sum**, **decomp**. Empty intervals have zero weight. |
| Positive semidefiniteness | **Good** is nonnegativity of the double sum for every real vector. **rank_one**, **good_sum**, **psd** prove it by summing interval outer products. |
| Final step | **same** proves column equality for the symmetric kernel. **attain** uses the difference of the first two coordinate vectors. **bound** and positivity of the squared norm give the upper bound on any eigenvalue in **maximum_eigenvalue**. |

Only the main theorem and quadratic inequality are claimed as formalized. The parity alternative, the second eigenvalue corollary and the discussion of adjustable probabilities are paper arguments. No sampled parameters enter the Lean development.

## Build

Run **bash lean/run.sh** from the project root with FC pointing to the specified prebuilt formal-conjectures checkout. If unset, FC defaults to **$HOME/lean/formal-conjectures**. The script reads that checkout's built Mathlib and dependencies and recompiles all four local modules in order, with one Lean worker. The pinned toolchain is Lean 4.33.1. The final module prints the dependencies of both results, which must contain only **propext**, **Classical.choice** and **Quot.sound**. The proof uses no large finite decision procedure.
