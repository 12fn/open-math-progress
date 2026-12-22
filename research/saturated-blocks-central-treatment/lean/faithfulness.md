# What the formal proof checks

Run from this folder's parent with a built Mathlib in the formal-conjectures checkout.

```sh
FC=/path/to/formal-conjectures lean/verify
```

The script uses the checkout's toolchain and compiled libraries, rebuilding the four modules from the earlier AR(1) page and then the four new modules. All generated modules go in this directory. The successful [clean run](verify.log) used Lean 4.33.1 with warnings as errors. The printed axiom lists for the central results contain only `propext`, `Classical.choice` and `Quot.sound`.

## Main statement

See [Maximum.lean](Maximum.lean), theorem `Centre.jin_morgan_max`. For every layout $`S`$ with the stated central star structure, it proves that $`S`$ is connected, that the E-value of $`S`$ is an attained maximum, and that for every connected layout $`D`$ of the same parameters the maximum for $`D`$ is attained and $`E(S)\le E(D)`$. Here are the definitions used to read the statement.

| Lean name | Mathematical meaning |
|---|---|
| `Layout b k v` | Any function taking a block and plot to a treatment, all zero-based |
| `Star S c u` | Treatment $`u`$ at plot $`c(p)`$ of each block, every label off those plots unique to its position |
| `Middle i` | $`k\le 2i+2`$ and $`2i\le k`$, exactly the central choice or choices |
| `ord`, `BlockPSD ρ k` | Nonincreasing lags below $`k`$, and nonnegative $`Q(z)=\sum_{ij}\rho_{\lvert i-j\rvert}z_i z_j`$ for every real vector |
| `Balanced x`, `contrast D x` | Each block's weights sum to zero, and the treatment coefficients sum the weights assigned to each label |
| `Connected D` | Every zero-sum treatment vector is the contrast of some balanced weights |
| `units v` | Treatment vectors of sum zero and sum of squares one |
| `variances D ρ` | All values $`\sum_p Q(x_p)`$ for balanced weights with contrast in the unit set |
| `EValue D ρ` | Supremum of this set, proved to belong to it and dominate all its members |

The hypotheses on the correlation are weaker than Jin and Morgan's. Positive definiteness implies the required nonnegativity, including at the zero vector. Diagonal normalization and the lower bound on the last correlation are unnecessary. Although $`\rho`$ has domain $`\mathbb N`$, `jin_morgan_max` places no order assumption on unobserved lags. The lemma `finite_order` explicitly caps the lag at $`k-1`$ without changing $`Q`$.

## Proof map

* [The modules from the AR(1) page](../../saturated-blocks-ar1-correlation/lean/faithfulness.md) supply prefix sorting, expansion into differences, combinatorics of connected layouts, the norm formula for two linked blocks and existence of a star for any prescribed anchors. The subadditive and AR(1) hypotheses of the earlier theorems are absent from the new comparison.
* [Fold.lean](Fold.lean) proves the four-position variance inequality in `rectangle`. `foldAt` uses the absolute pair sum and absolute pair difference divided by two. `foldQ` sums over pairs of reflection orbits. The factor of four in `interaction_sum` counts both orientations for each orbit even at a fixed point. `compareExtra` handles an extra right plot. `foldStep` resets the anchor and gives (5), even for a plot left of the centre.
* [General.lean](General.lean) proves (8) and outward moves, then compares arbitrary anchors with either centre. `linkedBound` scales arbitrary vectors in a pair of blocks to cancel the shared coefficient. At least one satisfies its single-block bound, since otherwise their combined estimator violates the competitor's bound. This avoids choosing eigenvectors. `jin_morgan` proves transfer of bounds for all balanced weights. `exists_jin_morgan` constructs a central optimum.
* [Model.lean](Model.lean) proves the equivalence of connectedness and the trivial-kernel condition `Saturated` when bk + 1 = b + v. It adjoins one scalar at a pivot treatment to obtain a square linear map to block and treatment totals. Invertibility gives existence and uniqueness. Rescaling gives the comparison directly for unit treatment contrasts.
* [Maximum.lean](Maximum.lean) proves nonemptiness and compactness of the unit contrast set. The estimator depends continuously on its contrast via the inverse of the augmented map. The maximum exists, and applying the bound transfer at the competitor's maximum gives the stated inequality.

The identification of these algebraic definitions with the statistical model is in [proof.md §1](../proof.md). In particular the interpretation of the quadratic form as a variance, and the identification of the unit-contrast maximum with a largest covariance eigenvalue, are mathematical explanations outside Lean. The optional strictness argument in §4 and the general minimax formula in §1 are also on paper.
