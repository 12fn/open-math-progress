# From the statistical model to the Lean statements

The formal statement uses the variance definition in the first paragraph of Jin and Morgan §5. It quantifies over all variance upper bounds. Here is the translation, including the mathematical identifications made outside Lean.

| Paper or proof | Lean object in namespace `Centre` |
|---|---|
| Assignment D(p,i) in Jin and Morgan (1) | `Layout b k v`, an arbitrary function from block and position to treatment, all indexed from zero |
| Common treatment u, private labels elsewhere, (6) | `Star S c u`. Every non-anchor label occurs only at that exact block and position. It cannot equal the common label. There are exactly enough labels by the size equation. |
| Centre | `Middle i` requires k ≤ 2i + 2 and 2i ≤ k in zero-based indices. For k = 2h these give h−1,h, for k = 2h+1 just h. The function c can vary by block. |
| Linear estimator weights, nuisance cancellation | `Weights`, `Balanced` |
| Resulting treatment coefficient vector | `mass` sums within one block, `contrast` sums over blocks |
| Jin and Morgan (2) and full row rank of their model matrix | `Saturated D` requires bk + 1 = b + v and a zero left kernel. Block sums zero already imply the intercept sum zero. |
| Normalized block covariance, variance | `K` uses absolute differences via `Nat.dist`. `Q` is the full double sum. The total variance in `Bound` adds over blocks. |
| E-value at most L | `Bound D ρ L` is the cleared inequality in (2) of the proof for every balanced estimator, including zero. |
| E-optimality | `EOptimal S ρ` requires saturation of S and transfer to S of every nonnegative bound valid for any saturated D. |

The size equation makes full row rank exactly the rank condition of §1. Equivalently, balanced weights and treatment contrasts have equal dimension, so injectivity is equivalent to estimability of all contrasts. This proves that the formal competitors comprise exactly the connected designs. Each contrast has a unique linear unbiased estimator. For positive definite covariance the largest normalized variance exists, is nonnegative and is the least bound. Thus the bound formulation is equivalent to minimizing it. Choosing the actual E-value of a competitor as L gives one implication, and transitivity gives the converse. These linear-model facts and the connection to the pseudoinverse are the paper interpretation of the formal definitions.

## Proof map

* `Polar.lean` defines the prefix involution, pair sorting and the four-term sum `tile`. The double sum of tiles is four times Q even at fixed points. `compare_tile` and `outer` prove the interaction inequalities. `leftMove` uses the zero-based prefix endpoint s+c. `move` uses `Fin.rev` for the other side.
* `Block.lean` proves the difference expansion in `Qanchor`. `PositiveDiff` is entrywise nonnegativity of (4) of the proof, including a zero anchor row and column. `absStep` fixes the sum after taking absolute values, and `arPositive` uses the triangle inequality for distances.
* `Layout.lean` derives `binary`, `disjoint` (no second shared treatment) and `linked` from the kernel and size conditions. `pairNorm` and `pairQ` compute the exact denominator and numerator for a linked subtraction. `starSat` and `starNorm` establish admissibility and the norm bound for the proposed design.
* `Optimal.lean` proves `centralBound` and `transfer` by the direct construction at the end of §3 of the proof. `jin_morgan_ar1` proves the requested assertion for arbitrary centre choices and every 0 ≤ r < 1. `starExists` constructs labels for any anchors, and `exists_optimal` supplies a central optimum for every admissible size. `subadditive_case` proves the extension. It takes an antitone function on the naturals. A finite correlation sequence extends constantly past its last term, and subadditivity is only requested for sums below k.

The formal comparison needs no assumption of positive definiteness. The AR(1) positive definiteness proof, general minimax identity (5), strictness and characterization of equality are paper arguments. The grid is independent of the formal proof.
