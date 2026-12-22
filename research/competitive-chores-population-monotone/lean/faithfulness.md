# What the Lean statements mean

The reference is [Bogomolnaia et al., journal text](https://d-nb.info/1171982321/34), Definitions 1, 2, 4 and Lemma 6. Both files use Lean 4.33.1 and Mathlib. To compile them, run `bash check.sh` in this folder. The variable `FC` must point to a formal-conjectures checkout with a built Mathlib. Only compiled library files are read from there. Section and equation numbers below refer to [proof.md](../proof.md).

## The example: [OneEntry.lean](OneEntry.lean)

* **Scaling.** Each cost row is divided by its second entry. So B has costs (7/13, 1), and C and D have costs (12/13, 1). B's disutilities 175/36 and 5 become 175/468 and 5/13. The scaling factor for B is the same before and after, so the comparison is unchanged.
* **A person's choice.** A `Bundle` is a pair of quantities. `Buy p q r d z` says that the bundle `z` is nonnegative, has cost `d = r*x + y`, earns at least one, and is no more costly than *any* nonnegative bundle that earns at least one. This is Definition 4 for the row (r, 1). Condition (3) of the paper, on chores that cost somebody nothing, does not arise because all costs are positive.
* **The markets.** `CE3 b c d` says that there are nonnegative real prices with sum 3 and bundles for B, C and D that satisfy `Buy`, cover both chores exactly, and have disutilities b, c and d. `CE4 a b c d` says the same for four people and price sum 4. Thus each predicate means membership in the set of competitive profiles of Definition 2.
* **Nothing about prices is assumed.** `Buy.freeX` and `Buy.freeY` show that nobody does an unpaid chore, so both prices are positive. `Buy.info` derives the needed conditions from individual optimization. No list of candidate prices enters.
* **The result.** `small` shows b ≤ 175/468 in every competitive outcome before entry, and `large` shows b ≥ 5/13 in every one after. `Chores.harmed` concludes that B is strictly worse off after entry, whichever outcomes are picked.
* **The markets have outcomes.** `Chores.exists3` and `Chores.exists4` give explicit competitive outcomes, so `harmed` is not empty.
* **What is left to prose.** Lean does not define a rule on all problems. A selection would have to pick one profile from `CE3` and one from `CE4`, and `harmed` applies to them. The same goes for lotteries. Lean also does not state that the prices are unique. That is in section 2 of the proof and in the Python checks. `harmed` does not need it.

## The random model: [Law.lean](Law.lean)

* **The count identity.** In `Walk`, the function a(k) is the cumulative count S_k, extended constantly after the last bin. `splits` counts the rank condition (2). `returns` counts the positive return times, including the last. `Walk.outcomes` is identity (3) for every such monotone path.
* **The weighted count.** In `Histogram`, the coefficient of degree m in `row b j` is the total weight of the occupancies of b bins that sum to m and have j positive returns. An occupancy (h_1, …, h_b) has weight 1/(h_1! ⋯ h_b!). This reading follows by induction from the initial row and `Histogram.transition`. Adding a bin of size m−i divides by (m−i)! and records a return exactly when m equals the new number of bins. For b = m = n, multiplying by n! counts labelled assignments by the multinomial formula. Dividing by n^n gives their probability.
* **The closed form.** `V j` collects the diagonal coefficients. `renewal` proves V_j = (V_j − V_{j+1})B by unrolling the transitions, and `powers` deduces V_j = T^j. In `Law`, B has coefficients n^n/n!, and T = XS is built from S' = S(S + XS') with S(0) = 1. A coefficient induction gives the formula without a Lagrange inversion library. `Histogram.mass` gives the normalized value for all 1 ≤ j ≤ n, and `Histogram.unique` is the case j = 1.
* **What is left to paper.** The continuous random variables, the null events, the reading of the weighted recurrence as a probability, the link from competitive prices to the walk for general n, the fact that different prices give different profiles, and the recursion for other distributions are proved on paper. No probability space is built in Lean.

The printed axiom reports for the named conclusions contain only `propext`, `Classical.choice` and `Quot.sound`.
