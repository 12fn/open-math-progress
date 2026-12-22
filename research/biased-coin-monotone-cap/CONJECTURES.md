# Patterns and evidence

## Resolved

* **Refuted, Lean and exact arithmetic.** The $`1+M`$ cap, which we had asked about for nondecreasing coins, fails with a fair initial segment and a single upward jump. See [§A](proof.md) and [Example.lean](lean/Example.lean). The same two examples refute domination of the full trial by the stationary maximum. The latter is exactly $`1+M^2`$ on this family.
* **Refuted, paper.** A uniform upper bound tending to 1 as $`M\downarrow0`$ is impossible. Section B proves a positive gap for every sufficiently small positive ceiling. Strictly increasing perturbations also violate the proposed inequality.
* **Proved, Lean.** Off-diagonal covariances are nonpositive and row sums nonnegative for all profiles. Thus 2 bounds every finite length, including the big stick, Chen's design and the power family. See [Cap.lean](lean/Cap.lean).
* **Proved, paper.** A finite trial can attain 2 only for a barrier at 1. Under the stationary moment hypotheses the supremum from balance is 2 exactly when all accessible positive biases occur on one parity of levels. For monotone coins this characterizes big stick. Among nondecreasing profiles with $`0<M<1`$, stationary equality at $`1+M^2`$ characterizes a fair initial segment followed by constant bias $`M`$. See §§1–4.
* **Proved, paper and exact finite example.** For fixed positive ceiling without monotonicity the best possible cap is 2. Odd levels alone biased give this supremum. See §4 and [witness.py](witness.py).

## Discarded routes

* **False.** For $`i<j`$ put $`H_{ij}=E[T_i\operatorname{sgn}(D_{j-1})1_{\{|D_{j-1}|\ge K\}}]`$, reflect symmetrically and use unit diagonal. Positivity for every threshold would prove the proposed bound by weighting with increments of $`b_k`$. A small floating-point search at length 30 found no failure, but the single-jump counterexample has $`(1+M)I-C_n=M H`$, disproving positivity.
* **False.** Full covariance matrices cannot be ordered strictly by the positive semidefinite order as the probabilities increase. The difference has zero trace, and $`C_{12}=-(2p_1-1)`$ can change. Even monotonicity of the largest eigenvalue under coordinatewise increases fails. Raising every level of the §A profile to its maximum gives the constant coin with $`p=101/200`$, whose maximum is exactly 1.01 and so strictly smaller.

## Open questions

The optimal monotone envelope for each fixed intermediate ceiling and its right limit at zero are not computed. Section B provides a lower bound. There is no empirical conjecture here about the exact value, the earliest length of failure or the optimal profile.
