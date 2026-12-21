# Patterns, evidence and limits

## Proved

* **One Poisson per block.** [proof.md](proof.md) §§1–6 give the all-capacity equality. For every $C>1$ the maximum of $D-CB$ has the same reduction. At the sharp $C$, the successive cumulative means are positive, strictly increasing deadlines. Section 7 proves uniqueness of the vector of capped laws even in the supplied compact family. Positive Bernoulli components, including deterministic successes, are excluded from minimizers there.
* **Weighted comparison.** The sign in (9) holds on each diagonal separately for every Bernoulli prefix and nonincreasing nonnegative deadlines. See §§4–5 and [Lean scope](lean/README.md).
* **Ordered-CDF directions.** All nonempty proper prefix derivatives at the Poisson optimizer are strictly positive and the common derivative is zero, counting the repeated tail. Section 9 proves this for every capacity and obtains a strict local minimum. The empty set of proper prefixes at $k=2$ is harmless.
* **Certified finite observations.** [certify.py](certify.py) verifies sharp intervals of width $10^{-60}$ for $k=2,\ldots,12,16,20,25,32$. The values increase over these tested capacities. [crosscheck.py](crosscheck.py) verifies that the minimum ratio derivative over proper prefixes decreases over the tested capacities starting at 3. For example the intervals at $k=3,10,12,32$ are respectively $[322630,322631]10^{-7}$, $[153723,153724]10^{-11}$, $[191482,191483]10^{-13}$ and $[656528,656529]10^{-39}$. No asymptotic conclusion follows from the finite observations.

## False stronger sign

It is false that the reward after the trial decreases in its probability in every path state separately. Section 3 gives a family with $W'_2>0$ on positive-probability states. The averaged sign is essential.

## Still open here

* **Global exactness of the ordered-mean relaxation.** Supported by the local theorem above and the small searches in [base/CONJECTURES.md](base/CONJECTURES.md). The comparison for Bernoulli prefixes uses log-concavity and the monotonicity of conditional survival. Arbitrary lists of ordered matched means need not even give log-concave masses. For example taking cutoff means $2,2,0$ at indices $0,1,2$ gives masses $e^{-2},2e^{-2},1-3e^{-2}$. The middle mass squared is smaller than the product of its neighbors since $e^2>7$ by the exponential series. This blocks an automatic extension of the proof.
* **Shape of the optimal increments.** The last optimal mean is strictly largest at each of the 14 tested capacities greater than 2, certified by subtracting successive deadline enclosures in [crosscheck.py](crosscheck.py). This supports the conjecture that it is largest at every capacity greater than 2. Strict increase of cumulative deadlines alone gives no ordering of the increments. No general ordering or large-capacity asymptotic is asserted.
