# Scope of the kernel checks

Run from the parent directory with Lean 4.33.1 and the supplied Mathlib build.

```sh
export FC="$HOME/lean/formal-conjectures"
systemd-run --user --scope -q -p MemoryMax=8G ./lean/check.sh
```

[Jackpot.lean](Jackpot.lean) formalizes the main conditioning and inequality steps in [§3](../proof.md). It uses arbitrary finite types of outcomes, first-success indices and layers. There is no restriction on the number of slots or layers. The statements use real weights and finite sums. Only hypotheses actually used by an inequality are required.

* Take $\Omega$ to be the product of all trial outcomes in §3, $p$ their probability masses, $H$ the highest count, $R_i$ its strict suffix and $S_j$ the lower prefix counts. Use the indicator $e_i$ of first success at $i$. The structure `First` assumes the partition identity, the pointwise suffix identity on each event, the weight equation $q\lambda_i=\Pr(e_i=1)$, and independence of each event from its own suffix in expectation against arbitrary functions. These hold by independence of disjoint sets of trials. Constructing this space from input Bernoulli parameters is part of the paper argument.
* `first_success` gives the mixture identity for any function. `first_cap` supplies the cap identity needed in `jackpot` and `first_vector` gives every coordinate of the initial mixture. Natural subtraction is truncated, so $H-1=0$ when $H=0$ in the cap identity.
* `compose` and `mix_run` verify the semigroup identity on indices and mixture preservation by any list of expected shifts. Positions are one-based. Each entry in the list of shifts contains the index $j$, probability weights and a function representing the count on a finite space. Each expectation operates on the already averaged vector.
* `jackpot` proves (5) including the pointwise cap inequality, averaging and the premium estimate. Its hypotheses include $R_i\le H$, nonnegative layer drops $z_{ij}=\Delta_{ij}$ summing to at most one per $i$, the normalizations for $q,A,\lambda$, and the cap mixture identity. The original price drops in its conclusion are written as averages. `transfer` proves the linear implication for $c\ge0$ given this comparison of benchmarks.
* The kernel reports only propext, Classical.choice and Quot.sound, or subsets, for the six printed results. There is no use of sorry or native_decide. The interpretation of these lemmas, the rest of the all-capacity proof, and the certificate checker's arithmetic specification are mathematical arguments outside Lean.
