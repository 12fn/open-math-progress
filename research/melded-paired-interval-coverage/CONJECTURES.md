# Open points

None of these is needed for the theorems. The referee did not test points 2 and 3.

1. **Strict coverage inside (conjecture, ours).** If a pair can favour either side and can also agree, each with positive probability, then the one-sided error is strictly below $`\alpha`$ for every $`\alpha\in(0,1)`$. In the notation of [proof.md](proof.md): $`P(K_\Delta(S)\le\alpha)<\alpha`$.
   * Evidence: exact rational test, $`n\le16`$, $`\Delta=k/10`$, 11 values of $`\theta`$ inside the range for each ([results-exact.txt](checks/results-exact.txt)). Every excess is strictly negative where $`K<1`$.
   * The margin is very small near $`\theta=1`$ (about $`10^{-21}`$ at $`n=16`$). So this would be a statement about strictness, not a useful margin.
2. **Question, not tested.** For fixed parameters inside the range, how fast does the one-sided error approach $`\alpha`$ as $`n`$ grows?
3. **Question, no evidence either way.** Is the worst coverage of the two-sided central interval exactly $`1-\alpha`$, or strictly larger? Proposition 3 is about each side alone.
4. **Not examined.** Pairs with different differences $`D_i`$: does the interval cover their average at usual levels? It fails at very high levels, see [pairs-not-alike.md](pairs-not-alike.md).
