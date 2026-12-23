# Open points

None of these is needed for the theorems. The first referee did not test points 2 and 3. The second referee supplied the partial answers in point 3 and the correction in point 4.

1. **Strict coverage inside (conjecture, ours).** If a pair can favour either side and can also agree, each with positive probability, then the one-sided error is strictly below $`\alpha`$ for every $`\alpha\in(0,1)`$. In the notation of [proof.md](proof.md): $`P(K_\Delta(S)\le\alpha)<\alpha`$.
   * Evidence: exact rational test, $`n\le16`$, $`\Delta=k/10`$, 11 values of $`\theta`$ inside the range for each ([results-exact.txt](checks/results-exact.txt)). Every excess is strictly negative where $`K<1`$.
   * The margin is very small near $`\theta=1`$ (about $`10^{-21}`$ at $`n=16`$). So this would be a statement about strictness, not a useful margin.
2. **Question, not tested.** For fixed parameters inside the range, how fast does the one-sided error approach $`\alpha`$ as $`n`$ grows?
3. **Question, partly answered.** For a given $`n`$, is the worst coverage of the two-sided central interval exactly $`1-\alpha`$, or strictly larger? Proposition 3 is about each side alone. For $`n=1`$ it is $`1-\alpha/2`$, because an upper error needs $`\Delta>1-\alpha`$ and a lower error needs $`\Delta<\alpha-1`$. Over all $`n`$ together the infimum is $`1-\alpha`$: at $`\Delta=0`$ and $`\theta=1`$ the error is the probability that the two-sided sign test has a p-value below $`\alpha`$, which tends to $`\alpha`$ as $`n`$ grows.
4. **Open for the two-sided interval.** Pairs with different differences $`D_i`$: does the two-sided interval cover their average? Each one-sided limit alone does not, at any level, see [pairs-not-alike.md](pairs-not-alike.md).
