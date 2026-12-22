# DONE

Item 3 is settled by a complete paper proof. I am confident in the sign and the coefficient. Two independent rational calculations agree, a finite enclosure checks the normalization, and a conditional Lean proof covers the passage from the scalar asymptotic and graph facts to the requested limits. The remaining formalization work is separate from the mathematics of the verdict.

**Best lead.** Take the Bernoulli odds to be $N^{-1}\exp(-1/\sqrt N)$ in the exact junction sum. The order $N^{-1/2}$ variation of the log block factor cancels. The gap between the Jensen and Cauchy–Schwarz estimates for the scaled entropy is then $O(N^{-2})$, which resolves both the disputed term and the next one.

**Harder follow-up.** Determine whether the limit
```math
\lim_{N\to\infty}N^4\left(z_N-F_N-\frac{17}{48N^3}
+\frac{803}{960N^{7/2}}\right)
```
exists and compute it. The present bounds allow a bounded interval on this scale. A route to investigate is a second-order expansion of the log expectation of the product, keeping covariances for block pairs sharing a bit and controlling higher joint terms uniformly in stage and dimension. The current proof does not supply that control.
