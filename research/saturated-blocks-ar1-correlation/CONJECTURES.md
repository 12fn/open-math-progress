# What this page left open (now proved)

**Answered.** The answer is yes for every $`k`$; see the [later page](../saturated-blocks-central-treatment/proof.md). The text below records where this page's argument stopped.

**Question (Jin and Morgan, §6).** For $`k\ge4`$, let $`R`$ be a positive definite Toeplitz correlation matrix with $`1=\rho_0>\rho_1\ge\dots\ge\rho_{k-1}\ge0`$. Is the largest eigenvalue of the covariance of differences from a central position at most the one for any other position?

By [proof.md](proof.md), §3, this single-block question is equivalent to E-optimality of the central layout, so no enumeration of designs is needed. We prove it when $`1-\rho_h`$ is subadditive. Jin and Morgan prove it for $`k=3`$ without that condition.

**Evidence.** Random and directed floating-point searches with $`k=4`$ to $`20`$ found no counterexample, including correlations for which our proof cannot apply. This is not proof.

**Where the proof stops.** At distances $`a,b`$ on opposite sides of the anchor, the relevant covariance is $`d(a)+d(b)-d(a+b)`$ with $`d=1-\rho`$. If it is negative, replacing coefficients by their absolute values can lose variance, and the reflection step can fail. This happens for admissible matrices: $`\rho_h=e^{-th^2}`$ with small $`t>0`$ is positive definite and gives a negative entry at $`a=b=1`$.
