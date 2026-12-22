# What the Lean theorems say

**The Lean files treat the recurrences and do not define survival probabilities.** They start from the claim probabilities, build the coefficient sequences and prove the determinant inequalities for every index.

Run `bash lean/run.sh`. It reads a built Mathlib from a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), whose place is given by the variable `FC`. The files are compiled in a temporary folder. We used Lean 4.33.1. The four final theorems report only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## From the sources to the definitions

All declarations below belong to namespace `Ruin`. The source texts are [Grigutis and Jankauskas v3](https://arxiv.org/pdf/2102.06987v3) and [Alencenovič and Grigutis v1](https://arxiv.org/pdf/2104.14771v1).

* In Laws, a `Law` is a function on natural numbers with real nonnegative values and every finite prefix sum at most one. Any discrete probability mass function satisfies these inequalities. This deliberately weaker input suffices. The proofs do not involve random variables, infinite sums or means. For a probability mass function, one minus the prefix through index $`j`$ is exactly the strict upper tail at $`j`$.
* `conv X Y k` sums $`x_i y_{k-i}`$ over $`0\le i\le k`$. This is where independence is encoded. `conv_mass` proves the prefix bound by summing the same triangle by the other coordinate. `A` and `L` are the two middle coefficients of (7) on seasonal p. 4. The Lean `range 3` and `range 2` in those formulas include 0 and exclude 3 and 2, respectively.
* In Window, the index $`t`$ in `Kernel.q n t` counts down from the largest possible destination. It means $`p_{n,n+d-t}`$ for $`0\le t<n+d`$. There is no weight at destination zero. `Harm` is the homogeneous linear relation at reserve $`n`$ for a single coefficient column. `homogeneous` sets $`d=2`$ and $`q(n,t)=h_t`$. For a seasonal minimum $`m`$, `seasonal` takes $`d=4-m`$ and uses `survived X Y n (m+t)`. In terms of total claim $`k=m+t`$, this starts with $`s_k`$, subtracts $`x_{n+3}y_0+x_{n+2}y_1`$ for $`k=n+3`$, and subtracts $`x_{n+2}y_0`$ for $`k=n+2`$. These are precisely the two corrections in (2). The bounds and positivity at $`t=0`$ are proved. `D9` is used under $`s_0=0`$ in the final theorem, although the shifted sum itself can be defined whenever $`s_1>0`$.
* In Recurrence, `coeff K v` is defined by strong recursion. It takes its first $`d`$ elements from $`v`$. At $`i=n+d`$ it subtracts terms $`t=1,\ldots,i-1`$ from the earlier value at $`n`$, and divides by $`q(n,0)`$. Thus it implements (5)–(6) of the homogeneous paper or the seasonal recursion in §2 of [proof.md](../proof.md). The change of index to the latter is $`j=i-t`$, so the mass before correction is $`s_{i+m-j}`$. `initial` and `recurrence` prove the initial and harmonic equations for this constructed sequence. No existence, determinant or sign hypothesis on the coefficient sequences is assumed.
* `detH` starts the two columns with $`(1,0)`$ and $`(0,1)`$. In `detC` the first three rows are the identity and the fourth is $`-(1,A,L)/s_0`$. In `detB` the first two form the identity and the third is $`-(1,A)/L`$. With $`s_0=0`$, $`L=s_1+\bar X(1)y_0`$. These match the defining tables on pp. 5 and 6. The constant columns are absent from (8) and (9).
* In Volumes, `H` is the two-by-two determinant of consecutive rows. `C` and `B` are the three-by-three and two-by-two difference determinants, respectively, expanded as polynomials in the printed order. In particular `C` uses row $`n+i`$ minus row $`n`$ throughout. `D8` itself has no extra sign.

## Theorem map

| Declaration in Main | Statement |
|---|---|
| `Grigutis_Jankauskas` | Both `Strong` and `Alternates` on `Dhom` under $`h_0>0`$. |
| `seasonal8` | Both on the negative of `D8`, plus failure of `Alternates` on `D8` itself, under $`s_0>0`$. |
| `seasonal9` | $`1\le D_n\le D_{n+1}`$ for `D9` under $`s_0=0<s_1`$. |
| `counterexample` | At the two point masses at zero, `D8` at index zero is $`-4`$. Both means are plainly zero. |

Here `Strong D` asserts $`1\le(-1)^n D_n\le(-1)^{n+1}D_{n+1}`$ for every natural $`n`$. `Alternates` gives the four comparisons in the homogeneous conjecture, equivalent to the sign pattern printed in seasonal Conjecture 1.

## Proof correspondence and scope

The formal proof uses scalar projections of the convex hull argument. `Anchored` says that any upper bound for the initial window is nonnegative. This follows from the balance relation for any linear combination of the columns. `window` propagates an upper bound on the window back to all previous rows and zero. In moving the induction one step, enlarge the candidate bound to include the departing value. If the departing value strictly exceeds the proposed bound, `push` forces the incoming value to be at least as large, a contradiction. For the full-row case the bound is already nonnegative. `advance` applies this to a functional maximized at the departing row. In `stepH`, `stepB` and `stepC` the functional is the linear part of the oriented determinant in that row, with retained rows fixed. Polynomial identities and inequalities check the orientations. The formal scope is all three systems and the example with zero claims.

**Not in Lean:**

* random variables, survival probabilities, the mean, and equations (7)–(9) as statements about survival
* that the matrices are invertible, as a named theorem. It follows at once, since no determinant is zero
* the upper bound $`1/a_n`$ for one growth step, and the lemma for a general dimension
* the bounds for the inverse matrices, and the convergence of the approximations
* everything in [convergence.md](../convergence.md)
