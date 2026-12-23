# Open questions

**Everything here is unproven, except where a part is marked as shown.** Notation as in [proof.md](proof.md). For a trajectory, $`N`$ is the limsup of the time average of $`x^2z`$, divided by $`\beta(r-1)^2`$. "The bound" means $`N\le1`$ for every trajectory. The two nonzero steady states $`E_\pm`$ have $`N=1`$. They are linearly stable for all $`r`$ if $`\sigma\le\beta+1`$, and for $`r<r_H=\sigma(\sigma+\beta+3)/(\sigma-\beta-1)`$ if $`\sigma>\beta+1`$. The number $`\sigma^*(\beta)`$ is defined in Corollary 5.

## Conjecture 1. Linear stability implies the bound

*For all $`\sigma,\beta>0`$ and $`r>1`$: if $`E_\pm`$ are linearly stable, or $`r=r_H`$, then the bound holds.*

**Shown so far:** $`\sigma\le1`$ for all $`\beta`$ and $`r`$ (Remark 1), and $`\sigma=10`$, $`\beta=8/3`$, $`r\le r_H\approx24.74`$ (part of Theorem 2). [A later page](../lorenz-mean-stability-range/README.md) proves the whole case $`\sigma\le\beta+1`$, for every $`r>1`$. For $`\sigma>\beta+1`$ it proves the bound up to $`r_H`$ in eight ranges, for example $`\beta\ge1/10`$ with $`\sigma\le\frac{12}5(\beta+1)`$. The other parameters are open.

**Evidence, in floating point:**

* Optimisation over functions $`V`$ of degree 4 gives the sharp bound up to $`r_H`$, within the tolerance of the search, for ten pairs $`(\sigma,\beta)`$: (10, 8/3), (10, 1), (5, 1), (5, 8/3), (16, 4), (3, 1), (4, 2), (30, 8/3), (10, 8), (2, 0.2). For (2, 8/3) and (1.5, 1), where $`\sigma\le\beta+1`$, it does so up to 400, the largest $`r`$ tried. Program: `checks/numerics/thr2.py`.
* At (100, 2) and (300, 1) degree 4 is slightly off at $`r_H`$ (by about $`10^{-6}`$), but degree 6 is sharp there within rounding. Program: `checks/numerics/scan6.py`.
* The obstruction in Section 4 of the proof appears exactly at $`r_H`$. No other obstruction appeared in these tests.

**On degree 4:** the later page has closed formulas for a degree-4 $`V`$ in its ranges. The tests at large $`\sigma`$ suggest that degree 4 is not enough for all parameters.

## Conjecture 2. The exact threshold at σ = 10, β = 8/3

*There is one number $`r^*`$ such that the bound holds for $`1<r\le r^*`$ and fails for $`r>r^*`$. It is the value of $`r`$ where the symmetric periodic orbit of Theorem 4 has $`N=1`$. Numerically $`r^*\approx35.86448`$.*

**Shown so far:** the bound holds for $`r\le35.5`$ and fails for $`r\ge35.8645`$. So $`r^*`$ lies between these numbers if it exists.

**Evidence:**

* On that orbit $`N`$ is 0.96777 at $`r=28`$, 0.99746 at 35, 0.99982 at 35.8, 1.00038 at 36, and crosses 1 near 35.86448 (floating point, `checks/shoot.py`).
* The referee's program shows with safe rounding that $`N<1`$ on this orbit for $`r`$ between 35.8600 and 35.8640. Two separate programs show this: the referee's `audit-opus/programs/val.py`, and one written for the check on our other machine, which is not published here. With Theorem 4 it means that $`N-1`$ changes sign on the orbit between 35.8640 and 35.8645. It says nothing about other trajectories there.
* In floating-point runs whose programs are not published here, a $`V`$ of degree 10 exists at $`r=35.5`$, and none was found at 35.8. On the interval from 35.5 to 35.6 one still seemed to exist, with a tiny margin of about $`3\cdot10^{-7}`$.

**Why it is hard:** near $`r^*`$ the margin must shrink to 0, because at $`r^*`$ the sum of squares would have to vanish on a whole periodic orbit. A higher degree should shorten the gap. It cannot close it without a construction that uses the orbit.

## Conjecture 3. When the bound holds for every r

*For fixed $`\sigma`$ and $`\beta`$ the bound holds for all $`r>1`$ if and only if $`\sigma\le\sigma^*(\beta)`$.*

**Shown so far:** "only if" (Corollary 5, which uses a published existence theorem), and "if" for $`\sigma\le\beta+1`$, proved on [a later page](../lorenz-mean-stability-range/README.md). Open is $`\beta+1<\sigma\le\sigma^*(\beta)`$, where the later page reaches only $`r\le r_H`$.

**Evidence, simulation only** (`checks/numerics/between.py`, output in [between.log](checks/numerics/between.log)): 24 random starts per case, $`r=50,150,400,1000`$.

* $`\beta=8/3`$, where $`\sigma^*\approx4.076`$: for $`\sigma=3.6`$, 3.8, 3.95, 4.05 no average exceeds 1 to four decimals. At $`\sigma=4.05`$ the attracting orbit has $`N`$ about 0.970, 0.988, 0.994 at $`r=150,400,1000`$. At $`\sigma=4.2`$ it is 1.004 at $`r=1000`$.
* $`\beta=1`$, where $`\sigma^*\approx2.19`$: $`\sigma=2.05`$ and 2.15 stay at or below 1, while 2.25 and 2.4 exceed 1.

This is the weakest of the three. Simulations see only attracting motion. An unstable orbit with $`N>1`$ could exist for $`\sigma`$ slightly below $`\sigma^*`$. No certificates were computed for $`\beta+1<\sigma<\sigma^*`$ and $`r>r_H`$.
