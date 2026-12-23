# Open questions

Nothing on this page is proved unless it says so. The notation is that of [proof.md](proof.md), with $`r_H=\sigma(\sigma+\beta+3)/(\sigma-\beta-1)`$ and "the bound" for (B).

## 1. Does the bound hold whenever the steady states are linearly stable?

**Question.** For $`\sigma>\beta+1`$, does the bound hold for all $`1<r\le r_H`$, without any condition on $`(\beta,\sigma)`$?

* **Known:** Theorem B, that is, the ranges (a) to (h). The [README](README.md) lists what they leave out, for example $`4<\beta<6`$ with $`3(\beta+1)<\sigma\le8(\beta+1)`$ (mostly closed by the extra row in Section 3), all $`\beta<1/10`$, and all large $`\sigma/(\beta+1)`$.
* **Evidence:** semidefinite programs with quartic $`V`$ were sharp up to $`r_H`$ on a grid with $`\beta`$ from 0.1 to 100 and $`\sigma`$ up to about $`10(\beta+1)`$. This is floating point. The grid and the programs are not published here, and no referee has checked them.
* **Warning:** Earlier semidefinite programs show small misses near σ = 40(β+1), so quartic V may not suffice for every σ. These are misses of the method, not counterexamples. On our [earlier page](../lorenz-mean-x2z/CONJECTURES.md), degree 6 was sharp within rounding at $`r_H`$ for $`(\sigma,\beta)=(100,2)`$ and $`(300,1)`$, where degree 4 was slightly off.

## 2. A stronger bound on a frequency

**Conjecture.** Let $`\sigma>\beta+1`$, $`1<r\le r_H`$, $`A=\sigma+\beta+1`$ and $`C=2\sigma\beta(r-1)`$. For every invariant probability measure

```math
\int\varphi'^2\,d\mu\le\frac CA\int\varphi^2\,d\mu .
```

The number $`C/A`$ is at most $`\omega^2`$ exactly when $`r\le r_H`$. So by Section 2 of [proof.md](proof.md) this would answer question 1 with yes.

* **Evidence, numerical only:** semidefinite programs of degree 6 gave a ratio of at most 1.000 wherever the solver converged. The well-resolved part of the branch of periodic orbits born at $`r_H`$ satisfied it too. That second run used a loose test of accuracy and was not repeated with a strict one, so we quote no table.

## 3. How far does the present method go?

This is about the method, not about the bound. The proof of Theorem B needs the four inequalities (7) of [proof.md](proof.md). A floating-point search by the first referee suggests that at $`r=r_H`$ they can be met only for $`\sigma\le C^{*}(\beta+1)`$, with these values:

| $`\beta`$ | 1/10 | 8/3 | 10 | 100 | very large |
|---|---|---|---|---|---|
| $`C^{*}`$ | 23.0 | 16.55 | 10.16 | 4.62 | about 2.449 |

* At $`\beta=8/3`$ this means $`\sigma`$ up to about 60.7. Range (e) stops at 60.
* So the constant $`12/5`$ in range (a) cannot be raised much for large $`\beta`$ with this method.
* The missing range $`4<\beta<6`$ with $`\sigma`$ between $`3(\beta+1)`$ and $`8(\beta+1)`$ lies below these values. Three choices we tried failed. The row $`a=c=1/2`$, $`\rho=-\left(\frac34+\frac\beta{10}\right)`$, found by the AI referee on our other machine, proves the bound for $`4\le\beta\le6`$ and $`\sigma\le\frac{27}4(\beta+1)`$, up to $`r_H`$. Two separate programs in exact fractions prove the inequalities (7) for it. One of them can be repeated with `python3 checks/extra_row.py` (needs `sympy`, 40 seconds). This row is not part of Theorem B and not in Lean. The rest of the range is open.
* For $`\beta\to0`$ with $`\sigma`$ close to $`\beta+1`$ the inequalities fail as well, for example at $`\beta=0.001`$.

**A heuristic reason why no fixed degree may suffice.** For fixed $`\beta`$ and $`\sigma\to\infty`$ the motion near $`C_\pm`$ looks, after rescaling, like an oscillator with energy $`w^2/2+\beta(X^2/2-\ln X)`$. At $`r_H`$, equality in the frequency bound then holds to leading order on all of its orbits. So a proof for all $`\sigma`$ may need logarithms, or a degree that grows with $`\sigma/(\beta+1)`$.

## 4. Above the Hopf value

Our [earlier page](../lorenz-mean-x2z/README.md) shows that for $`\sigma`$ above a number $`\sigma^{*}(\beta)>\beta+1`$ the bound fails for all large $`r`$. It asks whether the bound holds for every $`r>1`$ when $`\sigma\le\sigma^{*}(\beta)`$. Theorem A answers this for $`\sigma\le\beta+1`$, with yes. For $`\beta+1<\sigma\le\sigma^{*}(\beta)`$ and $`r>r_H`$ it is open.

## 5. Where does every trajectory converge?

For $`\beta\ge2\sigma`$ every trajectory converges to a steady state, for every $`r>1`$ (Section 1.6 of [proof.md](proof.md)). For $`\sigma>(2\beta+1)/3`$ this is false for large $`r`$ (Ovsyannikov and others).

**Question.** What happens for $`\beta/2<\sigma\le(2\beta+1)/3`$? Ovsyannikov, Rademacher, Welter and Lu report simulations for $`\sigma<(2\beta+1)/3`$ in which the steady states "appear to be global attractors". The first referee's runs agree: in about 8000 numerical runs with $`\sigma\le\beta+1`$, none with $`3\sigma<2\beta+1`$ failed to converge. The answer may be in papers we could not read, see [PRIOR_WORK.md](PRIOR_WORK.md).
