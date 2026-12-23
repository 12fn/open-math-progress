# In the Lorenz system, when does a steady state have the largest average of x²z?

> **Checking status (23 December 2026): AI-generated, read by AI referees, no human review.** The theorems were written by an AI agent (Anthropic Claude). One separate AI referee read Theorem A. Two others read Theorem B, one after the other, and the second read the larger ranges (a) to (e). The last three ranges, (f) to (h), were written by that second referee and checked by one more AI session with its own program. **Re-checked on our other machine by a separate AI session** (also Claude): it read the whole proof, derived identity (5) again, proved the inequalities in all 16 cells with its own programs and another method, and compiled the Lean files again. It found no wrong theorem and no gap, and corrected a few sentences here. It opened no sources and made no search for earlier work. **Lean checks the bound in Theorem A and a part of Theorem B, not everything**, see below.

**For $`\sigma\le\beta+1`$ the steady states $`C_\pm`$ always have the largest long-time average of $`x^2z`$, for every $`r>1`$.** For larger $`\sigma`$ the same holds in the eight ranges of parameters listed below, for all $`r`$ up to the value where the steady states lose their stability. The first statement also covers parameters where stable oscillations exist next to the stable steady states.

**Links:** [proofs](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proof](lean/faithfulness.md) · [referee reports](audit-opus/AUDIT.md)

## In plain words

The Lorenz system is a small model of a fluid heated from below. Three numbers $`x,y,z`$ change in time by

```math
x'=\sigma(y-x),\qquad y'=rx-y-xz,\qquad z'=xy-\beta z .
```

The constants $`\sigma,\beta>0`$ describe the fluid and the shape of the flow, and $`r`$ measures the heating. For $`r>1`$ there are two steady states besides rest, called $`C_+`$ and $`C_-`$. They have $`x=y=\pm\sqrt{\beta(r-1)}`$ and $`z=r-1`$. Other motions may settle down, oscillate forever, or be chaotic.

Chaotic motion cannot be predicted for long, but its averages can be bounded. Take the quantity $`x^2z`$ and average it over a very long time. In a steady state $`C_\pm`$ the result is $`\beta(r-1)^2`$. Can any other motion do better?

David Goluskin asked this in 2018 for the classical values $`\sigma=10`$, $`\beta=8/3`$, $`r=28`$, and conjectured that the answer is no. Our [earlier page](../lorenz-mean-x2z/README.md) treats these $`\sigma`$ and $`\beta`$ for $`r\le35.5`$. Here we ask the same for other $`\sigma`$ and $`\beta`$.

**An example.** Take $`\sigma=1.9`$, $`\beta=1`$, $`r=200`$. The bound is $`199^2=39601`$. We followed two motions numerically:

| Start $`(x,y,z)`$ | What happens | Average of $`x^2z`$ |
|---|---|---|
| $`(4,\ 2.7,\ 199)`$ | settles in a steady state | 39601 |
| $`(1,\ 2,\ 139.3)`$ | oscillates forever, as far as we can see | about 37940 |

So here not every motion seems to settle down. Theorem A says that none of them can exceed 39601, however it moves. The table is an illustration, not a proof.

**Only long-time averages are bounded.** Over a short time the average can be much larger. For $`\sigma=10`$, $`\beta=8/3`$, $`r=20`$, starting from $`(30,30,40)`$, it is 3.2 times the bound at time 1, 1.02 times at time 100, and 1.002 times at time 1000.

## Exact statements

"The average" means the limsup, for $`T\to\infty`$, of the average over the time from 0 to $`T`$.

**Theorem A.** Let $`\sigma,\beta>0`$ and $`\sigma\le\beta+1`$. Then for every $`r>1`$ the greatest average of $`x^2z`$ over all motions is $`\beta(r-1)^2`$. The value is attained exactly by the trajectories that converge to one of the two nonzero equilibria.

The condition $`\sigma\le\beta+1`$ has a meaning. It says exactly that $`C_\pm`$ are stable for every $`r>1`$. For $`\sigma>\beta+1`$ they are stable only below the *Hopf value*

```math
r_H=\frac{\sigma(\sigma+\beta+3)}{\sigma-\beta-1}.
```

**Theorem B.** Let $`\sigma>\beta+1`$. Then for every $`r`$ with $`1<r\le r_H`$ the greatest average of $`x^2z`$ is $`\beta(r-1)^2`$, if $`\beta`$ and $`\sigma`$ lie in one of these ranges:

| Range | $`\beta`$ | $`\sigma`$ at most |
|---|---|---|
| (a) | $`\beta\ge1/10`$ | $`\frac{12}5(\beta+1)`$ |
| (b) | $`1/10\le\beta\le500`$ | $`3(\beta+1)`$ |
| (c) | $`1/10\le\beta\le8/3`$ | $`16(\beta+1)`$ |
| (d) | $`1\le\beta\le4`$ | $`13(\beta+1)`$ |
| (e) | $`\beta=8/3`$ | $`60`$ |
| (f) | $`6\le\beta\le10`$ | $`8(\beta+1)`$ |
| (g) | $`10\le\beta\le20`$ | $`6(\beta+1)`$ |
| (h) | $`20\le\beta\le40`$ | $`5(\beta+1)`$ |

**What Theorem B does not cover.** It says nothing about $`r>r_H`$. There the bound can fail: for $`\sigma=10`$, $`\beta=8/3`$ it fails for every $`r\ge35.8645`$, see the earlier page. For $`r\le r_H`$ these cases are open:

| $`\beta`$ | Not covered |
|---|---|
| $`\beta<1/10`$ | every $`\sigma>\beta+1`$ |
| $`1/10\le\beta\le8/3`$ | $`\sigma>16(\beta+1)`$, but for $`\beta=8/3`$ only $`\sigma>60`$ |
| $`8/3<\beta\le4`$ | $`\sigma>13(\beta+1)`$ |
| $`4<\beta<6`$ | $`\sigma>3(\beta+1)`$. Up to $`\sigma=\frac{27}4(\beta+1)`$ a later addition closes this gap, see [CONJECTURES.md](CONJECTURES.md) |
| $`6\le\beta\le10`$ | $`\sigma>8(\beta+1)`$ |
| $`10<\beta\le20`$ | $`\sigma>6(\beta+1)`$ |
| $`20<\beta\le40`$ | $`\sigma>5(\beta+1)`$ |
| $`40<\beta\le500`$ | $`\sigma>3(\beta+1)`$ |
| $`\beta>500`$ | $`\sigma>\frac{12}5(\beta+1)`$ |

**Corollary.** For $`\beta\ge1/10`$ and $`\sigma\le\frac{12}5(\beta+1)`$, the bound holds at every $`r>1`$ at which $`C_\pm`$ are linearly stable. For $`\beta=8/3`$ the same is true for every $`\sigma\le60`$.

## Where Theorem A says something new to us, and where it does not

* **The strip $`(2\beta+1)/3<\sigma\le\beta+1`$ is the main point.** Ovsyannikov, Rademacher, Welter and Lu (2023) show that here, for all large $`r`$, a stable periodic motion exists. The steady states are stable too. So not every motion converges to a steady state, and no theorem on convergence can give the bound. The number $`(2\beta+1)/3`$ also appears in work of X. Chen (1996) on orbits that leave the origin and return to it.
* **Easy or known parts.** For $`\sigma\le1`$ the bound follows from known facts (an identity in Goluskin's Table 5 and Malkus's bound on the mean of $`z`$), and for $`\beta\ge2\sigma`$ every trajectory converges to an equilibrium. Every trajectory also converges for $`r<(\beta+1)(\beta+\sigma)/\sigma`$, by a result of Leonov and others, as quoted by Parker. (The original theorem has further conditions on the parameters, see [PRIOR_WORK.md](PRIOR_WORK.md).) The substantive range is $`1<\sigma\le\beta+1`$ with $`\beta<2\sigma`$. Numerically, periodic and apparently chaotic motion exists in part of that range.
* **The proof is short once found.** It is a few lines of algebra from known identities. We make no claim that it is deep.
* **Goluskin's conjecture is not settled here.** Goluskin (arXiv:1610.05335, section 3.3 and conclusion) conjectures the bound mean(x²z) ≤ β(r−1)² at the standard parameters (β, σ, r) = (8/3, 10, 28), and proves it there up to a factor 1.0000003. We prove the sharp bound in a different parameter range, σ ≤ β+1 with every r > 1. The standard parameters are outside this range, and Theorem B does not reach them either, since $`r_H\approx24.74`$. They are treated on our [earlier page](../lorenz-mean-x2z/README.md), which proves the bound for $`r\le35.5`$. The case $`r=28`$ was claimed first by Yue Ma, see [PRIOR_WORK.md](PRIOR_WORK.md).
* **Possible overlap.** Goluskin already reports, without giving parameter values or a proof, that quartic auxiliary functions give the sharp bound at some other values of β and σ. The certificate here is quartic and makes this explicit for all σ ≤ β+1.
* **The classical case is only a check.** Theorem B contains $`\sigma=10`$, $`\beta=8/3`$, $`r\le24.7368`$. That is already on our earlier page.

## Why it works

The derivative of a bounded quantity averages to zero over a long time. So it is enough to find a polynomial $`V`$ in $`x,y,z`$ such that

```math
\beta(r-1)^2-x^2z=(\text{something that is never negative})+V' .
```

*Theorem A.* Put $`w=r-1-z`$ and $`p=x^2-\beta(r-1)+2\sigma w`$. Both are zero in the steady states. For $`\beta<2\sigma`$ one choice of $`V`$ gives

```math
\beta(r-1)^2-x^2z=C\,w^2+\frac C\beta(y-x)^2+\frac{\beta\,p^2}{(\beta+2)(2\sigma-\beta)}+V',\qquad C=\frac{2\beta(\beta+1-\sigma)}{\beta+2}.
```

The first two terms are not negative exactly because $`\sigma\le\beta+1`$. For $`\beta\ge2\sigma`$ every motion settles in a steady state, which is a separate short argument. For $`\sigma>1`$ the hidden step is a *lower* bound on the average of $`w^2`$. The upper bound on the fluctuation of $`z`$ known since Knobloch (1979) points the other way.

*Theorem B.* For $`\sigma>\beta+1`$ the bound can be restated: a certain combination $`\varphi`$ of $`x^2`$ and $`z`$ must not oscillate faster, on average, than the frequency at which the steady states start to oscillate at $`r_H`$. This is a statement about invariant measures, or on one motion about one limsup of a difference. The proof uses a quartic $`V`$ with five constants. A table with 16 cells gives three of them, and two linear equations give the others. What remains are inequalities between polynomials in three variables, which computer programs prove in exact rational arithmetic.

## What Lean proves and what it does not

Lean 4 with Mathlib checks two theorems. Only the axioms `propext`, `Classical.choice` and `Quot.sound` are used.

* **Theorem A, the bound and that it is attained**, for all $`\sigma,\beta>0`$ with $`\sigma\le\beta+1`$ and all $`r>1`$: `isGreatest_mean_x2z`.
* **Theorem B only for $`\beta\ge3/10`$ and $`\beta+1<\sigma\le2(\beta+1)`$**, with $`1<r\le r_H`$: `isGreatest_mean_x2z_hopf`.

**Not in Lean:** which motions attain the value (the word "exactly" in Theorem A), that solutions exist for all times, linear stability, and the rest of Theorem B. These are on paper or in the exact programs. See [lean/faithfulness.md](lean/faithfulness.md).

## Credit

* **The conjecture at the standard parameters, the auxiliary-function method for this system and the mean identities are due to D. Goluskin**, [*J. Nonlinear Sci.* 28 (2018), 621–651](https://doi.org/10.1007/s00332-017-9421-2), [arXiv:1610.05335](https://arxiv.org/abs/1610.05335).
* **The stable periodic motions** in the strip: I. Ovsyannikov, J. D. M. Rademacher, R. Welter and B. Lu, [*J. Nonlinear Sci.* 33 (2023), article 73](https://doi.org/10.1007/s00332-023-09933-x), [arXiv:2302.14525](https://arxiv.org/abs/2302.14525).
* **The relation behind $`\varphi`$ is classical.** We could not find out who used it first.
* **The short proof of Theorem A** was found by the AI session that searched for earlier work. The constants for the larger ranges in Theorem B were found by the two AI referees.

We found no earlier statement of Theorem A or B in the sources we could check. Several older papers could not be read, and some places were not searched. We do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* The bound is for averages over infinite time, not for finite times.
* Theorem B is not a statement for all $`r>1`$.
* Whether the bound holds for all parameters with $`r\le r_H`$ is open, see [CONJECTURES.md](CONJECTURES.md).
* The Lorenz system is a strong simplification of a real fluid. We draw no conclusion for real convection.

## Running the checks

From this folder, run `bash verify.sh`. It needs Python 3 with `sympy` and `numpy`, no network, and takes about five minutes. The Lean step needs `lake` on the path and a [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) checkout with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1.

| Command | What it checks |
|---|---|
| `python3 checks/check_theorem_a.py` | Every identity in the proof of Theorem A, the short proof and the convergence for $`\beta\ge2\sigma`$. Six wrong versions are rejected. |
| `python3 checks/check_identity.py`, `check_link.py`, `check_equations.py` | The identities used in the proof of Theorem B. |
| `python3 checks/check_B.py` | Theorem B in cells 1 to 4 of the table, 1.5 minutes. With `V`, `R` or `big` it uses a wrong input and must fail. |
| `python3 checks/check_Bplus.py` | Cells 5 to 16, and that the cells cover (a) to (h), 4 to 10 minutes. Its output is in `check_Bplus.log`. With `ext` only cells 14 to 16. With `wide`, `R`, `big` or `mu` it must fail. |
| `python3 checks/second_reading.py` | A separately written program for cells 14 to 16, that is, (f) to (h), in 2 minutes. With `all` it does all 16 cells, in 15 minutes, with `bad` four wrong inputs that must be rejected. |
| `python3 checks/illustrate.py` | The numbers in the example above. Floating point, not a proof. Needs `scipy`. |
| `bash lean/run.sh` | Compiles the Lean files and checks the axioms, 5 to 15 minutes. |

`verify.sh` leaves out the long parts and says so: the full `check_Bplus.py`, the other cells of `second_reading.py`, and the Lean files for Theorem B. With `bash verify.sh full` it runs them too.

The programs in `audit-opus/programs/` are the referees' own. See [audit-opus/AUDIT.md](audit-opus/AUDIT.md) for how to run them.
