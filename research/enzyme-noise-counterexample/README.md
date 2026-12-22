# Does a Michaelis–Menten mean force the same noise formula?

> **Checking status (22 December 2026)** — AI-generated, read by two AI referees, no human review. The first referee read an earlier draft. The corrections are in place. **Re-checked on our other machine by a separate AI session** (also Claude): it recomputed the example and the further results from the definitions and found the mathematics right. Its wording corrections are applied. It had no network access, so it did not check the quotations or the prior work. The [further results](further-results.md) were written by the referee and checked by one more AI session. Lean checks the algebra described below.

**No.** Watch a single enzyme and time the gaps between products. As more substrate becomes available, the average gap can follow the Michaelis–Menten law exactly while the variation from gap to gap falls outside the formula conjectured by Moffitt and Bustamante. This happens even when every cycle starts in the same state and the gaps are independent.

**Earlier work already contains examples.** The four-state first-passage equations of [Kou and coauthors (2005)](https://doi.org/10.1021/jp051490q) and [Kumar, Maity and Dua (2015)](https://doi.org/10.1021/acs.jpcb.5b03752) give counterexamples when [specialized](parallel.md). What we add, as far as the search found, is the explicit refutation, a fixed-reset example with equal branch means and different variances, and a criterion for one capture at a common rate.

[Proof](proof.md) · [Four-state examples](parallel.md) · [Further results](further-results.md) · [Prior work](PRIOR_WORK.md) · [Open questions](CONJECTURES.md) · [Lean scope](lean/faithfulness.md) · [Referee report](audit-opus/AUDIT.md)

## In plain words

The enzyme can wait for substrate in two shapes, A and B. It starts in A after every product. While free, it switches shapes at rate one in either direction. In either shape it captures substrate at rate $`x`$, the concentration in our units. It then takes one of two routes to product.

| Shape at capture | Steps left | Mean time left | Variance |
|---|---|---:|---:|
| A | One exponential step at rate 1 | 1 | 1 |
| B | Two independent exponential steps at rate 2 | 1 | 1/2 |

With plenty of substrate, the enzyme usually binds before leaving A. With little substrate, it has time to switch back and forth. The chance of using route B changes with concentration. The average time left stays the same. Its variance changes.

For example, at $`x=2`$ the wait to bind has mean $`1/2`$ and variance $`1/4`$. Route B is taken one time in four. The variance after binding is $`3/4+1/8=7/8`$. The two waits have zero covariance because the mean time left is always one. The whole gap therefore has mean $`3/2`$ and variance $`9/8`$. Dividing by the squared mean gives a *randomness parameter* of $`1/2`$.

## The conjecture

J. R. Moffitt and C. Bustamante, [*FEBS Journal* 281 (2014), p. 508, after Fig. 4](https://febs.onlinelibrary.wiley.com/doi/full/10.1111/febs.12545), conjectured (we quote the 2014 review; the [2010 paper by Moffitt, Chemla and Bustamante](https://doi.org/10.1073/pnas.1006997107) already states a version for the inverse of $`r`$) that

> every kinetic model that produces a mean cycle completion time that obeys the Michaelis–Menten equation will have a randomness parameter that obeys Eqn 23.

Write $`T`$ for a gap and $`r=\operatorname{Var}(T)/(\mathbb ET)^2`$. The mean law is $`\mathbb ET=(1+K_M/x)/k_{\rm cat}`$. Eq. 23 on p. 507 requires $`(1+x/K_M)^2r`$ to be a polynomial of degree at most two in $`x`$, with coefficients fixed as concentration varies. We test the conjecture for a fixed choice of rates. The review's results for linear chains and for a single free state with a complex bound network remain intact.

## The counterexample

The chance of being in B at time $`t`$ on the free trajectory is $`(1-e^{-2t})/2`$. Averaging over the exponential binding time gives $`1/(x+2)`$. Weight the two branch variances by their chances and add the binding variance $`1/x^2`$. This gives

```math
 \mathbb ET=1+\frac1x,\qquad
 F(x)=(1+x)^2r=x^2\operatorname{Var}(T)
 =1+x^2-\frac{x^2}{2(x+2)}.
```

Here $`K_M=k_{\rm cat}=1`$. **No real quadratic fits.** Once K_M is known from the mean, exact values of r at four concentrations suffice mathematically.

| $`x`$ | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|
| $`F(x)`$ | 11/6 | 9/2 | 91/10 | 47/3 |

Every quadratic has zero third difference. Here $`F(4)-3F(3)+3F(2)-F(1)=1/30`$. These are exact values for a model. The departure is small: the best quadratic reproduces $`r`$ within about 2% at every concentration from $`10^{-4}`$ to $`10^4`$. No measured enzyme is being described. A test on noisy data would need its own error analysis.

The same obstruction holds for any positive switching rates with this reset and unequal branch variances at equal mean.

Two features matter in this example. The two branch means are tuned to be equal, which keeps the mean exactly Michaelis-Menten. Product release also returns the enzyme to A, away from the equilibrium of the free conformations. If each cycle instead starts from that equilibrium, the extra term vanishes and Eqn 23 holds for this graph.

## When does the formula hold?

Allow any finite set of free shapes. Start each cycle with a fixed distribution. Bind once at a common rate $`x`$ and never unbind. The shape at capture determines the law of the remaining wait, with finite second moment and no further dependence on concentration or past history.

Imagine binding at a prescribed time $`t`$. Average over the shape at that time. The [criterion](proof.md#4-when-can-free-switching-be-invisible) has two parts.

* The mean gap is $`1+1/x`$ for every concentration exactly when the mean remaining wait is one at every $`t`$.
* Given that mean, $`F`$ is quadratic exactly when the mean **square** of the remaining wait is constant in $`t`$.

The [further results](further-results.md) cover reversible binding and internal steps at zero product concentration, resets that depend on the route, and the full set of possible curves for equal branch means and one common capture rate. The [all-rates result](../robust-michaelis-menten-networks/README.md) shows that even with a fixed reset and a Michaelis–Menten mean for every choice of rates, the noise formula can fail for every choice.

## What Lean proves and what it does not

Starting from the backward moment equations, Lean proves existence and uniqueness for the five-state example, the mean, and the failure of every real quadratic. It checks the formula for two positive switching rates and the criterion of equal variances for reset to A. For the Kumar, Maity and Dua substitution it checks the reduced equations, uniqueness and the quadratic obstruction.

The random process, derivation of the equations, interpretation of Eq. 23, general finite-chain criterion, Kou substitution and further results are outside Lean. See [faithfulness.md](lean/faithfulness.md).

## Running the checks

Run `bash verify.sh` from this folder. It works offline. Set `PYTHON` to select a Python 3 interpreter. Missing optional checks are reported.

| Check | Requirements |
|---|---|
| Both exact certificates, the four values and third derivative, rejection of 80 integer changes and a redirected capture | Python standard library |
| [Independent calculations](checks/independent.py) and the referee's symbolic moment checks | SymPy |
| Referee's reset calculation, ring example and illustrative simulation | SymPy, NumPy and SciPy |
| [Lean proofs](lean/Enzyme.lean) and seven axiom reports | Local elan toolchain and built Mathlib in a [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) checkout selected by `FC`. Tested with Lean 4.33.1. |

The simulation illustrates the reversible example. No conclusion relies on the simulation.
