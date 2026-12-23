# Can one number tell whether a ring of genes is stable?

> **Checking status (23 December 2026): AI-generated, read by two AI referees, no human review.** An AI agent (Claude) wrote the [proofs](proof.md). One fresh AI referee (Claude) read them, and a separate AI audit looked for prior work. Then a second AI session of the same model family, on our other machine, redid the proofs with its own programs and found nothing to correct in proof.md. The [extension](extension.md) was found by the referees; its Proposition D was found by the second referee and then checked by a further AI referee. **Lean checks the example with five genes and two with seven, not the general theorem**, see below.

**No, not for rings with an odd number of genes from five on. For three genes, yes.** Tyler, Shiu and Walton conjectured in 2019 that the sign of one determinant decides stability for every odd ring. They proved it for three genes. For every odd number from five on it is false. The determinant can be positive although the steady state is unstable.

This is a small result, and the authors saw the risk. Right after the conjecture they say that their evidence does not prove it, "because there could be a point in parameter space where E<sub>C</sub> is unstable but nevertheless D<sub>2n−1</sub> > 0." We show that there always is one. A correct test was already published by Page and Perez-Carrasco in 2018.

**Links:** [proofs](proof.md) · [which determinants do decide](extension.md) · [prior work and credit](PRIOR_WORK.md) · [open points](CONJECTURES.md) · [scope of the Lean proofs](lean/faithfulness.md) · [first referee report](audit/AUDIT.md) · [second reading, in short](audit/SECOND-READING.md)

## In plain words

**The object.** A *repressilator* is a ring of genes. Each gene makes a protein, and this protein switches the next gene off. With an odd number of genes the ring frustrates itself: if gene 1 is on, gene 2 is off, gene 3 is on, and after an odd number of steps gene 1 should be off. So the amounts can keep rising and falling, like a clock.

**The model.** For $`n`$ genes there are $`2n`$ equations, one for the messenger RNA and one for the protein of each gene. If $`n`$ is odd, there is exactly one state in which nothing changes, the *steady state*. If it is stable, small disturbances die out. If it is unstable, they grow. Tyler, Shiu and Walton show that the amounts then still approach the steady state or a periodic oscillation, so instability is a sign of a ring that oscillates.

**The question.** Stability can be read off from $`2n`$ numbers $`D_1,\ldots,D_{2n}`$, the Hurwitz determinants. They are computed from the rates at the steady state. It is stable exactly when all of them are positive. Is one of them enough? The conjecture says that $`D_{2n-1}`$ is.

> **Conjecture 1** (Tyler, Shiu, Walton). For n odd, system (2) is stable at E<sub>C</sub> if and only if D<sub>2n−1</sub> > 0.

"Only if" is true. "If" fails for every odd $`n\ge5`$.

## Five genes

Let every gene be repressed by the law $`a(p)=2/(1+p^6)`$, and let all other constants be 1. Then all ten amounts equal 1 at the steady state, because $`2/(1+1)=1`$. The growth rates $`z`$ of small disturbances solve

```math
(z+1)^{10}+243=0 .
```

* **The test says "stable":** $`D_9=30502945385685152>0`$.
* **The steady state is unstable:** four of the ten solutions have positive real part. The largest real part is $`\sqrt3\cos18^\circ-1=0.647\ldots`$

The full list shows what the test overlooks. $`D_7`$ and $`D_8`$ are negative:

| $`i`$ | $`D_i`$ |
|---|---|
| 1 | 10 |
| 2 | 330 |
| 3 | 21120 |
| 4 | 1812096 |
| 5 | 154632192 |
| 6 | 14454485760 |
| 7 | −3566730365440 |
| 8 | −523269821209520 |
| 9 | 30502945385685152 |
| 10 | 7442718674107177088 |

In a numerical simulation started close to the steady state, the first protein ends up moving between about 0.045 and 1.993. This is an illustration, not a proof.

## Why it fails

**The sign of $`D_{2n-1}`$ only records whether the number of unstable pairs is even or odd.** Unstable solutions come in pairs. With one pair the test correctly says "unstable". With two pairs it says "stable" again.

## The formula, and exactly when the test errs

Let $`a_1,\ldots,a_{2n}`$ be the degradation rates at the steady state, all positive. Let $`K`$ be the *loop gain*: the product of all other slopes around the ring, without its sign. Let $`\sigma=a_1+\cdots+a_{2n}`$. For $`l=1,\ldots,n-1`$ let $`w_l`$ be the solution of $`\sum_j\arctan(w_l/a_j)=l\pi`$, and let

```math
R_l=\prod_j\sqrt{a_j^2+w_l^2},\qquad R_1<R_2<\cdots<R_{n-1}.
```

**Formula.** For odd $`n`$ and all positive rates,

```math
D_{2n-1}=\sigma^n\prod_{l=1}^{n-1}\bigl(R_l+(-1)^lK\bigr).
```

This follows in a few lines from a classical formula of Orlando, and it may already be in print.

**Theorem.** Let $`n`$ be odd, and put $`R_l=\infty`$ for $`l\ge n`$. The test is wrong exactly when $`K`$ lies in one of the open intervals

```math
(R_3,R_5),\ (R_7,R_9),\ (R_{11},R_{13}),\ \ldots
```

There are $`\lfloor(n-1)/4\rfloor`$ of them, so at least one for every odd $`n\ge5`$ and every choice of rates. The error always goes the same way: the test says "stable" while at least four eigenvalues are unstable.

If all rates are 1, then $`R_l=\sec^{2n}(l\pi/2n)`$. If the genes are also identical, $`K=g^n`$, where $`g`$ is the gain per gene, and only $`g`$ matters:

| genes | stable for $`g`$ below | the test is wrong for $`g`$ |
|---|---|---|
| 3 | 1.3333 | never |
| 5 | 1.1056 | above 2.8944 |
| 7 | 1.0521 | from 1.6360 to 5.3119 |
| 9 | 1.0311 | from 1.3333 to 2.4203, and above 8.5486 |
| 11 | 1.0207 | from 1.2086 to 1.7508, and from 3.4212 to 12.5987 |
| 13 | 1.0147 | from 1.1438 to 1.4764, from 2.2741 to 4.6303, and above 17.4605 |

In the example with five genes $`g=3`$.

**Examples for every odd $`n\ge5`$.** Take $`a(p)=\alpha\bigl[(1-\delta)/(1+p^6)+\delta\bigr]`$ and all other constants 1, with

```math
\alpha=\frac{4n^2+49}{3n^2},\qquad\delta=\frac{2n^2-49}{4n^2+49}.
```

All amounts are 1 at the steady state, $`D_{2n-1}>0`$, and four eigenvalues are unstable.

**How strong must the repression be?** For five genes with Hill-type repression and linear degradation and translation, the test is never wrong if all Hill coefficients are at most 2. It can be wrong for coefficient 3: take $`a(p)=260/(1+p^3)`$ and all other constants 1; the steady state is 4. For seven genes it already fails with coefficient 2.

**What survives.** Suppose that $`D_{2n-1}>0`$ at every point of a connected family of such rings, and one ring in the family is stable. Then all of them are stable.

## The correct test

Page and Perez-Carrasco (2018): **the steady state is stable if and only if $`K<R_1`$.** Here $`R_1`$ is the smallest loop gain at which a pair of eigenvalues reaches the imaginary axis. For equal rates this is the classical secant condition.

## Which sets of determinants do decide?

This part is in [extension.md](extension.md). It was found by the AI referees, and no search for prior work was made for it. For odd $`n\ge3`$:

* **No single determinant decides** if $`n\ge5`$, and neither does the pair $`D_{2n-1},D_{2n}`$. Every deciding set contains $`2n-1`$ or $`2n`$.
* **The odd set $`\{n+2,n+4,\ldots,2n-1\}`$ decides.** This follows from the authors' Theorem 8 and the Liénard–Chipart criterion. We give a second proof. For $`n\ge7`$ none of its last three members can be dropped.
* **The even set $`\{n+3,n+5,\ldots,2n\}`$ decides too**, and again none of its last three members can be dropped for $`n\ge7`$.

For five genes this gives $`\{7,9\}`$ and $`\{8,10\}`$. Neither can be shortened.

## What Lean proves and what it does not

Lean 4 with Mathlib checks two files. Only the axioms `propext`, `Classical.choice` and `Quot.sound` are used.

* **Five genes:** all amounts equal to 1 is a steady state, the matrix used is the derivative of the system there, $`D_9`$ of its characteristic polynomial is positive, and this polynomial has a root with positive real part.
* **Seven genes, two polynomials from extension.md:** the signs of $`D_9`$, $`D_{11}`$, $`D_{13}`$, and a root with positive real part. No referee has read this file.

**Not in Lean:** the formula, the theorem, every statement for general $`n`$, that the steady state is the only one, and the values of the determinants. See [lean/faithfulness.md](lean/faithfulness.md).

## Credit

* **The conjecture, the case of three genes (Corollary 9), "stable implies all determinants positive" and the reduction to $`D_{n+2},\ldots,D_{2n-1}`$ (Theorem 8), and the caution:** Jonathan Tyler, Anne Shiu and Jay Walton, [*J. Math. Biol.* 78 (2019), 2341–2368](https://doi.org/10.1007/s00285-019-01346-3), [arXiv:1808.00595](https://arxiv.org/abs/1808.00595v2).
* **The correct test for unequal rates, and the count of unstable pairs:** Karen M. Page and Ruben Perez-Carrasco, [*J. R. Soc. Interface* 15 (2018), 20180157](https://doi.org/10.1098/rsif.2018.0157).
* **A stability criterion for the ring with equal genes:** Stefan Müller and co-authors (2006), as quoted by Tyler, Shiu and Walton.
* **What we add**, as far as a limited search shows: the conjecture is false for every odd $`n\ge5`$, the exact set where the test errs, and the explicit examples. We also prove the statements about sets of determinants in [extension.md](extension.md). That the odd set decides was known; for the others we made no search.

We found no earlier refutation, but we do not claim to be first. More names are in [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* This is about a mathematical model. It is not advice on building gene circuits.
* "Stable" means, as in the paper, that all eigenvalues have negative real part. At $`K=R_1`$ this says nothing about the full nonlinear system.
* The paper's theorems are not affected. Only the step from three genes to all odd numbers fails.
* We compared the wording with the arXiv version, not with the journal version.
* On our other machine the main mode of `verify.sh` (in a copy without its clean-up line) and `audit/own.py` passed. The Lean files were not compiled there.

## Running the checks

From this folder, run `bash verify.sh`. It needs Python 3 with `mpmath` and takes about half a minute. All decisions use exact fractions.

| Command | What it does |
|---|---|
| `bash verify.sh` | Runs `check.py`, `find.py`, `second_check.py` and two programs of the first referee, compares the output with the logs, and confirms that nine altered statements are rejected. |
| `bash verify.sh full` | Also runs `audit/own.py`, the first referee's test of 250 random rings (one more minute). |
| `bash verify.sh lean` | The first line, then `lean/run.sh`: compiles both Lean files, prints the axioms, runs `leanchecker`, and confirms that three altered versions are rejected. Needs about 5 GB of memory. |

| Program | What it checks |
|---|---|
| `checks/check.py` | Starts from the parameters: steady state, Jacobian, characteristic polynomial, determinants. Counts the unstable roots in two ways. Tests the formula and the exact set in 168 cases. |
| `checks/find.py` | The search that found small examples. |
| `checks/second_check.py` | The statements of extension.md, the table above, and the simulation. |

Lean needs a project with a built Mathlib, for example a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures). Its place is read from the variable `FC`; the default is `~/lean/formal-conjectures`. If Lean or Mathlib is missing, `verify.sh lean` says so and ends with exit code 77. We used Lean 4.33.1.
