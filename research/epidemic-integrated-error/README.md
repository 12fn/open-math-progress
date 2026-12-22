# How accurate is the tanh formula for an epidemic near its threshold?

> **Checking status (22 December 2026): AI-generated, read by two AI referees, no human review.** The two referees are separate sessions of Anthropic Claude. The two-node example ([proof.md](proof.md)) was written by OpenAI GPT-6.3 Astra, via Codex, and checked by the first referee. Theorems A to D ([every-network.md](every-network.md)) were written by the first referee and checked by the second, who found no mathematical error and asked for corrections to credit, scope and wording. These have been applied, and the referees have not read the corrected text. The short argument and the repair in [small-seeds.md](small-seeds.md) were found by the second referee, then derived again and tested with new code by the AI agent (Anthropic Claude) that prepared this page. One more AI session then read them and the consequences 5(b) to 5(e) there by hand and found no error. **Re-checked on our other machine by a separate AI session,** the third AI referee: it went through every proof on this page by hand, tested the formulas with its own high-precision programs, and found no error in a theorem. It found that our summary of what this means for Theorem 3 of the 2020 paper was too strong when the curing rates become equal in the limit, and two small gaps in wording. All are corrected here. It did not read the cited papers. **Lean checks only the two-node example**, see below. Parts 5(f) and 5(g) of [small-seeds.md](small-seeds.md) were added after these checks and carry their own status.

**The question began with a conjecture that its authors have already withdrawn.** In 2020 Prasse and Van Mieghem gave a closed formula for the course of an epidemic near its threshold, and conjectured that its accumulated error tends to zero (Conjecture 1). In 2021 Prasse, Devriendt and Van Mieghem stated that this conjecture is wrong ([Chaos 31, 063115](https://doi.org/10.1063/5.0048779), p. 063115-9). **That finding is theirs, and we do not claim it.** This page asks what is true instead: what the accumulated error tends to on every network, exactly when it vanishes, and how small the initial outbreak may be for the formula's uniform error estimate to hold.

**Links:** [every network: Theorems A to D](every-network.md) · [very small outbreaks and the repair](small-seeds.md) · [two-node example with proof](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proof](lean/faithfulness.md) · [first referee report](audit-opus/AUDIT.md) · [second referee report](audit-opus/SECOND-AUDIT.md)

*This concerns a simplified mathematical model. It says nothing about any real disease and gives no public-health advice.*

## In plain words

Picture people, or towns, as points in a network. Infection passes along the links, and each point recovers at its own *curing rate*. The NIMFA model describes this with one number per point, the probability of being infected. It is a mean-field model: it treats neighbours as if they were independent.

If the infection is just strong enough to survive, it settles at a low constant level, the *steady state*. Near this threshold the model becomes simple. After a short while all points rise together along an S-shaped curve. Prasse and Van Mieghem gave that curve in closed form, a tanh, for every network. That is a useful result, and nothing here changes that.

How good is the formula? There are two natural ways to ask.

* **The largest error at any one moment.** Their Theorem 3 says that this is small, in proportion to the distance from the threshold, if the outbreak starts small or in the same proportions as the steady state. **This stands whenever the outbreak starts from at least a fixed fraction of the steady state, and for every start if all curing rates are equal.** We found that with unequal curing rates it needs such a limit. The formula's curve grows a tiny bit too slowly at first. An extremely small outbreak needs a long time to grow, and the delay adds up. For moderately small outbreaks only a logarithmic factor is lost. For vanishingly small ones the true epidemic is almost at its peak while the formula still shows almost nothing. Using the true initial growth rate in the formula removes the problem.
* **The error added up over all time.** Near the threshold everything happens slowly, so a small error lasts long. The two effects balance, and the sum tends to a definite number that is usually not zero. We give a formula for it.

## A small example

Two points joined by a link, one infected at the steady level and one healthy. The accumulated relative error tends to $`3/8`$, not to 0:

| $`R_0-1`$ | 0.1 | 0.01 | 0.001 | 0.0001 | limit |
|---|---|---|---|---|---|
| accumulated error | 0.3431 | 0.3709 | 0.3745 | 0.3749 | 0.375 |

Now a chain of three points with curing rates 1, 1.7 and 0.6, at $`R_0=1.1`$. The outbreak starts in the proportions of the steady state, at a fraction $`c_0`$ of it. The largest relative error at any moment:

| $`c_0`$ | $`e^{-10}`$ | $`e^{-50}`$ | $`e^{-200}`$ | $`e^{-600}`$ |
|---|---|---|---|---|
| 2020 formula | 0.029 | 0.151 | 0.548 | 0.952 |
| with the true initial growth rate | 0.005 | 0.005 | 0.005 | 0.005 |

Note how small these outbreaks are: $`e^{-50}`$ is about $`2\cdot10^{-22}`$.

## Exact statements

**The model.** $`v_i'=-\delta_iv_i+(1-v_i)\sum_j\beta_{ij}v_j`$ for $`N\ge2`$ nodes, with $`S=\mathrm{diag}(\delta_i)`$, $`B=(\beta_{ij})`$ and $`R_0`$ the spectral radius of $`S^{-1}B`$. We use Assumptions 1 to 3 of the 2020 paper: curing rates positive, $`B`$ nonnegative, symmetric and irreducible, all this also in the limit $`R_0\downarrow1`$, and $`0\le v_i(0)\le v_{\infty,i}`$ with $`v(0)\ne0`$. Here $`v_\infty`$ is the positive steady state. We allow $`\beta_{ii}>0`$, as the assumptions do.

**The formula** is (20) of [Prasse and Van Mieghem, *J. Math. Biol.* 81 (2020), 1299–1355](https://doi.org/10.1007/s00285-020-01542-6):

```math
v_{\rm apx}(t)=\frac12\left(1+\tanh\left(\frac w2t+\Upsilon(0)\right)\right)v_\infty,\qquad
w=(R_0-1)\sum_i\delta_ix_{1,i}^2,\qquad
\Upsilon(0)=\mathrm{artanh}(2c_0-1).
```

Here $`x_1`$ is the unit principal eigenvector of $`S^{-1}B`$ and $`c_0=v_\infty^\top v(0)/|v_\infty|^2`$ is the *seed fraction*. The mismatch of the seed is $`\xi(0)=v(0)-c_0v_\infty`$. A seed is *parallel* if $`\xi(0)=0`$. The normalised error and its integral are

```math
E(t)=\frac{|v(t)-v_{\rm apx}(t)|}{|v_\infty|},\qquad I=\int_0^\infty E(t)\,dt .
```

Conjecture 1 said $`I\to0`$ as $`R_0\downarrow1`$. We take $`0<c_0<1`$. Constants depend on the sequence of networks but not on $`t`$ or the seed.

**Theorem A (the limit on every network).** If the seed tends to a non-vanishing fraction $`0<p<1`$ of the steady state, $`I`$ converges to an explicit number: the integral of the fast initial mismatch, plus a term from the slow phase. The formula is (A) in [every-network.md](every-network.md). For the path on three nodes with unit curing rates and $`v(0)=p\,v_\infty`$ the limit is $`(1-p)(3-2\sqrt2)/2`$.

**Theorem B (when it vanishes).** Suppose the limiting network does *not* have both equal curing rates and equal row sums of $`B`$. Then $`I\to0`$ if and only if $`c_0\to1`$, that is, only if the epidemic already starts near its steady state. So the extra premise of Theorem 3 on $`\xi(0)`$ does not save the conjecture. If the limiting network does have both, and $`c_0`$ is bounded below, then $`I\to0`$ if and only if $`|\xi(0)|/|v_\infty|\to0`$. The remaining case, both equal in the limit and $`c_0\to0`$, is open.

**Theorem C (very small seeds).** Let the limiting curing rates be unequal and $`c_0\to0`$. There is $`k>0`$ such that, far enough along the sequence,

```math
\sup_tE(t)\ge k\min\{1,\ (R_0-1)\log(1/c_0)\},\qquad I\ge k\min\{1/(R_0-1),\ \log(1/c_0)\} .
```

**What this means for Theorem 3 of the 2020 paper.** That theorem gives $`\sup_tE\le\sigma(R_0-1)`$ for initial states that are small or parallel to the steady state.

* The estimate stands if $`c_0`$ is bounded below, and it stands for every seed if all curing rates are equal along the sequence.
* As printed there is no lower limit on $`c_0`$. If the limiting curing rates are unequal and $`c_0\to0`$, the ratio $`\sup_tE/(R_0-1)`$ is unbounded and grows at least like $`\min\{1/(R_0-1),\log(1/c_0)\}`$. If the curing rates differ along the sequence but become equal in the limit, it is unbounded for seeds that are small enough, though not for every $`c_0\to0`$.
* If $`c_0`$ shrinks like a power of $`R_0-1`$, the error still tends to zero and only a logarithm is lost. If $`c_0=e^{-1/(R_0-1)^2}`$ and the limiting curing rates are unequal, the error does not tend to zero.
* **Repair.** Replace $`w`$ by the largest eigenvalue $`\lambda`$ of $`B-S`$ and keep everything else. Then the error is at most $`|\xi(0)|/|v_\infty|+C(R_0-1)`$ for every seed, with no lower limit. The paper's $`w`$ equals $`\lambda`$ for equal curing rates, and is smaller by a term of order $`(R_0-1)^2`$ if the limiting curing rates are unequal.

The paper's simulations with a fixed fraction, its Corollary 1 and its homogeneous case (Corollary 3) are not affected. The proof step concerned is described in [small-seeds.md](small-seeds.md), section 3. We found no published correction. The authors have not reviewed this page.

**Theorem D (what is true instead of Conjecture 1).** On every network the *time average* of $`E`$ over $`[0,T]`$ tends to 0 when $`T/(1+\log(1/c_0))\to\infty`$. The integral of $`E^2`$ tends to 0 exactly when $`|\xi(0)|/|v_\infty|\to0`$, provided $`(R_0-1)(1+\log(1/c_0))^2\to0`$. If instead $`(R_0-1)\log^2(1/c_0)`$ tends to a positive number $`k`$, the integral of $`E^2`$ tends to a multiple of $`k`$, which is positive exactly when the limiting curing rates are unequal ([small-seeds.md](small-seeds.md), 5(g)). Section 6 of the 2020 paper measured a time average, up to the moment the epidemic is close to its steady state. That moment recedes like $`1/(R_0-1)`$ if closeness is relative. So a linear decrease of the average, as reported there, fits an integral that tends to a positive constant.

**Size of the integral.** For every seed with $`0<c_0<1`$, $`I=(1/w-1/\lambda)\log(1/c_0)+O(1)`$, with a bound that does not depend on the seed ([small-seeds.md](small-seeds.md), 5(f)). Sketched by one AI referee, completed and checked by one more AI session; no human review.

## What Lean proves and what it does not

Lean 4 with Mathlib checks one sequence of networks: two nodes, unit curing rates, $`R_0=1+1/(n+1)`$ and seed $`(a,0)`$, where $`a`$ is the steady level. The solution exists for all times and stays between 0 and the steady state, the hypotheses hold, (20) has the form used, the error is integrable, and its integral is at least $`1/(2(1+R_0))`$ and does not tend to 0. Only the axioms `propext`, `Classical.choice` and `Quot.sound` are used.

**Not in Lean:** the limit $`3/8`$, the formula for equal row sums, Theorems A to D, and everything in [small-seeds.md](small-seeds.md). See [lean/faithfulness.md](lean/faithfulness.md).

## Credit

* **The model near threshold, the formula, Theorem 3 and the conjecture** are due to Prasse and Van Mieghem (2020).
* **That Conjecture 1 fails** was stated by Prasse, Devriendt and Van Mieghem (2021), as a consequence of their exact solution on the complete graph (Theorem 4). The statement is in the journal version, not in the arXiv preprint.
* **Exact agreement** for regular graphs with equal rates and equal initial values is known from the 2020 paper, which credits Van Mieghem (2014).
* **The two-node example** was suggested, with its projection argument, by an earlier AI literature search for this project.
* **What we add**, as far as a limited search shows: the limit formula and the criterion for every network, the range of Theorem 3 for very small seeds, the repair (for which we made no separate search), the example without self-infection with its limit $`3/8`$, and its Lean proof.

Six papers that cite the 2020 paper could not be identified, and we do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* All results are limits as $`R_0\downarrow1`$ at a fixed number of nodes. The constants are not computed, and nothing is said about large networks.
* $`B`$ is symmetric and irreducible, also in the limit.
* The seed is at or below the steady state, as in the paper. Decay from above is a different question.
* NIMFA is itself an approximation of a random process. The error studied here is between the formula and NIMFA, not between NIMFA and that process.
* Theorem 4 and Corollary 2 of the 2020 paper may need the same care. We have proved nothing about them.

## Running the checks

From this folder, run `bash verify.sh`. The first part needs only Python 3. The numerical test needs numpy and scipy, and is skipped without them. The Lean step needs `lean` on the path and a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1.

| Command | What it checks |
|---|---|
| `python3 checks/check.py` | The algebraic identities behind the two-node example and the value $`1/4+1/8=3/8`$, in exact fractions. |
| `python3 checks/mutate.py` | That 11 damaged certificates are rejected. It also runs the check above. |
| `python3 checks/small_seeds.py` | The numbers in [small-seeds.md](small-seeds.md): very small seeds, the repair and the tanh law, and those for question 2 in [CONJECTURES.md](CONJECTURES.md). Floating point, not a proof. |
| `bash lean/check.sh` | Compiles the Lean proof, compares the axioms, and confirms that a falsely strengthened version is refused. The error message printed just before `PASS Lean mutation rejected` is intended. |
| `bash verify.sh` | All of the above. |
| `python3 second-reading/size_of_integral.py` | Not run by the script. The integral minus its main term, 5(f) of [small-seeds.md](small-seeds.md), on five networks for $`\log(1/c_0)`$ up to $`10^5`$. |
| `python3 second-reading/log_odds.py` | Not run by the script. Estimate (5) in the proof of 5(f), at all times, for 72 seeds on each network. |
| `python3 second-reading/squared_error.py` | Not run by the script. The integral of $`E^2`$ against the limit in 5(g). |

The programs in `second-reading/` are floating-point tests written by the session that checked 5(f) and 5(g), and tidied for this page. They need numpy, and the first and third also need a C compiler (`gcc` or the one named in `CC`), which builds `nimfa.c` in a temporary folder. `networks.py` holds the five networks and their constants. Each takes about 20 seconds. The outputs are stored next to the programs.

The programs in `audit-opus/` are the referees' own and are not part of `verify.sh`. `nimfa_check.py` and `extra_checks.py` need numpy and scipy. Those in `audit-opus/second/` need mpmath and a C compiler on a machine where `long double` has 113 significant bits.
