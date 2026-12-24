# How likely is a beta variable to stay below its mean, or below a point near it?

## In short

Take some random numbers between 0 and 1 and sort them. The smallest one, the second smallest one and so on each follow a **beta distribution**. More generally, a beta distribution with parameters a and b describes a random number between 0 and 1, for example an unknown success rate after some successes and failures. Its **mean** is a/(a+b).

**How likely is the random number to be at most its mean?** The answer is not one half, because the distribution is usually lopsided. It is known that this probability falls when a grows and b stays the same. For another point, the *harmonic mean* (a−1)/(a+b−1), which lies a little to the left, the probability rises instead.

**What happens for the points between them?** We move a shift u from 0 to 1 and look at the point (a−u)/(a+b−u). For u = 0 it is the mean, for u = 1 the harmonic mean. Let p(a) be the probability of being at most this point. K. Hornik asked in 2024 for which u the number p(a) falls or rises.

**Answer, for every b > 0:**

| Shift | p(a) when a grows | How we know it |
|---|---|---|
| u ≤ 0 | always falls | known for u = 0, follows for u < 0 |
| 0 < u < 1/2 | rises at first, falls in the end | proof by hand |
| | exactly one maximum, if b ≥ 1, or if b < 1 and u ≥ 0.2 | **computer-assisted** proof |
| u ≥ 1/2 | always rises | proof by hand; known for u = 1, follows for u > 1 |

![Left: p(a) for b = 5 and the shifts 0, 0.2, 1/3, 1/2 and 1. Right: for each a the shift at which p has its maximum there, for b = 1, b = 5 and the gamma law](figure/shapes.svg)

**The number 1/3.** Hornik reported that numerical experiments suggest, for b > 1, "decreasing" exactly for u ≤ 1/3 and "increasing" exactly for u ≥ 1/2. This was a report on experiments, not a conjecture. The half with 1/2 is right. The half with 1/3 is a fair reading of the numbers, but it does not hold as it stands: for 0 < u ≤ 1/3 the function rises before it falls. If one looks only at a ≥ 1, the border for "decreasing" depends on b. By our computations it goes from 0.349 (b = 1) down to 0.264 (large b), so 1/3 lies in this range.

**Status.** Draft, 8 pages. Found by one AI session, refereed by another one; this text was refereed by a third one. No human expert has checked the work. Details are [below](#status).

## An example that you can follow

Take b = 5 and u = 1/3.

1. **a = 1.** Choose five random numbers. The smallest one has the beta distribution with a = 1, b = 5. The point is (1 − 1/3)/(6 − 1/3) = 2/17. The smallest number is above this point if all five are, so p(1) = 1 − (15/17)⁵ = 660482/1419857 = **0.4652**.
2. **a = 2.** Choose six random numbers and take the second smallest. The point is (2 − 1/3)/(7 − 1/3) = 1/4. We need at least two of the six numbers below 1/4, so p(2) = 1 − (3/4)⁶ − 6 · (1/4) · (3/4)⁵ = 1909/4096 = **0.4661**.
3. **a = 3.** Seven numbers, the third smallest, the point 8/23: p(3) = **0.4627**.

So p goes up and then down. The step up is small: p(2) − p(1) = 5172741/5815734272, about 0.0009.

More values for b = 5. All rows tend to the same limit 0.4405, the probability that a gamma variable with shape 5 is at least 5.

| a | 1 | 2 | 3 | 4 | 5 | 10 | 50 |
|---|---|---|---|---|---|---|---|
| u = 0 (mean) | 0.5981 | 0.5484 | 0.5247 | 0.5101 | 0.5000 | 0.4755 | 0.4488 |
| u = 1/3 | 0.4652 | **0.4661** | 0.4627 | 0.4599 | 0.4576 | 0.4513 | 0.4432 |
| u = 1/2 | 0.3791 | 0.4199 | 0.4294 | 0.4334 | 0.4355 | 0.4389 | 0.4404 |
| u = 1 (harmonic mean) | 0 | 0.2632 | 0.3208 | 0.3486 | 0.3655 | 0.4007 | 0.4319 |

The most likely value, the *mode* (a−1)/(a+b−2), is another point. It is not one of the points (a−u)/(a+b−u) with a fixed u. A theorem on the mode is in the paper of Arab, Oliveira and Wiklund (see below).

## The result

For b > 0, real u and a > max(u, 0) let p(a) = P(Beta(a, b) ≤ (a−u)/(a+b−u)).

**Theorem 1** (proof by hand). Let b > 0.

- p is strictly increasing if and only if u ≥ 1/2.
- p is strictly decreasing if and only if u ≤ 0.
- If 0 < u < 1/2, then p tends to 0 at a = u, rises next to it, and falls for all large a.
- For each a there is one border U(a, b) between 0 and 1/2. For u < a, p rises at a if u > U(a, b), and falls at a if u < U(a, b).

**Theorem 2** (computer-assisted). Let 0 < u < 1/2. If b ≥ 1, or if b < 1 and u ≥ 0.2, then p has exactly one maximum. It first strictly increases and then strictly decreases.

**Two consequences of Theorem 2.**

- Let b ≥ 1, A > 0 and u < A. Then p is decreasing on a ≥ A if and only if u ≤ U(A, b). This is the form in which "decreasing" for small positive u is true.
- *Gamma law.* Let G be a gamma variable with shape a. For 0 < u < 1/3 the probability P(G ≤ a − u) has exactly one maximum as a function of a. I. Pinelis had proved that it is not monotone, and that it is monotone for all other u.

| Border in u for "decreasing on a ≥ 1" (computed) | b = 1 | 2 | 5 | 10 | 100 | 1000 | gamma law |
|---|---|---|---|---|---|---|---|
| real a ≥ 1 | 0.3492 | 0.3265 | 0.2986 | 0.2838 | 0.2661 | 0.2641 | 0.2638 |
| integers a ≥ 1 | 0.3820 | 0.3601 | 0.3290 | 0.3102 | 0.2852 | 0.2821 | 0.2817 |

**A consequence for coin tosses.** Let 0 ≤ k < n be integers. Toss a coin n times, with success probability q. The probability of at most k successes is larger than P(N ≤ k) for q = (k+1)/(n+1), and smaller for q = (k+1)/(n+1/2). Here N is a Poisson variable with mean k + 1. The first half was known (u = 0). The second half comes from u = 1/2.

## How the proof works

1. **A formula for the slope.** The sign of p′(a) is the sign of 1 − R, where R is a double integral with a simple denominator. R grows with the distance t = a − u. This gives the border U(a, b).
2. **A Laplace transform.** For a fixed shift u, the number R − 1 is, up to a positive factor, the Laplace transform of a function J(X). So the sign of J tells the sign of the slope.
3. **u ≥ 1/2 and u ≤ 0.** In these cases J has one sign. The reason for 1/2 is the inequality x/2 < sinh(x/2).
4. **0 < u < 1/2.** J starts positive. If it changes its sign only once, then p has exactly one maximum. For this it is enough that J falls at every zero.
5. **Computer.** A calculation by hand settles some easy cases and reduces the rest to one inequality in three variables, inside a bounded box. The parameter b has disappeared from it. Two separate programs prove the inequality with interval arithmetic: they cut the box into thousands of small boxes and work with safe upper and lower bounds, so rounding errors cannot spoil the result.

**What stays open.** For b < 1 and 0 < u < 0.2 we expect exactly one maximum as well. Numerical values show it, but the inequality of step 5 is false there, so another argument is needed.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 8 pages. **Start here.** Section 1 has the statements, Sections 2 to 4 the proof of Theorem 1, Section 5 the proof of Theorem 2, Section 6 the comparison of shifts, Section 7 searches and status |
| [check/run.sh](check/run.sh) | Runs everything |
| [check/check.py](check/check.py), [check/beta.py](check/beta.py) | Tests of the lemmas and of the statements, with planted errors |
| [check/cert.cpp](check/cert.cpp) | The interval certificate |
| [check/own.cpp](check/own.cpp) | Second program for the same inequality, by the referee session |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh         # under a minute, should end with ALL CHECKS PASS
sh check/run.sh long    # also the part b < 1, about six minutes in all
cd paper && tectonic -X compile paper.tex
```

You need Python 3.9 or later without packages, and a C++ compiler. The variables `PYTHON` and `CXX` select the programs. The script

- compares the formulas of the paper with numerical values, the shape of p for 140 pairs (b, u), and the fractions above in exact arithmetic. **These are tests, not a proof**;
- runs the certificate for b ≥ 1 with both programs. **This is a part of the proof of Theorem 2**;
- plants some wrong formulas and leaves out steps, which has to be noticed. This does not show that every possible error would be noticed.

The first program assumes that the functions `exp` and `expm1` of the C library are accurate to four units in the last place. The second one does not need this. If something is wrong, the script stops with the line `CHECKS FAILED` and a non-zero exit code.

## Credit and prior work

- **The question, the case u = 1, and the numerical observations:** K. Hornik, *Two Monotonicity Results for Beta Distribution Functions*, Entropy 26 (2024), 938, [doi:10.3390/e26110938](https://doi.org/10.3390/e26110938). The question is at the end of Section 2. The paper also has a proof for u = 0.
- **The case u = 0, before that:** I. Arab, P. E. Oliveira and T. Wiklund, *Convex transform order of Beta distributions with some consequences*, [arXiv:2005.08204](https://arxiv.org/abs/2005.08204), Corollary 7. Theorem 3 there, with a short lemma of our paper, also gives u < 0, and together with Hornik's theorem u > 1.
- **The gamma law:** I. Pinelis, *Monotonicity properties of the gamma family of distributions*, [arXiv:2012.13578](https://arxiv.org/abs/2012.13578). The part u ≤ 0 was obtained before by W. Chojnacki (Ann. Polon. Math. 94 (2008), 283–291), as that paper says.

**What the searches found.** On 24 December 2026 we searched DataCite, OpenCitations, the web, and public lists of recent proofs made with AI. We did not find these parts elsewhere: the range 1/2 ≤ u < 1, that the borders 0 and 1/2 are exact, and the results for 0 < u < 1/2. Crossref did not answer and was not searched. GitHub and Google Scholar were not searched. If you know of earlier work, please open an issue.

## Status

- **The proofs were found by one AI session.**
- **The notes were refereed by another AI session** (also a Claude model) on 24 December 2026. It found both parts sound, with fixes, which are included. It proposed the lemma that compares shifts, and it wrote the second program for the certificate.
- **When the paper was written,** every step was proved again, and a few steps were made shorter. Section 7 of the paper says what changed.
- **The text was refereed by a third AI session** (also a Claude model) on 24 December 2026. It proved every step again, read both programs line by line, ran them completely, and found no gap. It asked for corrections of the wording and of one credit, which are included.
- Not in Lean. No peer review, no human expert.

## Use of AI

The proofs, the programs, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Hornik for the question and the case u = 1, and Arab, Oliveira and Wiklund for the case u = 0.

This work is at [github.com/12fn/open-math-progress](https://github.com/12fn/open-math-progress/tree/main/papers/beta-distribution-shifted-mean).

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
