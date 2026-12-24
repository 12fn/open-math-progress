# How steep can a polynomial under a half circle be?

**In short.** Take a polynomial P of degree at most n whose graph over [−1, 1] lies between the axis and the upper half of the unit circle. How large can its slope be? R. Pierre, Q. I. Rahman and G. Schmeisser (1989) proved the bound 1.7424537 n + O(1). As a review reports, they conjectured that this can be replaced by (π/2 + o(1)) n. This means: for every ε > 0 and all large n, the slope is at most (π/2 + ε) n, where π/2 is about 1.5708. **This is false.** The largest slope grows like c n with c between 1.68495 and 1.68533.

- **One polynomial of degree 18 is enough.** It has integer coefficients up to a common factor. Its slope at x = 1 is 28.446 in absolute value, and 18 · π/2 is 28.274. Putting a Chebyshev polynomial T_k(x) in place of x, and dividing by k, carries this to all degrees 18, 36, 54, ….
- **There is a reason for π/2.** The squares of the Legendre polynomials give exactly (π/2)(n − 1). This looks like a best possible answer, but it can be improved.
- **The full answer.** For every n the steepest polynomial is described: it is steepest at an end of the interval, and it comes from a weighted Chebyshev polynomial. This polynomial has no simple formula in general, but it can be computed.

![Top: the polynomial of degree 18 under the half circle, with slope 28.446 at both ends, where the conjecture allows about 28.274. Bottom: the largest possible slope divided by n, which passes the line π/2 at n = 16 and approaches 1.685.](picture.svg)

> **Status (24 December 2026):** settled, the conjecture is false. The example and the step to infinitely many degrees are proved by hand with one exact computation ([PROOF.md](PROOF.md), Section 2). They are also **proved in Lean 4** ([lean/](lean/)), so a computer has checked every step of this part. The exact answer for every n and the bounds for c are proved in PROOF.md; this part is not in Lean. One AI session found a counterexample of degree 18. Another AI session found the simpler example, the other proofs and the Lean proof, and wrote this page. A further AI session (also a Claude model) refereed the proofs, the programs and this page on 24 December 2026. It derived every step again and found no gap. It corrected one line of arithmetic in the proof for n ≥ 18, which did not change the result, and one statement of this page about earlier work. Its own programs confirmed the example exactly and the values M_n for n ≤ 12 in floating point. No human expert has checked the page. We know the paper of 1989 only from its review, not from its text. We found no earlier answer in the places searched, see [prior work](#prior-work).

## The example

Let

p(x) = 2048x⁸ − 3808x⁶ + 2192x⁴ − 400x² + 11, P(x) = (1 − x²) p(x)² / 130.

In terms of the angle, with x = cos t, this is easier to see:

P(cos t) = sin² t · (3 + 7 cos 2t + 8 cos 4t + 9 cos 6t + 16 cos 8t)² / 130.

- **Degree:** 2 + 2 · 8 = 18.
- **P is not negative** on [−1, 1], because it is a square times 1 − x².
- **P stays under the half circle.** This says (1 − x²) p(x)⁴ ≤ 130² on [−1, 1]. The program and Lean prove it with exact fractions. It is close: with 129 in place of 130 it would be false.
- **The slope at 1.** The factor 1 − x² is zero there. So P′(1) = −2 · p(1)²/130 with p(1) = 3 + 7 + 8 + 9 + 16 = 43. This gives −1849/65 = −28.446….

**From one degree to infinitely many.** Let T_k be the Chebyshev polynomial, T_k(cos t) = cos kt. Then P(T_k(x))/k is again under the half circle, because |sin kt| ≤ k |sin t|. It has degree 18k, and its slope at 1 is k times as large. So for all these n the slope is (1849/1170) n = 1.58034 n, and π/2 is 1.57080. The difference does not go away for large n.

## What was asked

**R. Pierre, Q. I. Rahman and G. Schmeisser**, *On polynomials with curved majorants*, Journal of Approximation Theory 57 (1989), no. 2, 211–222, [doi:10.1016/0021-9045(89)90057-9](https://doi.org/10.1016/0021-9045(89)90057-9).

We have not read the paper itself. The review by I. N. Baker in zbMATH ([Zbl 0689.41009](https://zbmath.org/0689.41009)) says, with two misprints in the ranges of x corrected:

> "The authors ask: Given a polynomial P of degree at most n satisfying 0 ≤ P(x) ≤ (1 − x²)^{1/2} for −1 < x < 1, how large can max_{−1≤x≤1} |P′(x)| be? They prove an explicit bound which, as n → ∞, behaves like (1.7424537…)n + O(1) and conjecture that this can be replaced by ((π/2) + o(1))n."

So the example is about the statement in the review. If the paper has further conditions, they are not covered here.

## The answer

Let M_n be the largest value of |P′(x)| for all these P and all x in [−1, 1].

**Theorem 1.** For every n = 18k there is a P of degree n with |P′(1)| = (1849/1170) n. So the conjecture is false.

**Theorem 2.** Let n = 2d + 2. Among all polynomials p of degree at most d with (1 − x²)^(1/4) |p(x)| ≤ 1 on [−1, 1], let T be the one with the largest value at 1. Then M_n = 2T(1)². The only steepest polynomial, up to the reflection x → −x, is (1 − x²)T(x)², and it is steepest at the ends. For odd n there is a similar statement with one more factor 1 + x.

**Theorem 3.** For growing n the numbers M_n/n come as close as we like to a number c, and none of them is larger than c. We have 1.68495 < c < 1.68533.

| n | M_n | M_n/n | | n | M_n | M_n/n |
|---|---|---|---|---|---|---|
| 2 | 2 | 1.0000 | | 14 | 21.943 | 1.5674 |
| 3 | 16/(3√3) = 3.079 | 1.0264 | | 15 | 23.544 | 1.5696 |
| 4 | 3√3 = 5.196 | 1.2990 | | **16** | 25.309 | **1.5818** |
| 6 | 8.514 | 1.4191 | | 18 | 28.676 | 1.5931 |
| 8 | 11.861 | 1.4826 | | 20 | 32.044 | 1.6022 |
| 10 | 15.217 | 1.5217 | | 30 | 48.888 | 1.6296 |
| 12 | 18.579 | 1.5482 | | 40 | 65.737 | 1.6434 |

The decimals are computed in floating point. The convergence is slow, and up to n = 15 all values of M_n/n are below π/2. So small examples do not speak against the conjecture.

**Why π/2 is natural.** Let P_m be the Legendre polynomial. A sharp inequality of S. N. Bernstein says that (π/2)(m + 1/2)(1 − x²)P_m(x)² stays under the half circle. Its degree is n = 2m + 2, and the size of its slope at 1 is exactly (π/2)(n − 1). But the first bump next to the end of the interval reaches only about 92% of the height of the half circle there. So there is room to change the polynomial and make it steeper at the end.

**The idea of the proof of Theorem 2.** The slope of P at a point near x = 1 can be written as a sum of values of P at certain fixed points, each multiplied by a fixed number, its *weight*. (The tool is the calculus of residues.) The points are the places where the special polynomial touches the circle, with positive weights, and its zeros, with negative weights. Where the weight is positive, P is at most the height of the circle. Where the weight is negative, P is at least 0. So nothing beats the special polynomial at x = 1. For x near 1, one more point is added, and its place is chosen such that the unknown value P(x) drops out or can only help. An inequality of Bernstein type treats the rest.

**The old constant explained.** The same method with the zeros of cos t as points gives (16/π²)(1 + 1/25 + 1/81 + 1/169 + …) = 1.7424537…. This is the constant of the authors. Better points give a better bound: with 39 points it is 1.68533.

## What is known and what is added

- **From the paper (through the review):** the question, the bound 1.7424537 n + O(1), and the conjecture.
- **Older:** if only |P(x)| ≤ √(1 − x²) is required, the largest slope is 2(n − 1), a theorem of Q. I. Rahman (*On a problem of Turán about polynomials with curved majorants*, Trans. Amer. Math. Soc. 163 (1972), 447–455). We quote it from memory and have not read the paper. In the table of Nikolov and Shadrin (see [prior work](#prior-work)) this condition is also a case of a result of Vidensky (1958). Polynomials that oscillate between two bounds, often called snake polynomials, are the standard tool for such questions, and our steepest polynomials are of this kind. The sharp inequality for Legendre polynomials is by S. N. Bernstein, with the constant m + 1/2 by V. A. Antonov and K. V. Kholshevnikov (1980). Weighted Chebyshev polynomials and inequalities of the type of our Lemma 4 are classical.
- **Not found elsewhere:** the counterexample, the description of the steepest polynomials, and the bounds for c.
- **Open:** a closed formula for c. We do not expect a simple one. In the computations M_n/(n − 1) decreases to c for even n and increases to c for odd n; we did not prove this.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- zbMATH: title searches for "curved majorants" (14 papers), "parabolic majorant" and "circular majorant", and papers of Q. I. Rahman with "majorant" in the title. We judged them by titles and some reviews. Two further queries failed;
- OpenCitations: one paper is listed as citing the source (Q. I. Rahman and A. O. Watt, 1992, on a parabolic majorant). By its review it is about another inequality;
- G. Nikolov and A. Shadrin, *On Markov–Duffin–Schaeffer inequalities with a majorant* (Constructive Theory of Functions, Sozopol 2010, printed 2012, 227–264): we read its table of known results, which cites the source only for another condition, the two-sided |P(x)| ≤ 1 − x²;
- a list of the publications of Q. I. Rahman: no later title fits;
- DataCite: the names of the authors, "curved majorant", and several searches in plain words;
- one extended web search for papers that cite or answer the source;
- our own list of results, and public lists of recent proofs made with AI.

**Not searched:** the paper itself, GitHub and Crossref. The book of Rahman and Schmeisser, *Analytic Theory of Polynomials* (2002), was not available to us.

## Checking

```sh
sh check.sh             # about five seconds, needs Python 3.9
```

[check.py](check.py) proves the inequality of the example with exact fractions, and again for the degrees 36 and 54. It tests the three formulas for the derivative and the estimates of Lemma 2 with random fractions. Lemmas 3 and 4 are proved by hand only. It computes the special polynomials, and for n ≤ 17 it confirms rational polynomials close to them exactly. It proves the two bounds for c with interval arithmetic and exact fractions ([check.out](check.out)). At the end, five false statements must be recognised as false ("planted errors" in the output). The folder [lean/](lean/) has the proof of Theorem 1 in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only. [picture.py](picture.py) draws the picture.

## Use of AI

The examples, the proofs, the Lean file, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Pierre, Rahman and Schmeisser for the question.
