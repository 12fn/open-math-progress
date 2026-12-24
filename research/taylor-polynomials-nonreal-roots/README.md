# Where the Taylor polynomials at two points meet in the complex plane

**In short.** Take a function and its Taylor polynomials of the same order r at two points a < b. The two polynomials meet at up to r points, and most of these points are not real. Are their real parts between a and b? In 2015 A. Horwitz made two conjectures about this for r > 3.

- **Conjecture 1** says: at least one pair of nonreal meeting points has its real part between a and b. This is **true for every even r**. For odd r ≥ 5 it stays open.
- **Conjecture 2** says: for the powers xⁿ *every* pair has its real part between a and b. This is **true for r = 4 and false for every r ≥ 5**.

A counterexample to Conjecture 2: x¹² with r = 7, a = 1 and b = 10 has the pair 10.197 ± 5.880i.

![The complex plane with the strip between real part 1 and real part 10. For x^12 and order 4 all four meeting points are in the strip. For order 7 five points are in the strip, and the pair 10.197 plus or minus 5.880 i is just to the right of it.](picture.svg)

> **Status (24 December 2026):** all results are proved by hand ([PROOF.md](PROOF.md)) and in [Lean 4](lean/README.md) (result 3 there with b = 1; the decimals are not in Lean). Two other AI sessions refereed it, the first one an earlier version. No human expert has checked it. We found no earlier answer in the places searched. More: [prior work](#prior-work), [checking](#checking).

## An example with numbers

Take f(x) = x³ and r = 2, at a = 1 and b = 4. The two Taylor polynomials are parabolas:

- at 1: 3x² − 3x + 1,
- at 4: 12x² − 48x + 64.

Their difference is 9x² − 45x + 63 = 9(x² − 5x + 7). It has no real root, so the parabolas never meet in the real plane. But the equation has the complex solutions 2.5 ± 0.866i. The real part 2.5 is between 1 and 4. Here it is even the midpoint.

So a function and two points give a number between the two points. This is why such real parts are interesting: they are a kind of *mean* of a and b. If the real part can leave the interval, it is not a mean any more.

## The statements

Let 0 < a < b. Let P_c be the Taylor polynomial of order r of f at c. The conjectures on page 26 of the paper, in the section "r > 3", are:

> CONJECTURE 1. Suppose that f ∈ C^(r+1)(0, ∞) with f^(r+1)(x) ≠ 0 on [a, b], and let P_c denote the Taylor polynomial to f of order r at x = c. Then at least one pair of complex conjugate roots of P_b − P_a has real part lying between a and b.

> CONJECTURE 2. Suppose that f(z) = zⁿ, n ∈ ℕ, n ≥ r + 1, and let P_c denote the Taylor polynomial to f of order r at x = c. Then every pair of complex conjugate roots of P_b − P_a has real part lying between a and b.

**Results.**

1. Conjecture 1 holds for every even r ≥ 2.
2. Let r = 2, 3 or 4, and let log |f^(r+1)| be concave on [a, b]. Then every pair has its real part strictly between a and b. The powers xⁿ with n ≥ r + 1 are of this kind. So Conjecture 2 holds for r = 4.
3. Conjecture 2 fails for every r ≥ 5. If r ≥ 7 and n ≥ r + 9, or r is 5 or 6 and n ≥ 25, then for f(x) = xⁿ and all a, b with a/b small enough some pair has real part larger than b.

| order r | some pair inside (Conjecture 1) | all pairs inside, powers xⁿ (Conjecture 2) |
|---|---|---|
| 2 | yes, in the paper | yes, in the paper |
| 3 | no, example in the paper | yes, in the paper |
| 4 | **yes** | **yes** |
| 5, 7, 9, … | open | **no** |
| 6, 8, 10, … | **yes** | **no** |

**Still open:** Conjecture 1 for odd r ≥ 5. A small numerical search for r = 5, 7, 9, 11 found no failure, but for r = 5 it came very close to the border. (Its program is not on this page.)

## The idea of the proofs

- **The formula.** P_b(x) − P_a(x) is the integral of f^(r+1)(t)(x − t)^r/r! over t from a to b. So we have a weighted mean of the powers (x − t)^r.
- **Even r.** Look at the midpoint m of the interval. The product of the distances from m to all roots is a mean of (m − t)^r. This is less than h^r, where h is half the length of the interval. So some root is closer to m than h, and its real part is in the interval. For odd r this root may be the real one.
- **r ≤ 4.** The coefficients are moments of a log-concave weight. They satisfy inequalities that are just strong enough for the criterion of Routh and Hurwitz.
- **r ≥ 5.** For very small a the polynomial is nearly 1 + ny + C(n, 2)y² + … + C(n, r)y^r, with x = b(1 + y). If all roots were on the left side, the odd part of this polynomial would have only real roots. Then Newton's inequality would hold for its last three coefficients. It does not.

The [complete proofs](PROOF.md) take about two pages.

## Prior work

- **The conjectures:** A. Horwitz, *Means and nonreal intersection points of Taylor polynomials*, J. Class. Anal. 6 (2015), 1–28, [doi 10.7153/jca-06-01](https://doi.org/10.7153/jca-06-01). A preprint is [arXiv 1408.2573](https://arxiv.org/abs/1408.2573).
- **What the paper already has.**
  - For even r there are no real roots, and for odd r there is exactly one (Proposition 1).
  - The integral formula for P_b − P_a (formula (1) there).
  - The *average* of the real parts of all roots is between a and b (Proposition 2). For r = 2 there is only one pair, so this settles r = 2. For r ≥ 4 it does not give Conjecture 1.
  - Conjecture 2 for r = 3, also for negative integer powers (Theorem 1).
  - For f(x) = x^(r+1) all real parts are (a + b)/2 (Proposition 3). This is the only part of Conjecture 1 that the paper proves for general r (page 27).
  - For r = 3 the statement of Conjecture 1 fails for f(x) = x^(3/2), a = 1, b = 36 (page 2). This does not contradict the conjecture, which is made for r > 3.
  - Conjecture 2 does not extend to negative powers. For 1/x there are failures for r = 4, 5 and 7 (page 27).
- **Known tools:** the criterion of Routh and Hurwitz, the theorem of Hermite and Biehler (we use one direction, with a proof), Newton's inequalities, and moments of log-concave weights. The zeros of the partial sums of the exponential series were studied by G. Szegő in 1924. That they are all in the left half plane only for small r may well be in the literature. We did not read a source for it, and the proof does not use one.

**The search (24 December 2026).** We found no earlier answer in the places searched:
- zbMATH: for "Taylor polynomials nonreal roots" it shows only the source and a paper on another subject;
- DataCite, three web searches, and public lists of results by other AI-assisted projects: nothing on the conjectures.

**Not read, and it could matter:** the preprint versions, which may word the conjectures differently; papers that cite the source; the literature on zeros of truncated binomial and exponential series. Crossref did not answer. arXiv and GitHub were not searched.

## Checking

One AI session found the proof for even r and the counterexamples for r = 5 to 11. A second AI session refereed this and added the cases r = 4 and r ≥ 5. A third one proved every step again, replaced a limit argument by explicit degrees n, extended the case r ≤ 4 to log-concave weights, and wrote the Lean proof and this page. A fourth one refereed this page, the proofs and the Lean statements. There has been no peer review.

```sh
sh check.sh        # about a second, needs Python 3.9
```

[check.py](check.py) tests the formula, the moment inequalities, the criterion for r ≤ 4, the inequalities for r ≥ 5 and all examples, mostly with exact fractions ([check.out](check.out)). Several planted errors must be caught. These are tests, not a proof. [picture.py](picture.py) draws the picture. The [Lean file](lean/README.md) has its own check.

## Use of AI

The proofs, the Lean file, the programs, the picture, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite A. Horwitz for the question and the conjectures.
