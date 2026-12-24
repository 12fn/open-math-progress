# Flat interpolation of f(x) = x at equally spaced points: odd order is better than conjectured

**In short.** Take n + 1 equally spaced points in [−1, 1]. Look for the polynomial that has the value x at each of these points and is very flat there: its derivatives of the orders 1 to m − 1 are zero. This is *Hermite–Fejér interpolation* of order m for the function f(x) = x. T. M. Mills and S. J. Smith (1994) proved for even m how fast the error grows with n, and conjectured the same rate for odd m ≥ 3. **The conjecture is false, for every odd m ≥ 3 and every x with 0 < |x| < 1.** Their theorem for even m stands.

- **Near the middle there is no growth at all.** For odd m the polynomials converge to x on an interval around 0. For m = 3 this is |x| ≤ 0.523.
- **Outside this interval the error grows exponentially, but more slowly than conjectured.** The rate is smaller by a constant, 0.432 for m = 3.
- **The reason:** for odd m the contributions of neighbouring points have opposite signs and nearly cancel.

![Left: growth rates for m = 3. The conjectured curve is positive for all x above 0. The true one is 0 up to x = 0.523 and then runs 0.432 below the conjectured one. Right: the exact error for n up to 60. At x = 0.3 it falls below 0.01, at x = 0.85 it grows above 10 to the power 17.](picture.svg)

> **Status (24 December 2026):** settled, the conjecture is false. Proved by hand for all odd m ≥ 3 ([PROOF.md](PROOF.md)), not formalised in Lean. One AI session found the result and a proof. The directing session computed exact values for m = 3 and n up to 60 with its own program; they agree with the result and not with the conjecture. Another AI session proved every step again, made the proof shorter, added formula (4) and wrote this page. A further AI session (also a Claude model) refereed this version on 24 December 2026. It derived every step again, found no error in the proof, and compared the result with exact values from its own program, for several m between 2 and 21 and n up to 321. They agree with the rate, with formula (4), and for even m with the theorem of the paper. No human expert has checked it. **One likely place of an earlier answer could not be read: the thesis of G. J. Byrne (1999)**, see [prior work](#prior-work).

## Small examples

**Two points, m = 3.** The points are −1 and 1. We need H(±1) = ±1 and H′ = H″ = 0 at both points. The solution is

H(x) = (15x − 10x³ + 3x⁵)/8.

For example H(1) = (15 − 10 + 3)/8 = 1, and H′(x) = 15(1 − x²)²/8 has double zeros at ±1.

**Three points, m = 3.** The points are −1, 0 and 1. Then

H(x) = (35x³ − 42x⁵ + 15x⁷)/8.

It is flat at 0 too, because its lowest power is x³. At x = 1/2 the value is 0.397, so the error is 0.103.

What happens for many points? Here are errors for m = 3. Each entry is the larger one of |x − H(x)| for n and n + 1, because the error is 0 when x happens to be one of the points.

| x | n = 10 | n = 20 | n = 40 | n = 60 | conjectured rate | true rate |
|---|---|---|---|---|---|---|
| 0.3 | 0.0234 | 0.0123 | 0.00628 | 0.00422 | 0.137 | 0 |
| 0.5 | 0.0276 | 0.0155 | 0.0077 | 0.00523 | 0.392 | 0 |
| 0.7 | 0.199 | 0.403 | 283 | 310,000 | 0.811 | 0.380 |
| 0.85 | 2.79 | 30,400 | 3.45·10⁹ | 3.18·10¹⁸ | 1.280 | 0.849 |

A rate R means that the error grows roughly like e^(Rn). For x = 0.5 and n = 60 the conjectured rate would give a factor of about 10¹⁰. In fact the error is 0.005 and falls like 1/n.

**Why odd and even m differ.** Near the middle, neighbouring points have contributions of almost the same size. For even m all contributions from the points on one side of x have the same sign. For odd m the signs alternate. An old example of this effect is the sum of cubes of binomial coefficients with alternating signs:

1³ − 4³ + 6³ − 4³ + 1³ = 1 − 64 + 216 − 64 + 1 = 90, but without signs 346.

In general the sum with signs is (3N)!/(N!)³ up to its sign (Dixon's identity). It grows like 27^N, and the sum without signs grows like 64^N. For m = 3 and n = 2N the growing part of our error is smaller than conjectured by the same factor (27/64)^N, apart from powers of n.

## What was asked

**T. M. Mills and Simon J. Smith**, *On the divergence of Hermite–Fejér type interpolation with equidistant nodes*, Bulletin of the Australian Mathematical Society 49 (1994), 101–110, [doi:10.1017/S0004972700016130](https://doi.org/10.1017/S0004972700016130) (free PDF there). We read the whole paper. H̄_{mn}(f, x) is the polynomial of degree at most m(n + 1) − 1 that agrees with f at the points x_k = −1 + 2k/n, k = 0, …, n, and whose derivatives of the orders 1, …, m − 1 are zero there. Theorem 1 (page 103):

> "Suppose m ≥ 2 is even, and g(x) ≡ x. Then for each x in 0 < |x| < 1, the (0, 1, …, m − 1) Hermite–Fejér interpolation polynomials H̄_{mn}(g, x) based on the equidistant nodes […] satisfy
>
> (1.3) lim sup_{n→∞} (1/n) log |H̄_{mn}(g, x) − g(x)| = (m/2) [(1 + x) log(1 + x) + (1 − x) log(1 − x)]."

After the theorem:

> "We also point out that our proof of Theorem 1 does not readily adapt to the case when m(≥ 3) is an odd number. However, we conjecture that Theorem 1 remains true for all such values of m. (For m = 1, Theorem 1 is false, since H̄_{mn}(g, x) ≡ g(x), although (by (1.2)) it does hold true if g is replaced by h(x) ≡ |x|.)"

## The answer

Write φ(x) = (1 + x) log(1 + x) + (1 − x) log(1 − x).

**Theorem.** Let m ≥ 3 be odd, and 0 < |x| < 1. Then

limsup (1/n) log |H̄_{mn}(g, x) − x| = max(0, (m/2) φ(x) + m log cos(π/(2m))).

This is always smaller than (m/2) φ(x). Let x_m be the number in (0, 1) with φ(x_m) = −2 log cos(π/(2m)). Then the polynomials converge to x uniformly on [−x_m, x_m], and they diverge for x_m < |x| < 1. At each point x ≠ 0 of [−x_m, x_m] the order 1/n of the error is exact: the error is at most a constant times 1/n, and for infinitely many n it is at least a smaller positive constant times 1/n.

*Why limsup.* The error is 0 whenever x is one of the points, and for a rational x this happens for infinitely many n. The limsup looks at the largest errors only. The paper does the same.

| m | x_m | the rate is lower by |
|---|---|---|
| 3 | 0.52307 | 0.4315 |
| 5 | 0.31412 | 0.2509 |
| 7 | 0.22439 | 0.1777 |
| 9 | 0.17453 | 0.1378 |

For large m, x_m is about π/(2m). So the interval of convergence shrinks.

**Two more facts** from the proof:

- Inside the interval, for |x| < x_m, the error is known up to an exponentially small term. For m = 3 it is sin(πn(1 + x))/(πn).
- Outside, [PROOF.md](PROOF.md) has a formula for the error itself, not only for its rate (formula (4)). For m = 3, x = 6/7 and n = 83 it is off by about 3 percent.

**The case m = 1 as a test.** Here cos(π/2) = 0 and the logarithm is −∞. This fits: ordinary interpolation gives back x without any error.

**The idea of the proof.** The error is a sum over all points. We write it as an integral along a line in the complex plane, parallel to the real axis, plus a small periodic function of size 1/n. This needs a periodic function that looks like u at every integer point, up to the order m. For odd m there is a very simple one: t minus a multiple of the integral of sin^(m−1)(πt). The integral is then decided by a single point of the line, a saddle point. Its height above the axis is about n·tan(π/(2m))/2 steps, and this gives the factor cos(π/(2m))^(mn).

## What is known and what is added

- **From the paper:** the theorem for even m and the conjecture. The theorem stands. The estimates in the first half of its proof also show, if one takes absolute values of all terms, that the conjectured rate is an upper bound for odd m.
- **Older:** D. L. Berman (Uspekhi Mat. Nauk 13 (1958), 143–148) proved the divergence for m = 2 and f(x) = x. L. B. Mendelevič (1971) proved for even m that the polynomials diverge for another simple function, on a set of points of positive measure. S. Bernstein (Math. Ann. 79 (1918), 1–12) proved the divergence for m = 1 and |x|. The exact rate in that case is due to G. J. Byrne, T. M. Mills and S. J. Smith (Bull. Austral. Math. Soc. 42 (1990), 81–89, [doi:10.1017/S0004972700028161](https://doi.org/10.1017/S0004972700028161)). We know these results from the paper of 1994.
- **Classical:** the saddle point method, and its use for alternating sums of powers of binomial coefficients (N. G. de Bruijn, *Asymptotic Methods in Analysis*). We have not opened the book. That it treats these sums is confirmed by the page [Binomial Sums](https://mathworld.wolfram.com/BinomialSums.html) of MathWorld; the method is quoted from memory.
- **Not found elsewhere:** the rate for odd m ≥ 3 and the convergence near 0.
- **Not answered:** the same question for other functions than x.

This is a small question about one function. Nobody would interpolate x in this way in practice. The interest is in the contrast: Hermite–Fejér interpolation became known because the order m = 2 converges for all continuous functions at Chebyshev points, where ordinary interpolation (m = 1) can fail. For f(x) = x at equally spaced points it is the odd orders that behave better.

## Prior work

**Not read, and important.** Graeme J. Byrne, *Hermite–Fejér interpolation methods*, PhD thesis, La Trobe University, Bendigo, 1999, [doi:10.26181/32283180](https://doi.org/10.26181/32283180). It was written at the university of the two authors, five years after their paper, by a co-author of theirs, on the same subject. Its DOI was registered in May 2026. The site did not serve our automated request, so we know only the title. **If odd orders at equally spaced points were treated before, this is the most likely place.**

**Also not read:** T. M. Mills and S. J. Smith, *A note on Hermite–Fejér interpolation on equidistant nodes*, Acta Mathematica Hungarica 63 (1994), 45–51, [doi:10.1007/BF01874713](https://doi.org/10.1007/BF01874713). It is by the same authors, from the same year, and on the same points. By its review in zbMATH it is about convergence at the single point x = 0, for bounded functions that are continuous there. For f(x) = x the error at 0 is always 0, so the review does not suggest an overlap with the theorem above. And L. B. Mendelevič, *Divergence of the Hermite interpolation polynomials with multiple equidistant nodes* (in Russian), in Proceedings of the Central Regional Association of Mathematics Departments, Functional Analysis and the Theory of Functions 2 (Kalinin, 1971), 136–142. The authors of the paper of 1994 name it as the only earlier source for orders m ≥ 3 that they could find, and describe a result for even m. We do not know whether it also treats odd m. The authors knew it when they made their conjecture. Also not read: P. O. Runck, *Sur la convergence des polynômes d'interpolation de Lagrange et d'Hermite aux nœuds équidistants*, C. R. Acad. Sci. Paris 245 (1957), 1211–1213, which the note cites. The two long papers of Runck that followed (J. Reine Angew. Math. 208 (1961), 51–69 and 210 (1962), 175–204) treat Lagrange interpolation, that is m = 1.

**The search (24 December 2026).** We found no earlier answer in these places:

- zbMATH: the review of the paper of 1994, which mentions the conjecture without an answer; the 22 papers of S. J. Smith on interpolation, those of T. M. Mills since 1993 and of M. Revers, by title and review; titles with "Hermite–Fejér" and "divergence", or with equidistant nodes; and, by title, the papers that cite the older literature (26 that cite Berman on Hermite–Fejér interpolation, 21 that cite Mills on equidistant nodes);
- OpenCitations: one citing paper, M. Revers, *On Lagrange interpolation with equally spaced nodes* (Bull. Austral. Math. Soc. 62 (2000), 357–368, [doi:10.1017/S0004972700018876](https://doi.org/10.1017/S0004972700018876)). It mentions the paper of 1994 in one sentence and treats m = 1. No paper is listed that cites the note in Acta Mathematica Hungarica. Sixteen papers cite the paper of 1990 by Byrne, Mills and Smith, one of them the paper of 1994. By title, none of the others is about Hermite–Fejér interpolation;
- G. J. Byrne and S. J. Smith, *On Berman's phenomenon for (0,1,2) Hermite–Fejér interpolation* (J. Numer. Anal. Approx. Theory 48 (2019), 3–15). This is the case m = 3 for other points (Chebyshev points with the end points). Equally spaced points do not occur in it;
- DataCite: records by the authors, and records on Hermite–Fejér interpolation;
- one extended web search with the words of the question;
- our own list of results, and public lists of recent proofs made with AI.

The survey of S. J. Smith, *Generalized Hermite–Fejér interpolation polynomials* (Expositiones Mathematicae 18, 2000), was not read; its review speaks of Chebyshev points. Papers of P. Vértesi and Y. G. Shi on odd orders for general points were seen by title and review only. **Not searched:** GitHub and Crossref.

## Checking

```sh
sh check.sh          # about one second, needs only Python 3.9
```

[check.py](check.py) computes all values of H as exact fractions. It finds H for small cases by solving the conditions directly and compares this with the summation formula in 92 cases. It makes the tables above, and it compares the exact errors with the formulas of the proof for m = 3, 5 and 7 ([check.out](check.out)). At the end, four false statements must be recognised as false ("planted errors" in the output). The program tests the formulas. It does not prove the theorem. [picture.py](picture.py) draws the picture.

## Use of AI

The result, the proof, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Mills and Smith for the question.
