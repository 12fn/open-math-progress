# How fast can a polynomial of odd degree grow?

## In short

Take three numbers a, b, c in the plane (complex numbers) with two rules: **none is farther than 1 from zero, and their sum is 0.** Form the product (1 + a)(1 + b)(1 + c). How far from zero can it get?

A natural guess is to spread the numbers evenly on the unit circle: 1 and the two other cube roots of 1. The product is then **2**. But one number inside the circle does better. Take 1/2 and the two numbers −1/4 ± i√15/4, which lie on the circle. The product is 3/2 · 3/2 = **9/4**, and this is the best possible.

The same question can be asked for any number n of factors, and for (1 + ρa)(1 + ρb)… with a radius ρ > 0. It is a question about polynomials: how large can f be at distance ρ from 0 if f(0) = 1, f′(0) = 0, the degree is n and f has no zero inside the unit circle?

- **Even n:** the answer was known. Half of the numbers are i, the other half are −i.
- **Odd n:** the numbers cannot be split into two equal halves. M. A. Qazi asked in 2007 what happens then, and solved n = 3 for ρ ≤ 1. The question goes back to Q. I. Rahman, who had asked James Clunie. **We give the answer for all odd n and all ρ > 0, with all best choices.**
- **Clunie's guess.** Clunie proposed to check a formula. It turns out to be wrong for every odd n ≥ 5 and all radii 0 ≤ r < 1.

![The best five numbers. Left, for radius 1/2: one number at 1/3 inside the unit circle, and two points of the circle, close to i and −i, used twice each. Right, for radius 3/2: one number at 1 and two points of the circle, a bit to the left of i and −i, used twice each](figure/extremal.svg)

**Status.** Draft. The proof in the paper is by hand. A separate proof with a computer confirms the result. Each was checked by a separate AI session. No peer review, no human expert. Details are [below](#status).

## The result

Let n = 2m + 1 ≥ 3 be odd, let |ζ₁|, …, |ζₙ| ≤ 1 with ζ₁ + … + ζₙ = 0, and let f(z) = (1 + ζ₁z)⋯(1 + ζₙz). For |z| = ρ ≤ (n+1)/(n−1)

```math
|f(z)|\le\Bigl(1+\frac{n-1}{n+1}\,\rho^2\Bigr)^{(n+1)/2},
```

and for |z| = ρ ≥ (n+1)/(n−1)

```math
|f(z)|\le(1+\rho)\Bigl(1+\rho^2-\frac{2\rho}{n-1}\Bigr)^{(n-1)/2}.
```

Both are sharp. At the point z = ρ equality holds only for these numbers, with u = min(1, mρ/(m+1)):

- u, once
- −u/(2m) + i√(1 − u²/(4m²)) and −u/(2m) − i√(1 − u²/(4m²)), m times each

So the best polynomial depends on the radius. For ρ < (n+1)/(n−1), and so for all ρ ≤ 1, exactly one of its zeros is off the unit circle.

## An example by hand

**Three factors, ρ = 1.** Here m = 1 and u = 1/2.

| Numbers | Product | |
|---|---|---|
| 1, −1/2 ± i√3/2 | 2 · (1 − 1 + 1) | = 2 |
| 1/2, −1/4 ± i√15/4 | 3/2 · (1 − 1/2 + 1) | = 9/4 |

For a pair a ± ib on the circle the two factors give 1 + 2a + a² + b² = 2 + 2a. So for s and −s/2 ± ib the product is (1 + s)(2 − s) = 9/4 − (s − 1/2)². This is largest for s = 1/2.

**Five factors, against Clunie's guess.** For n = 5 the guess is that |f(r)| / |f(1)| is never below (1 + r³)(1 + r²)/4. At r = 0 this is 1/4 = 0.25. Take f(z) = (1 + z)(1 − z/2 + z²)². Then f(0) = 1 and f(1) = 2 · (3/2)² = 4.5, and 1/4.5 = 0.222… is smaller. For the other radii

```math
\frac{(1+r^3)(1+r^2)}4-\frac{f(r)}{f(1)}=\frac{(1-r)^2(1+r)(1+r+r^2)}{36}>0 .
```

## How the proof works

1. In a best choice **at most one number is inside the circle.** If two were inside, one could push them in opposite directions and gain. This is in Qazi's paper.
2. A best choice cannot be improved by small moves. This gives an equation for the numbers on the circle, and it has few solutions. So **the numbers on the circle sit at only two or three different points.**
3. The sum is 0 and n is odd. Counting then shows that **two points are used m times each,** and one number is left over.
4. Only a family with two parameters remains, and there one can calculate.

For ρ ≤ 1, step 2 is short: a certain angle turns exactly twice when a point runs round the circle. For ρ > 1 the angle can turn back, and a page of estimates is needed (Section 6 of the paper).

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 9 pages. **Start here.** Sections 2 to 6 have the proof, Section 7 the open problem |
| [check/check.py](check/check.py) | Tests of the formulas and of the main estimates of the proof, each one also with a planted error |
| [check/logs/check.log](check/logs/check.log) | Stored output |
| [certificate/](certificate/README.md) | The second proof, written out, with two separate programs for its main inequality and their stored outputs |
| [search/search.py](search/search.py) | A numerical search for better numbers, with the stored output [search.log](search/search.log) |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh                       # a few seconds, should end with ALL CHECKS PASS
sh certificate/run.sh some/directory  # less than a minute, compiles into this directory, should end with CERTIFICATE AGREES
python3 search/search.py              # one to two minutes, needs numpy and scipy
cd paper && tectonic -X compile paper.tex
```

The first two need Python 3.9 or later without packages, and the second also a C++ compiler. **The proof in the paper does not depend on any program.**

## What is still open

- **Two radii.** Qazi asks for the largest value of |f(r₂e^{iγ}) / f(r₁e^{iγ})| for 0 ≤ r₁ < r₂ ≤ 1. We answer only r₁ = 0. For r₁ > 0 we conjecture that the same kind of numbers is best, so that the answer is

  ```math
  \max_{0\le u\le1}\ \frac{1+r_2u}{1+r_1u}\left(\frac{1+r_2^2-r_2u/m}{1+r_1^2-r_1u/m}\right)^m .
  ```

  A search with 2000 random pairs of radii and n = 3, …, 11 found nothing better. A small part is proved: if 1/r₁ + 1/r₂ ≥ 4 and a best choice has a number inside the circle, then the others sit at two points, m times each.
- **Clunie's formula for n = 3.** It fails for r < (1 + √13)/6 = 0.767… For larger r the search agrees with it, but there is no proof here.
- **Other sums.** Qazi's question allows f′(0) ≠ 0. For odd n this is not treated here.

## Credit and prior work

- **The question, n = 3 for ρ ≤ 1, and step 1 of the proof:** M. A. Qazi, *On the maximum modulus of polynomials. II*, J. Inequal. Pure Appl. Math. 8 (2007), no. 3, Art. 72. The extremal cubic printed after Theorem 2.2 there has two small misprints: under the roots 4 − ρ² should read 16 − ρ², and in the last factor e^{−iγ} is missing. The theorem itself is right.
- **Even n:** M. A. Qazi, Proc. Amer. Math. Soc. 115 (1992), 337–343, and M. A. Qazi, Q. I. Rahman, Ann. Univ. Mariae Curie-Skłodowska Sect. A 54 (2000), 107–115. Known to us through the paper of 2007.
- **Before that:** T. J. Rivlin (1960) and N. K. Govil (1985), also through the paper of 2007.

**What we have not read:**

- M. A. Qazi, Ann. Univ. Mariae Curie-Skłodowska Sect. A 67 (2013), no. 2, 59–64 (Zbl 1293.30002)
- Q. I. Rahman, G. Schmeisser, *Analytic Theory of Polynomials*, Oxford 2002
- M. A. Qazi, Q. I. Rahman, *A question concerning a polynomial inequality and an answer*, Nonlinear Anal. 71 (2009)
- M. A. Qazi, *Remarks on two recent results about polynomials with prescribed zeros*, Sarajevo J. Math. 9(22) (2013), 217–220
- N. K. Govil, M. A. Qazi, Q. I. Rahman, *Inequalities describing the growth of polynomials not vanishing in a disk of prescribed radius*, Math. Inequal. Appl. 6 (2003), 453–467
- D. Dryanov, Q. I. Rahman, *On the growth of polynomials*, Proc. Amer. Math. Soc. 126 (1998), 1415–1423

We do not know whether they treat odd degrees. So parts of the result may be known.

**What the searches found.** On 23 December 2026 zbMATH, DataCite, Zenodo and the web were searched, with few queries, and the publication list of Q. I. Rahman was read. No treatment of odd n ≥ 5 was found. MathSciNet and lists of papers that cite Qazi's were not searched. If you know of earlier work, please open an issue.

## Status

- **The notes behind the paper** contained the second proof, the one with a computer. They were refereed once by a separate AI session with its own programs. It found the proof correct and asked for small corrections, which are included.
- **The proof by hand** was found by that referee. It was gone through again step by step when the paper was written, and two estimates were simplified.
- **The paper in its present form** was then read by a further separate AI session, which checked the proof by hand line by line and compared the text with Qazi's paper. It found no gap and asked for small corrections, which are included.
- No peer review, no human expert.

## Use of AI

The proofs, the programs, the refereeing, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Qazi's paper for the question.

## Licence

Code, certificate, figure and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
