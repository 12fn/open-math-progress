# How long is a piece of a closed geodesic on a doubled polygon the shortest way?

## In short

Take two equal regular pentagons and sew them together along their edges, like a flat cushion. Put a rubber band around the cushion so that it is straight everywhere and closes up smoothly. Mathematicians call such a loop a **closed geodesic**. At an edge it goes over to the other side of the cushion.

Every short piece of the band is the shortest way between its two ends. A long piece is not: beyond half of the band, going around the other way is shorter. **How long can the pieces be?** If all pieces with the length 1/k of the whole band are shortest ways, the band is called a 1/k-geodesic. We look for the band with the smallest k. This k is the *minimizing index* of the cushion.

**Answer for polygons with an odd number n of sides: the smallest k is 2q, where q is the least prime factor of n.**

| sides n | 3 | 5 | 7 | 9 | 11 | 15 | 25 | 35 | 49 |
|---|---|---|---|---|---|---|---|---|---|
| least prime factor q | 3 | 5 | 7 | 3 | 11 | 3 | 5 | 5 | 7 |
| smallest k | 6 | 10 | 14 | 6 | 22 | 6 | 10 | 10 | 14 |

**What was known.** I. M. Adelstein and A. Y. W. Fong conjectured this in 2019 for odd primes. Their paper has a proof for n = 3. I. M. Adelstein, A. Azvolinsky, J. Hinman and A. Schlesinger proved in 2021 that **k ≤ 2q always works**, and that k grows without bound for large primes. They wrote that it "remains an open problem" whether 2q is the exact value. Here we prove the other half: for odd n no band does better. For even n the answer is k = 2, which was known before.

![Left: a doubled pentagon with the over-under curve through the midpoints of the edges. Right: a longer closed geodesic. Near one corner V two equally long paths between A and B are shaded](figure/image.svg)

Two rubber bands on the doubled pentagon. Solid lines are on the top side, dashed lines on the bottom side. (On the left, the two sides are drawn slightly apart.)

**Status.** Draft, 7 pages. The proof is by hand. It was found by one AI session and refereed by another one. After that, parts of it were changed and simplified, and a third AI session refereed the present text. **It is not in Lean, and no human expert has checked it.** Details are [below](#status).

## An example that you can follow

**The band in the left picture.** Mark the midpoints of the five edges. Go straight from one midpoint to the next, then change to the other side of the cushion and go on. After five segments you are back at the first point, but on the wrong side, because 5 is odd. After ten segments the band closes smoothly. So L = 10 segments.

- **One segment is a shortest way.** Take the segment from A to B in the picture. It is a straight line on one side of the cushion. A short proof in the paper shows the same for each piece of this length that bends over an edge. So k = 10 works.
- **More than one segment is not.** The segment from A to B cuts off the corner V. Exactly the same segment exists on the bottom side of the cushion. So there are **two equally long ways from A to B**. Go along the band a little beyond B. Then you may as well take the other way up to B, and this way has a kink at B. A way with a kink can be shortened. So a piece that is longer than one segment is not a shortest way, and k = 9 does not work.

**Any other band** also comes close to some corner V, as on the right. The same trick works there: exchange the two sides of the cushion and reflect in the axis through V. This gives a second way from A to B, on the other side of the corner. The closer the band is to a corner, the shorter is the piece from A to B. On the right it is about 1/33 of the band, so k = 34 is needed.

**Fifteen sides.** Here one can use every fifth midpoint only. This gives a big triangle, and the band closes after 6 segments. So k = 6, and by the theorem nothing smaller is possible.

## The result

Let X_n be the doubled regular n-gon.

**Theorem 1.** For every odd n ≥ 3 with least prime factor q, the minimizing index of X_n is 2q.

**Theorem 2.** For odd n ≥ 5, the 1/(2q)-geodesics on X_n are exactly the closed geodesics that meet the edges only in midpoints and have 2q segments. They have the shape of a regular q-gon or of a star with q points.

For n = 3 there is one more kind, with four segments. Adelstein and Fong describe it.

## What was asked

From the paper of 2019 ([arXiv:1909.09275](https://arxiv.org/abs/1909.09275), Section 3):

> **Conjecture 3.2.** If p is an odd prime, then minind(X_p) = 2p.

From the paper of 2021 ([arXiv:1909.09274](https://arxiv.org/abs/1909.09274), Section 1):

> **Corollary 1.2.** For all n, minind(X_n) ≤ 2d, where d is the smallest prime divisor of n.
>
> This corollary gives an upper bound on the minimizing index of the doubled regular n-gon, which is conjectured to be tight for odd n. Whether this bound is tight remains an open problem, but we are able to provide the following limiting lower bound:
>
> **Theorem 1.3.** For p prime, as p → ∞, the minimizing index of X_p tends towards infinity.

## How the proof works

1. **A corner near the band.** The band can be shifted parallel to itself until it hits a corner. All these parallel bands fill a strip of some height h. The trick with the two ways around V gives k ≥ L / (h · cot(π/n)).
2. **All strips.** Turn one of the two polygons around and glue parallel edges. This gives another surface, the *double n-gon*. It has many symmetries that stretch and shear. They carry every strip to a horizontal one. The result is k ≥ 2c|v|². Here |v| ≥ 1 says how much the strip is stretched, and c says how often the band runs around it before it closes.
3. **If c > 1,** then c divides n, so c ≥ q and k ≥ 2q.
4. **If c = 1,** then a certain whole number F, computed along with v, is divisible by a factor of n larger than 1. So F ≥ q. A short estimate shows |v|² ≥ q, for n ≥ 7 because |v|² > F. Again k ≥ 2q.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 7 pages. **Start here.** Section 1 has the statements, Section 2 the corner, Sections 3 to 5 the strips, Section 6 the curves through midpoints and the end of the proofs, Section 7 credit and status |
| [check/run.sh](check/run.sh) | Runs all tests and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/check.py](check/check.py) | The tests, with planted errors |
| [check/geo.py](check/geo.py) | The doubled polygon: distances and closed geodesics |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh        # a few seconds, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. The script

- finds closed geodesics for n = 3, 5, 7, 9, 15 and 21 without using the theory, follows them edge by edge, and measures distances on the surface. The least k that occurs is 2q each time, and for every geodesic that it finds k = 2q − 1 fails;
- tests the two ways around the corner on each of them;
- tests the curves through midpoints for all odd n up to 45;
- tests the formulas for the strips, for c and for F, the last one also with exact arithmetic.

The tests are repeated with planted errors, which have to be noticed. If something is wrong, the script stops with `CHECKS FAILED` and a non-zero exit code. **These are tests, not a proof.** The proof does not depend on them.

## Credit and prior work

- **The question, the conjecture, the case n = 3 and the upper bound for all n:** I. M. Adelstein, A. Y. W. Fong, *Closed geodesics on doubled polygons*, Involve 12 (2019), 1219–1227, [doi:10.2140/involve.2019.12.1219](https://doi.org/10.2140/involve.2019.12.1219), and I. M. Adelstein, A. Azvolinsky, J. Hinman, A. Schlesinger, *Minimizing closed geodesics on polygons and disks*, Involve 14 (2021), 11–52. The paper has its own short proof of the upper bound, to be complete.
- **1/k-geodesics and the minimizing index:** C. Sormani (2007). **Even n:** I. M. Adelstein (2016). Both are cited from the two papers above.
- **The double n-gon and its symmetries:** W. A. Veech, Invent. Math. 97 (1989). **The formula for c:** W. A. Veech, *The billiard in a regular polygon*, Geom. Funct. Anal. 2 (1992), 341–379. **We have not read these two papers.** We know their contents through A. Ferudun, *On seven conjectures of Fuchs…*, [doi:10.5281/zenodo.23267641](https://doi.org/10.5281/zenodo.23267641) (October 2026), Theorem H(b), which also has a second proof of the formula. We give a direct proof.
- **The pentagon:** D. Davis, D. Fuchs, S. Tabachnikov (2011), as cited by Ferudun.
- **The two ways around a corner:** both papers of Adelstein and coauthors use this trick for special bands, with four segments. For the V-shaped bands of the 2021 paper (Section 5.1) the bound is the same as ours.

What we did not find elsewhere is the bound from the corner for every band (step 1), its combination with the strips (step 2), and the estimate in step 4.

**What the searches found.** We found no earlier answer in the places searched: on 24 December 2026 DataCite, zbMATH, OpenCitations (one paper cites the paper of 2019, namely the one of 2021), two extended web searches, and public lists of recent proofs made with AI. GitHub was not searched, and Crossref did not answer. If you know of earlier work, please open an issue.

**What stays open:** we have no formula for the index of every single closed geodesic. In our examples it was always the bound of step 1, taken with the distance to the nearest corner and rounded up.

## Status

- **The proof was found by one AI session** and **refereed by a second one** (also a Claude model) on 24 December 2026. It found the theorem proved, up to corrections: a missing argument for a sign, a full proof of the upper bound for composite n, and the credit to Veech. It supplied the first two.
- **When the paper was written,** every step was proved again. Three parts were replaced by shorter or more direct arguments, and Theorem 2 was added.
- **A third AI session refereed the text of the paper,** with these changes and with its own programs. It found both theorems proved. Its corrections are included: a number in two lemmas is fixed only up to multiples of n, more credit to the two source papers, and some wording.
- **Not in Lean.**
- No peer review, no human expert.

## Use of AI

The proofs, the programs, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Adelstein and Fong, and Adelstein, Azvolinsky, Hinman and Schlesinger, for the question and the upper bound, and Veech for the double n-gon.

This work is at [github.com/12fn/open-math-progress](https://github.com/12fn/open-math-progress/tree/main/papers/doubled-polygon-geodesics).

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
