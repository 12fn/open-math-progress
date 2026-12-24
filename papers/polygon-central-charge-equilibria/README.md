# Balance points of a charged polygon with a charge in the middle

## In short

Put equal charges at the corners of a regular polygon with n corners, and one more charge q in the centre. At some points all pushes and pulls cancel. **How many such balance points are there?** We give the full answer, for every regular polygon, for every q, positive or negative, and for every force that falls off like a power of the distance.

- **In the plane of the polygon there are n or 3n balance points**, except at a few special values of q. There are 3n if q is positive but small, and again if q lies in a certain range just below −n. Otherwise there are n.
- **Both changes happen at sharp values of q**, called q₊ and −q₋. At these values balance points merge in pairs, at the distances r and 1/r from the centre, with the same r for both. (The corners are at distance 1.)
- **In space there are two more points**, straight above and below the centre, exactly when −n < q < 0.
- **None of them is stable in space.** A free charge of either sign can always escape.

![Four pictures of a square with a charge in the middle. For q = 0.2 there are 4 saddles, for q = 0.06 there are 8 saddles and 4 minima, for q = −2 there are 4 saddles, for q = −5 there are 8 saddles and 4 minima](figure/balance.svg)

*A square whose potential falls off like 1/distance². Here q₊ = 0.098 and q₋ = 5.098. A saddle is a mountain pass of the potential, a minimum is the bottom of a valley. The last picture is drawn at a smaller scale.*

**What was known before.** The public repository [Foundation-0/math0, pull request 225](https://github.com/Foundation-0/math0/pull/225), opened on 19 December 2026, already settles the **square** with a positive charge in the centre, in the plane and for every such force: 12 balance points below a sharp threshold, which is our q₊, and their types. More generally it treats the points ±e₁, …, ±e_d in d dimensions, with the total $`2(3^d-1-d)`$ for small q > 0 if 2β > d − 2. For three equal charges it finds one special central charge with three evenly curved minima, but no full count and no threshold. Full credit for this goes there, and we do not count anything about the square with q ≥ 0 in the plane as new. For q = 0 see the [earlier paper](https://github.com/12fn/polygon-charge-equilibria) and its credits. **What we add:** all regular polygons, all values of q with both signs, the sharp thresholds (q₊ for n ≠ 4 and q₋ for all n) with their common radius, the points in space, and how the thresholds behave.

**Status.** Proofs by hand. The notes behind the paper were refereed once by a separate AI session with its own programs, which found no gap. Then another AI session refereed the text of the paper and the programs. It found no gap in the proofs and asked for corrections, mainly to the credits, which are made. The corrected text has not been refereed again. Nothing is checked in Lean. There was no peer review, and no human expert has read it.

## Check one point on a pocket calculator

Take the square with corners (1, 0), (0, 1), (−1, 0), (0, −1) and the potential 1/distance². A unit charge then pushes with the force 2 · (vector from the charge)/distance⁴. We drop the factor 2. Put **q = 0.08** in the centre. We claim that (x, x) with **x = 1/√6 = 0.408248** is a balance point.

By symmetry it is enough to look at the horizontal force. Since x² + x² = 1/3, the squared distances are

- to the two near corners: 4/3 − 2x = 0.516837,
- to the two far corners: 4/3 + 2x = 2.149830,
- to the centre: 1/3.

| charges | horizontal force | value |
|---|---|---:|
| two near corners | (2x − 1) / 0.516837² | −0.68697 |
| two far corners | (2x + 1) / 2.149830² | +0.39303 |
| centre | 0.08 · x · 9 | +0.29394 |
| **sum** | | **0.00000** |

With q = 0.1 in the centre this fails at **every** point (x, x) with x between 0 and 1, because 0.1 is above q₊ = 0.0981. Indeed, for the squared distance R = 2x² from the centre the forces cancel exactly if

```math
q=\frac{4R^2(1-2R-R^2)}{(1+R^2)^2},
```

and the largest value of the right side for R > 0 is $`(3\sqrt3-5)/2=0.0981`$, at $`R=2-\sqrt3=0.268`$.

## The full count

The potential of one charge at distance d is 1/d^(2β), with any β > 0. Electric charges have β = 1/2. The numbers q₊ > 0 and q₋ > n depend on n and β.

| charge in the centre | balance points in the plane | types in the plane |
|---|---|---|
| q > q₊ | n | n saddles |
| q = q₊ | 2n | n saddles, n points where a minimum and a saddle have just merged |
| 0 < q < q₊ | **3n** | 2n saddles, n minima |
| q = 0 | n + 1 | n saddles, 1 minimum (the centre) |
| −n ≤ q < 0 | n | n saddles, and two more points off the plane if q > −n |
| −q₋ < q < −n | **3n** | 2n saddles, n minima |
| q = −q₋ | 2n | n saddles, n merged points |
| q < −q₋ | n | n saddles |

For electric charges the thresholds are

| n | critical distance r | q₊ | q₋ |
|---:|---:|---:|---:|
| 3 | 0.2122 | 0.003458 | 3.0328 |
| 4 | 0.4194 | 0.05907 | 4.2644 |
| 5 | 0.5420 | 0.21894 | 5.7175 |
| 6 | 0.6214 | 0.50404 | 7.3774 |
| 8 | 0.7179 | 1.4870 | 11.2865 |
| 12 | 0.8119 | 5.2249 | 21.3644 |

So a triangle of unit charges loses its six extra points as soon as the charge in the centre exceeds about 1/289. These numbers are computed. For the square with β = 1 the values are exact: $`q_\pm=(3\sqrt3\mp5)/2`$ and $`r=(\sqrt6-\sqrt2)/2`$.

The paper also proves how the thresholds behave for small β, for large β and for many corners. For electric charges both grow like n².

## Why it is true

**The directions.** On a circle around the centre the potential is highest towards the corners, lowest towards the side midpoints, and has no other turning points. A charge in the centre does not change this. So all balance points lie on these two kinds of rays.

**One curve decides.** Along a ray the forces cancel at distance r exactly if q equals a certain function Q(r). So one has to count how often Q takes the value q. Towards a corner Q only increases. Towards a side midpoint it goes up to q₊, down to −q₋, and up again to −n.

**Why only two turns.** The polygon looks the same from inside and outside: replacing r by 1/r changes the potential of the corner charges only by a factor. In the variable t = log r one bracket decides where Q rises and falls, and it is the same at t and −t. **The main step of the paper is that this bracket changes its sign only once for r < 1, for every n and every β.** To see it we divide by a suitable positive sum and write the quotient so that its numerator grows with r and its denominator falls. An expert would call most of the other steps routine: the inversion, the corner rays, the points on the axis, the instability in space.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 11 pages with references. **Start here.** Section 3 has the main step |
| [check/exact.py](check/exact.py) | Exact algebra: the identity behind the bracket, the square, the example above |
| [check/steps.py](check/steps.py) | Every step of Section 3 with many digits |
| [check/count.py](check/count.py) | A search for all balance points, in the plane and in space, that does not use the symmetry: 480 cases |
| [check/thresholds.py](check/thresholds.py) | The table above, the limits, and what is only computed |
| [check/logs/](check/logs/) | Stored outputs |
| [figure/figure.py](figure/figure.py) | Draws the picture on this page and the two figures of the paper |

## Check it yourself

```sh
sh check/run.sh        # under a minute on one core, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.10 or later with NumPy, SymPy and mpmath. The variable `PYTHON` selects the Python program.

The proofs do not depend on the programs. Apart from `exact.py` the programs are tests with rounded numbers: evidence, not proof.

## Credit and prior work

- **The square with a positive charge in the centre, cross-polytopes, and minima for three charges:** [Foundation-0/math0, pull request 225](https://github.com/Foundation-0/math0/pull/225), December 2026, file `ANALYSIS.md`, read at commit 79ea592. For the square it contains the count, the types and the sharp threshold q₊, for every β > 0. An AI session read the text and checked the argument for the square. It treats neither negative q nor polygons with five or more corners.
- **No charge in the centre:** the [earlier paper](https://github.com/12fn/polygon-charge-equilibria), which lists the credits for that case. The problem goes back to M. Bilogliadov, [arXiv:1404.7198](https://arxiv.org/abs/1404.7198).
- **The directions:** N. Nikolov and R. Rafailov, [Pacific J. Math. 253 (2011), 157–168](https://doi.org/10.2140/pjm.2011.253.157).
- **The triangle with a small charge in the centre, for the electric force:** T.-L. Lee and Y.-L. Tsai, *Nine equilibrium points of four point charges on the plane*, Applied Mathematics Letters 132 (2022), 108207, [doi:10.1016/j.aml.2022.108207](https://doi.org/10.1016/j.aml.2022.108207). By a summary, which is all we have seen, they have nine balance points for three equal charges at the corners and a charge in the centre that is as small as 3/1000 of them, and a procedure to compute the curves where the number changes. So the count 3n for n = 3 and this force is theirs. What we add there is the exact count for every q.
- **A triangle with two small charges near the centre:** P. Arathoon, G. Ball and M. D. Kvalheim, [arXiv:2607.27197](https://arxiv.org/abs/2607.27197). They get at least 24 balance points with five charges, which refutes Maxwell's conjecture. The configuration is different and has no threshold.
- **Three equal charges at the corners of a triangle and a fourth one on its axis:** S. Kintali (August 2026, known to us through the next paper), and G. Ball and G. Oliveira, *Maxwell's conjecture is false for all n ≥ 4*, [Zenodo 25010912](https://doi.org/10.5281/zenodo.25010912), December 2026, Theorem 1.14 and Appendix A.2. There the fourth charge is above the plane, and eleven balance points are found. Here it is in the centre, and the number is exact. We read the parts on triangles and regular polygons, not all of the 151 pages.
- **The ring problem of celestial mechanics:** a ring of n equal masses that **rotates** around a central mass. There the literature reports 5n equilibria below a critical central mass and 3n above it (T. J. Kalvouridis 1998 and later work). N. Arustamyan and others, [arXiv:2106.11416](https://arxiv.org/abs/2106.11416), prove at least 5n for a small central mass. The rotation adds a term to the equation, so neither count implies the other.
- **Seen only in part or not at all:** D. Bang and B. Elmabsout, [2003](https://doi.org/10.1088/0305-4470/36/45/006) (summary) and [2004](https://doi.org/10.1023/B:CELE.0000043568.88562.bf) (review), on means over a regular polygon and on the ring problem. The first one may contain a version of our lemma on the directions. The article of Kalvouridis from 1998 we know only through later papers.

**What the searches found.** arXiv, zbMATH Open, DataCite, Zenodo, Crossref, the web and, by topic, GitHub were searched on 23 December 2026. On GitHub only the work credited above was found. A sharp threshold was found only there, for the square with q > 0. Work that is not indexed, or that uses other words, can be missed. If you know of earlier work, please open an issue.

## What is still open

- Does q₊ grow with β for n ≥ 5? Does the critical distance grow with β? In our computations both do. For n = 3 and 4 we prove that q₊ is **not** monotone.
- Do the thresholds grow with n? Only computed, for n up to 20.
- Unequal or alternating charges at the corners.
- The exact count in the rotating frame.

## Use of AI

The proofs, the programs, the refereeing, the audit of earlier work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). For the square with a positive charge in the centre please cite Foundation-0/math0.

## Licence

Code, figure and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
