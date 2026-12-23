# Trapezohedra with similar faces: none for n ≥ 4, and what happens at n = 3

**In short.** A *trapezohedron* is a solid with a point at the top and a point at the bottom. Its surface consists of n equal kites around the top point and n equal kites around the bottom point. The cube, standing on a corner, is an example with n = 3. The ten-sided die of role-playing games has n = 5.

Can the upper kites be a scaled copy of the lower ones, the same shape but another size? In 2019 Chirag Mehta searched for such solids, found one unusual example for n = 3 and none for n = 4 and 5, and conjectured that there are none for larger n.

1. **The conjecture is true:** for every n ≥ 4 there is no such solid.
2. **For n = 3 it depends on what "similar" means.** Mehta's solid is the only one, and it is a true solid. But its upper faces are *darts* (arrowheads, kites with a corner that points inwards) and its lower faces are ordinary kites. The sides have the same ratios, and the shapes are different. The author says this openly. With "similar" in the strict sense of geometry there is no example for n = 3 either.
3. **Twisted solids do not help, and neither do mirror images.** The same is true for trapezohedra that are twisted around their axis, and also if the lower faces may be mirror images of the upper ones.

![The solid for n = 3 from the side and from below, and its two kinds of faces, a dart and a kite](figure.svg)

*The solid for n = 3. It stands on three points. From above it shows three darts, and from below three kites that form a hollow. The kite has the sides 1.07 and 0.41, the dart 2.80 and 1.07.*

**An example you can check by hand.** Put $`\varphi=\tfrac{1+\sqrt5}2=1.618\ldots`$, the golden ratio, so $`\varphi^2=\varphi+1`$. In the solid for n = 3

- three corners P lie on a circle of radius 1 at height 0,
- three corners Q lie on a circle of radius 1/φ² = 0.382 at height 1/φ = 0.618, half-way between the P,
- the corner B has height 2/φ² = 0.764 and the corner A has height φ² = 2.618, both on the axis.

By Pythagoras, with 60° between neighbouring P and Q:

| | squared length | length | ratio |
|---|---|---|---|
| AP | 1 + φ⁴ = 7.854 | 2.803 | |
| PQ | 1/φ² + 1 + 1/φ⁴ − 1/φ² = 1.146 | 1.070 | PQ : AP = 0.382 |
| BQ | 1/φ⁴ + (2/φ² − 1/φ)² = 0.167 | 0.409 | BQ : PQ = 0.382 |

The dart has the sides AP, AP, PQ, PQ, and the kite has the sides PQ, PQ, BQ, BQ. So all sides of the kite are 0.382 times those of the dart. But the long diagonals are BP = 1.258 and AQ = 2.036, with ratio 0.618. **So the kite is not a small copy of the dart.**

> **Checking status (23 December 2026):** hand proof, one to two pages of school algebra, with exact tests. The notes behind this page were refereed once, by a separate AI session with its own programs. The verdict was "sound with fixes", and the fixes are made here. The shorter algebra for n ≥ 4 and the statements on twisted and on convex solids come from that session. Their proofs were worked through again when this page was written. A second separate AI session then read all of this page, with the proof, and tested it with its own programs. The verdict was "ready with fixes", and the fixes are made here. One case, faces that are rhombi, was missing in the proof for convex solids. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier proof. **Mehta's preprint on EasyChair was not seen.** We know it only from a search result, and it may differ from the printed paper. GitHub was searched by name and topic, code and issues, on the same day, with nothing relevant. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

Chirag Mehta, [*Search for a Perfect Unequal Trapezohedron with Similar Faces*](https://archive.bridgesmathart.org/2019/bridges2019-525.pdf), Bridges 2019 Conference Proceedings, 525–528. On p. 528:

> It is conjectured that a Perfect Unequal n-Trapezohedron does not exist, except when n = 3.

And on the solid for n = 3, from the abstract (p. 525) and from p. 528:

> However one such polyhedron exists where its upper faces are concave kites (dart shaped) instead of a convex kite.

> While it is disappointing to see that the upper faces are concave rather than being a convex kite, similar to the lower faces, it is satisfying to note that if the upper faces are made into kite, similar to the lower kites, then 6 smaller and 6 larger kites can be used to construct a 'Kite Dodecahedron' (Figure 6).

The paper derives its equations for n = 3, 4 and 5 and solves them by plotting. It does not define "perfect" or "similar" formally. Its equations compare squares of lengths, so they cannot tell a kite from a dart. This is the reason for the two meanings below.

## What is proved

*Weakly similar* means: similar, or similar after two adjacent equal sides of one kite are folded over to the other side of the diagonal between their free ends. This turns a kite into a dart and keeps all sides. It is the meaning in which the conjecture has the exception n = 3.

| | weakly similar faces | similar faces (usual sense) |
|---|---|---|
| n = 3 | exactly one solid, up to scaling | none |
| n ≥ 4 | **none** | **none** |

In each case "none" means: no solid in which the upper faces are *not* congruent to the lower ones.

- The table is for the usual, untwisted shape, as in the source.
- **Twisted solids:** for similar faces in the usual sense, the answer "none" holds for every n ≥ 3 if one only assumes that the solid looks the same after a rotation by 360°/n.
- **Convex solids:** here no symmetry is assumed at all. If the upper faces are equal kites, the lower faces are equal kites, and both kinds have their axis through the top or bottom corner, then the solid is automatically a symmetric one, unless some of the faces are rhombi. In that case similar faces are rhombi with the same side, and so they are congruent. So the answer is "none" again.

The precise statements and the proofs are in [PROOF.md](PROOF.md).

**How the proof works.** Let u be the ratio of the two radii. The two conditions on the sides give two formulas for the height of the solid. Together they say that u + 1/u = 1/C or u + 1/u = 2C + 1/C, with C = cos(180°/n). For n ≥ 4 the first equation has no solution, and the second one would make the square of the height negative or impossible. For n = 3 the second equation is u + 1/u = 3, and this is the golden ratio that Mehta observed in the sides of the faces.

## What is not proved

- Weakly similar faces for twisted solids are not treated. The faces are then in general not kites.
- Solids whose upper faces differ among themselves are not treated.
- Star forms, which cross themselves, behave differently. If the ring is a five-pointed star, there is an example with truly similar convex kites, with ratio 0.346 (a numerical check, [PROOF.md, Section 7](PROOF.md#7-remark-star-forms)). It does not contradict the conjecture, which is about ordinary solids.

## What was known, and by whom

- **Chirag Mehta (2019):** the question, the solid for n = 3 with the golden ratio, the numerical treatment of n = 4 and 5, and the conjecture. The paper also shows how the solid and a "Kite Dodecahedron" fill space.
- What we add is the proof for all n ≥ 4, the uniqueness for n = 3 by algebra, and the statements on twisted and convex solids. The method is elementary.

## Check it yourself

```sh
sh check.sh        # about a second, needs Python 3.9
```

Set `PYTHON` to choose an interpreter.

| Program | What it does |
|---|---|
| [check.py](check.py) | Proves the algebraic identity of the proof with exact fractions, checks the solid for n = 3 with exact numbers a + b√5, scans n = 3 to 150 for solutions without using the identity, goes through the eight ways to match the faces of a twisted solid, and computes the star form ([check.out](check.out)) |
| [figure.py](figure.py) | Draws the picture from the coordinates |

## Not checked

- Mehta's EasyChair preprint, see above.
- The quotations were compared with the text extracted from the PDF of the paper, not with the page image.
- Equations (8) to (13) of the paper were not compared one by one with ours. The results agree: the same solid for n = 3, and none for n = 4 and 5.

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Mehta for the question and for the solid with n = 3.
