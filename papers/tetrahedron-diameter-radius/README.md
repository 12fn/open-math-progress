# How far apart can two points on a tetrahedron be?

## In short

**An ant lives on the surface of a solid body.** It cannot fly and it cannot dig. The distance of two points is the length of the shortest way that the ant can walk. Two numbers describe how large the surface is for the ant:

- The **diameter** is the largest distance of two points.
- The **radius** belongs to the best place for a home. From there the farthest point is as near as possible, and the radius is the distance to this farthest point.

The diameter is always at least as large as the radius, and at most twice as large. Where in between is it?

| Surface | Diameter divided by radius | Why |
|---|---|---|
| Sphere | 1 | No place is better than another. The farthest point is always the opposite point |
| Flat disc with two sides | 1 | From every point the farthest distance is one full diameter of the disc, also from the centre: the ant has to go around the rim to the centre of the other side |
| Regular tetrahedron (four equilateral triangles) | 2/√3 ≈ 1.155 | See the example below |
| Some very thin tetrahedra | 2 | They are almost a line segment, and the best home is in the middle |

**The theorem.** For every tetrahedron the diameter is at least 2/√3 ≈ 1.155 times the radius. **Only the regular tetrahedron has exactly this value.** One also knows a good place for the home: from the midpoint of a longest edge no point is farther than √3/2 ≈ 0.866 times the diameter.

J. Itoh, J. Rouyer and C. Vîlcu asked for a proof of this inequality (preprint 2019, journal 2021). They had proved that the quotient is larger than 1.

![The regular tetrahedron with edge 1, cut open into a strip of four triangles. A blue segment of length 1 joins the midpoints of two opposite edges. A red segment of length 2/√3 joins a vertex and the centre of the opposite face](figure/strip.svg)

**Status.** Draft, 8 pages. The proof is by hand and does not use a computer. It was found and written by AI sessions. A second AI session refereed the notes behind the paper, and a fourth one refereed the paper itself. No human expert has checked the work. Details are [below](#status).

## An example that you can follow

**The regular tetrahedron with edge 1.** Cut it open and lay it flat. You get a strip of four equilateral triangles (picture). The ant walks on the strip as on a sheet of paper, so the shortest way inside the strip is a straight line. For the two pairs of points below, no way around the strip is shorter.

1. **Two midpoints.** The edges *ab* and *cd* have no common corner. In the picture their midpoints are joined by the blue segment. It is parallel to the side *ad* of the strip, so its length is **1**.
2. **A corner and a face.** Take the corner *d* and the centre of the opposite face *abc* (red). An equilateral triangle with side 1 has the height √3/2 ≈ 0.866. The centre is at one third of the height, 0.289 above the side. The red way crosses the edge *ac* at a right angle. First it runs through the whole height of one triangle, then through a third of the height of the next one. Together this is 0.866 + 0.289 = **1.155 = 2/√3**.
3. **The quotient.** No two points are farther apart than 2/√3. From the midpoint of an edge no point is farther than 1, and no other home is better. So the diameter is 2/√3, the radius is 1, and the quotient is 2/√3 ≈ 1.155. J. Rouyer computed these values in 2003. The paper has a short proof of them.

**What if we stretch one edge?** Then the diameter and the radius can change. The theorem says that the quotient becomes larger, whatever we do with the edges, unless all six are equal again.

## The result

Let T be the surface of a tetrahedron that is not flat, with the walking distance ρ. Let Diam(T) be the diameter and Rad(T) the radius.

**Theorem.** Let o be the midpoint of a longest edge. Then ρ(o, y) ≤ (√3/2) · Diam(T) for all points y of T. Hence Diam(T)/Rad(T) ≥ 2/√3. Equality holds here if and only if T is regular.

This is Open Problem 1 of Itoh, Rouyer and Vîlcu:

> **Open Problem 1.** Prove that 2/√3 ≤ Diam(T)/Rad(T), with equality for the regular tetrahedron.

Two remarks.

- **For the midpoint o, equality is common.** Take an equilateral triangle as one face, and put the fourth corner close to the centre of this face. Then the farthest point from o has exactly the distance (√3/2) · Diam(T). In these cases another home is better than o.
- **Flat tetrahedra.** If the four corners lie in a plane, the surface is a triangle or quadrilateral with two sides. The inequality holds there too, as a limit. We say nothing about equality in this case.

## How the proof works

1. **Near faces.** Let *ab* be a longest edge, with length 1. For points in the two faces at this edge, and for points y whose shortest way from *a* crosses *bc* or *bd*, the claim follows from the formula for the median of a triangle.
2. **Far points.** Suppose that y is too far from o. Then we look for a second point X that is farther from *b* (or from *a*) than the diameter. This is impossible.
3. **Where to find X.** The height of an equilateral triangle is √3/2 times its side. So one can turn by 30° about a corner and enlarge by 2/√3. This takes the midpoint of the opposite side to one of its ends. It takes the way from o to y, which is too long by assumption, to a way from *b* to X, which is longer than the diameter.
4. **Other faces.** If the face is not equilateral, the turn does not fit exactly. One shows that the equilateral case is the worst one. For this one compares the angles at *a* and *b* with the angles that the distance from o to y requires.
5. **X is really there.** The point X was found in the plane. One has to show that it lies on an unfolded face, and that no shorter way leads around another corner.

**What stays open.** We have no list of all tetrahedra with equality for the midpoint o.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 8 pages. **Start here.** Section 1 has the statement and the idea, Section 2 the easy cases, Sections 3 to 7 the main case, Section 8 the equality, Section 10 searches and status |
| [check/run.sh](check/run.sh) | Runs all tests and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/check.py](check/check.py) | The tests, with planted errors |
| [check/exact.py](check/exact.py) | The identities and constants of the proof, checked exactly |
| [check/tetra.py](check/tetra.py) | Distances on the surface of a tetrahedron, by unfolding |
| [figure/figure.py](figure/figure.py) | Draws the pictures from computed coordinates |

## Check it yourself

```sh
sh check/run.sh        # less than a minute, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

The first line needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. The script

- checks the identities of the proof exactly, as identities of polynomials, and the numerical constants;
- compares the distance program with a second formula that needs no unfolding, for 4,800 pairs of points on tetrahedra with equal opposite edges;
- compares it with shortest paths in a graph on the surface, for 3,000 pairs of points on tetrahedra of all kinds;
- looks for far points from the midpoint o on 1,400 random tetrahedra of seven kinds (thin, almost flat, almost regular, and others);
- tests 13 inequalities of the main case on 30,000 random figures, and the second point X for about 6,000 positions on real tetrahedra;
- plants nine errors, for example 0.86 in place of √3/2, or the midpoint of an edge that is not a longest one. They have to be noticed.

If something is wrong, the script stops with the line `CHECKS FAILED` and a non-zero exit code. **These are tests, not a proof.**

## Credit and prior work

- **The problem, and the starting point of the proof:** J. Itoh, J. Rouyer and C. Vîlcu, *Some inequalities for tetrahedra*, Beitr. Algebra Geom. 62 (2021), 705–715, [doi:10.1007/s13366-020-00549-w](https://doi.org/10.1007/s13366-020-00549-w), [arXiv:1906.11965](https://arxiv.org/abs/1906.11965). They prove that the diameter is at most 2/√3 times the longest edge (Theorem 1), and that the radius is at most the longest edge (Theorem 2). Their proof of Theorem 2 already uses the midpoint of a longest edge. We have read the arXiv version, not the journal version.
- **The values for the regular tetrahedron:** J. Rouyer, *Antipodes sur un tétraèdre régulier*, J. Geom. 77 (2003), 152–170. Not read; quoted from the paper above.
- **The comparison of a corner on a convex surface with a corner in the plane:** A. D. Alexandrov.
- **Later works that cite the source:** J. O'Rourke and C. Vîlcu, *Reshaping Convex Polyhedra*, [arXiv:2107.03153](https://arxiv.org/abs/2107.03153). We searched its text for diameters, radii and tetrahedra. It cites the source for another fact and does not treat the question. The later book with the same title (Springer, 2024), [doi:10.1007/978-3-031-47511-5](https://doi.org/10.1007/978-3-031-47511-5), was not read.

**What the searches found.** On 24 December 2026 we searched DataCite, zbMATH, OpenCitations and public lists of recent proofs made with AI, and we made one extended web search. We found no solution of the problem in these places. GitHub, Crossref and Google Scholar were not searched. If you know of earlier work, please open an issue.

## Status

- **The proof was found by one AI session.** It had numerical experience from an earlier session, which had settled tetrahedra with equal opposite edges.
- **The notes were refereed by another AI session** (also a Claude model) on 24 December 2026. It proved every step again and found no gap. It asked for corrections of the wording, which are included. With its own programs it tested about one million positions on random tetrahedra.
- **When the paper was written,** a third AI session proved every statement again. It added a short proof for the regular tetrahedron and the remark on equality for the midpoint, and it shortened one case in the discussion of equality.
- **The text of the paper was refereed by a fourth AI session** (also a Claude model) on 24 December 2026, these added parts first. It proved every step by hand again, ran the programs and planted ten more errors in them. It found no wrong statement. One of the planted errors, a distance program that forgets to test whether a straight way really stays on the unfolded faces, was not noticed. A test that notices it is added; the program itself was right. A few short steps that were missing are added too, and some labels in a picture are moved.
- **Not done:** a formal proof (Lean).
- No peer review, no human expert.

## Use of AI

The proof, the programs, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite J. Itoh, J. Rouyer and C. Vîlcu for the problem.

This work is at [github.com/12fn/open-math-progress](https://github.com/12fn/open-math-progress/tree/main/papers/tetrahedron-diameter-radius).

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
