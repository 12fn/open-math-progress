# Covering a diamond-shaped body by smaller copies of itself

## In short

Take a square that stands on one corner, a **diamond**. Cover it completely by smaller diamonds that are not turned. With four of them, half the size is enough: put one into each corner. Do five, six, seven or eight allow a smaller size? No. Only with nine copies can the size go down, to one third.

The same body exists in every dimension. In space it is the **octahedron**, in dimension d it is called the *crosspolytope*. It has 2d corners. How small can the copies be if there are a few more than 2d of them?

- **A. Joós** showed that 2d copies must have at least (d−1)/d of the full size, and that one or two more copies do not help (for d ≥ 4). Joós conjectured that a third extra copy does not help either, and that with four extra copies the best size is (2d−3)/(2d−1).
- **Both conjectures are true.** The two formulas hold in every dimension from 3 on.
- **The first one follows at once from a theorem of C. Payan from 1992** on colourings of graphs. For the second one we give an elementary proof. It uses only parity, that is, the difference between even and odd.

![Left, a diamond covered by four diamonds of half the size, with black points at the four corners and white points at the centre and in the middle of the four sides. Right, an octahedron with black points at the six corners and white points in the middle of the eight faces; the white points are the corners of a cube](figure/covers.svg)

**Status.** Draft. The proofs are by hand and take about four pages. Both conjectures are also **proved in Lean 4** ([lean/](lean/README.md)), word for word as Google DeepMind states them. No peer review, no human expert. Details are [below](#status).

## Two examples by hand

Distances are measured along the axes only, as a taxi drives in a city with a square grid. The diamond consists of all points with distance at most 1 from the centre. A copy of size r cannot contain two points with a distance larger than 2r.

**The diamond.** Look at nine points: the four corners, the four middle points of the sides, such as (1/2, 1/2), and the centre. Any two of them have distance 1 or more. So a copy of less than half the size contains at most one of them, and one needs at least nine such copies. With four to eight copies, half the size is the best.

**The octahedron with nine copies.** Let the copies be smaller than 2/3.

1. Two corners have distance 2, so no copy contains two corners. Six copies are used up for the six corners.
2. The middle point of a face, such as (1/3, 1/3, 1/3), has distance 4/3 or more from every corner. So the six copies contain no such point.
3. The eight middle points are the corners of a cube. If two of them differ in two or three signs, their distance is 4/3 or 2. So one copy contains at most two of them, the ends of one edge of the cube.
4. The other three copies contain at most six of the eight middle points. Two are left over.

So nine copies need size 2/3, and six copies of this size are already enough.

In higher dimensions such counting is no longer enough, because one copy can contain many middle points. The conjectures become a question about colours, one colour for each extra copy.

## The result

Let γ(m) be the least size for m copies of the d-dimensional crosspolytope. For every d ≥ 3

| Number of copies | Least size | Example d = 3 | Example d = 6 | Known before |
|---|---|---|---|---|
| 2d, 2d+1, 2d+2 | (d−1)/d | 2/3 | 5/6 | Joós; Lyu, Chen and Wu; Lian and Zhang for d = 3 |
| **2d+3** | **(d−1)/d** | 2/3 | 5/6 | d = 3 (Lian and Zhang), d = 4, 5 (Joós) |
| **2d+4** | **(2d−3)/(2d−1)** | 3/5 | 9/11 | d = 3 (Lian and Zhang), d = 4 (Joós), "at most" for all d (Joós) |

For 2d+5 copies the size is still (2d−3)/(2d−1) if d is 3, 4 or 5. **Here this is computed, not proved**, see Section 5 of the paper. A second paper, in preparation, proves it for all d ≥ 3.

## How the proof works

1. **From copies to colours.** 2d copies are used up by the corners. The others must cover certain points on the surface. Give each of these points the number of a copy that contains it, as its colour. Points that are far apart get different colours. So three extra copies would give a colouring with three colours, and four extra copies one with four colours. We show that such colourings do not exist.
2. **Three colours.** The points are the corners p of a cube in dimension d. Compare the colours at p and at the opposite corner −p. Walk from p to −p along the edges. The comparison "smaller or larger" must be reversed at the end. We count modulo 2 how this happens along the way, and find that it cannot happen: 0 would be equal to 1.
3. **Four colours.** The same idea, one dimension higher. Now one has to count on the squares of the cube, and not only on its edges. Each corner now carries d points instead of one. These extra points are what makes the count work.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper. **Start here.** Section 2 has the step to colours, Section 3 the proof for three colours, Section 4 the proof for four |
| [lean/](lean/README.md) | The Lean proof of both conjectures, with a table of what it covers |
| [check/check.py](check/check.py) | Tests of every finite step of the proof and of the step to colours for d ≤ 6, each one also with a planted error |
| [check/run.sh](check/run.sh) | Runs the tests and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/five_colours.py](check/five_colours.py) | The computation for 2d+5 copies. It needs a SAT solver and is not a part of run.sh. Stored output: [check/logs/five_colours.log](check/logs/five_colours.log) |
| [figure/figure.py](figure/figure.py) | Draws the pictures |

## Check it yourself

```sh
sh check/run.sh        # a few seconds, should end with ALL CHECKS PASS
(cd paper && tectonic -X compile paper.tex)
SOLVER=/path/to/cadical python3 check/five_colours.py      # optional, less than a minute
```

The first line needs Python 3.9 or later and no packages. The tests use whole numbers only. They are not proofs, and the proofs in the paper do not depend on them.

## Credit and prior work

- **The conjectures and the upper bounds:** A. Joós, *Covering the crosspolytope with crosspolytopes*, Contrib. Discrete Math. 20 (2) (2025), 300–310, [arXiv:2305.00569](https://arxiv.org/abs/2305.00569), Conjectures 2 and 3, Theorems 2 and 5. The paper repeats the proof of the upper bounds.
- **The theorem behind the first conjecture:** C. Payan, *On the chromatic number of cube-like graphs*, Discrete Math. 103 (1992), 271–277. No cube-like graph has chromatic number 3. We know this theorem from secondary sources only. The short direct proof in our paper is there for completeness.
- **Dimension 3:** Y. Lian, Y. Zhang, [arXiv:2103.10004](https://arxiv.org/abs/2103.10004) (2021). Their values for up to 11 copies are right. For 12 and 13 copies they state 3/5, but twelve copies of size 4/7 are enough; the centres are in Section 1 of our paper.
- **Other numbers of copies:** Y. Lyu, F. Chen, S. Wu, *Homothetic covering of crosspolytopes*, Mathematics 13 (2025), 546, [doi:10.3390/math13040546](https://doi.org/10.3390/math13040546).
- **The idea of the proof** belongs to the bounds of Borsuk–Ulam type for colourings, which go back to L. Lovász (1978). See J. Matoušek and G. M. Ziegler (2004), and for quadrangulations of projective spaces D. A. Youngs (1996) and T. Kaiser and M. Stehlík (2015). We have not read these works. The theorem of Youngs also gives the first bound (Section 5 of the paper). We do not know whether one of them contains the second bound.
- **Lean:** Google DeepMind has formalised the paper of Joós in [formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023), folder `arxiv/2305.00569`. It states both conjectures as open.

**Related papers on other numbers of copies:** F. Xue, Y. Lian and Y. Zhang, [arXiv:2108.13277](https://arxiv.org/abs/2108.13277), and F. Chen, C. He and S. Wu, [arXiv:2606.01082](https://arxiv.org/abs/2606.01082). We looked through both. They give upper bounds, above all for 2ᵈ copies in high dimensions, and do not treat 2d+3 or 2d+4 copies. **Not read:** Y. Lian, Y. Xia, F. Xue and Y. Zhang, *On the covering functionals of simplices and cross-polytopes*, Results Math. 81 (2026), Paper 82, [doi:10.1007/s00025-026-02651-2](https://doi.org/10.1007/s00025-026-02651-2).

**What the searches found.** On 23 December 2026 DataCite, zbMATH Open and the web were searched, with few queries. No proof of the conjectures was found. On arXiv we looked at the titles of all papers in convex geometry whose abstract mentions the crosspolytope or octahedron and covering (10), or covering functionals and homothetic copies (22). Crossref could not be searched on that day, and we have no list of papers that cite Joós. We make no claim to be the first. If you know of earlier work, please open an issue.

## Status

- **A first proof** used topology and a small computation. A separate AI session refereed it, asked for small corrections, and found the elementary proof.
- **When the paper was written,** every step of the elementary proof was proved again from the start, with new programs. One wrong sentence was found, about the finite check for Lemma 3. The lemma was right, and now it has a proof by hand. Another session found the same mistake independently, and no other one.
- **The text of the paper,** with the proof of Lemma 3 by hand and the shorter proof for three colours, was then read line by line by a further AI session that had not worked on the proof. It found no error in the proofs. It found a test of the upper bound that tested too little; this is repaired.
- **Lean:** both conjectures are proved in Lean 4 with the three standard axioms ([lean/](lean/README.md)). The computation for 2d+5 copies is not in Lean.
- No peer review, no human expert.

## Use of AI

The proofs, the Lean proof, the programs, the refereeing, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Joós for the conjectures and the upper bounds, and Payan for the theorem behind the first conjecture.

## Licence

Code, Lean file, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
