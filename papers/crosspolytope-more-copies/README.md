# Covering the octahedron and its relatives with more, smaller copies

## In short

Take an **octahedron**. Cover it completely by smaller octahedra that are not turned. How small can they be?

It has six corners, and one smaller copy can contain only one of them. So six copies are needed at least. The least sizes, compared with the full octahedron, are:

| Copies | 6 to 9 | 10 and 11 | 12 | 13 | 14 |
|---|---|---|---|---|---|
| Size | 2/3 | 3/5 | **4/7** | **5/9** | 7/13 |

The values for 12 and 13 copies are proved here, by hand. The others were known.

**The weight trick.** Six of the copies are used up by the corners, and there are points that these six can never reach, wherever they stand. We give weights to some of these points, 120 in total, and show that a copy smaller than 4/7 catches at most 18 of this. So the other six copies catch at most 6 × 18 = 108 together, which is not enough.

The same question can be asked in every dimension d. The body is then called the *crosspolytope*; it has 2d corners. We show, for every d from 3 on:

- **2d+4 and 2d+5 copies need the same size, (2d−3)/(2d−1).** One more copy does not help.
- **2d+6 copies allow a smaller size.** We give the copies explicitly.
- **Later the size goes down slowly.** In high dimensions, seven more copies help at least as much as going down by one dimension.

![Two faces of the octahedron, each a triangle. On both of them three copies cover the corners. A small triangle in the middle is left. On the left one more copy covers it, on the right two copies share it](figure/facets.svg)

*Two faces of an octahedron, with all lengths times 7. The labels inside are the centres of the copies.*

**Status.** Draft. The values for 12 and 13 octahedra and the covers for 2d+6 copies are proved by hand. That 2d+5 copies do not help is **computer-assisted**: two finite statements were decided by a computer, and a short program checks the certificates. **The result for 2d+4, 2d+5 and 2d+6 copies and the values for 12 and 13 octahedra are also proved in Lean 4** ([lean/](lean/README.md)). AI sessions refereed the proofs and the text. No peer review, no human expert. Details are [below](#status).

## An example by hand: twelve copies

Distances are measured along the axes only, as a taxi drives in a city with a square grid. Multiply all lengths by 7. The octahedron consists of all points with distance at most 7 from the centre (0,0,0). The twelve copies have radius 4 and the centres

(±3,0,0), (0,±3,0), (0,0,±3), ±(1,2,2), ±(1,2,−2), ±(2,−1,0).

1. The corner (7,0,0) has distance 4 from (3,0,0), so it is covered. In the same way the first six copies cover everything near the corners.
2. The point (2,2,2) has distance 5 from (3,0,0) and also from (0,3,0) and (0,0,3). These copies miss it. But its distance from (1,2,2) is 1.
3. The point (2,−2,2) has distance 3 from (2,−1,0).
4. The point (1,−3,3) lies on the surface. Its distance from (0,−3,0) is 4, so one of the first six copies just reaches it.

The part that the first six copies miss lies in eight small tetrahedra, one for each choice of signs. It is enough to look at two of them, and one of these two is cut into two pieces. For each piece one copy contains all its corners. A copy has no dents, so it contains the whole piece. This is the whole proof that size 4/7 is enough (Section 3.2 of the paper). That no smaller size is enough follows from the weights.

## The result

Let γ(m) be the least size for m copies of the d-dimensional crosspolytope.

| Number of copies | Size | d = 3 | d = 4 | d = 5 | d = 6 | Source |
|---|---|---|---|---|---|---|
| 2d to 2d+3 | (d−1)/d | 2/3 | 3/4 | 4/5 | 5/6 | known, and the [companion paper](https://github.com/12fn/open-math-progress/tree/main/papers/covering-crosspolytope) |
| 2d+4 | (2d−3)/(2d−1) | 3/5 | 5/7 | 7/9 | 9/11 | Joós (upper bound), companion paper |
| **2d+5** | **(2d−3)/(2d−1)** | 3/5 | 5/7 | 7/9 | 9/11 | **here**, computer-assisted and in Lean; d = 3 was known |
| **2d+6** | **at most (4d−7)/(4d−3) for d ≥ 4** | **4/7** | at most 9/13 | at most 13/17 | at most 17/21 | **here** |
| **2d+7** | **at most (d−2)/(d−1) for d ≥ 7** | **5/9** | at most 9/13 | at most 35/46 | at most 45/56 | **here** |

For general k ≥ 1 the size for 2d+k copies is at least 1 − 1/(d−k) if d ≥ k+2, and at most 1 − 1/(d−q) with q = ⌊k/7⌋ if q ≥ 1 and d ≥ max(5q, q+6).

**The octahedron with more copies.**

| Copies | 14 | 15 | 16 | 17 | 18 |
|---|---|---|---|---|---|
| Size | 7/13 | at most 9/17 | at most 11/21 | at most 14/27 | 1/2 |
| Source | Lyu, Chen and Wu | here, cover checked by computer | here, cover checked by computer | here, cover checked by computer | here, by hand; easy and perhaps known |

For 14 copies the weight trick gives the known lower bound again, with a computer.

**Open questions.** Is (4d−7)/(4d−3) the exact value for 2d+6 copies and d ≥ 4? We do not know. The evidence is weak: a numerical search in dimensions 4 and 5 found nothing better. For d = 3 the formula is wrong: it gives 5/9, and twelve octahedra need 4/7. The exact values for 15, 16 and 17 octahedra are open too; they are at least 1/2.

## How the proof for 2d+5 copies works

1. **From copies to colours.** 2d copies are used up by the corners. The others must cover certain points on the surface. Give each of these points the number of a copy that contains it, as its colour. Points that are far apart get different colours. So five extra copies of a smaller size would give a colouring of a certain graph with five colours. We show that six colours are necessary.
2. **All dimensions at once.** The points belong to the corners of a cube. A colouring with five colours would give something like a map from a sphere of dimension 4 to a sphere of dimension 3 that sends opposite points to opposite points. Topology says that there is no such map (the theorem of Borsuk and Ulam). The paper works with an algebraic form of this statement.
3. **The computer.** To build the map we need to know two facts about faces of dimension 3 and 4 of the cube. They do not depend on d. A SAT solver has shown them.

For the other bounds there is a link to **covering codes**. For seven and more extra copies, the centres come from words in 0 and 1 such that every word is close to one of them. This links the question to coding theory.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper. **Start here.** Section 2 has the cover with 2d+6 copies, Section 3 dimension 3, Section 4 the lower bound for 2d+5 copies, Section 5 the bounds for more copies |
| [check/run.sh](check/run.sh) | Runs all tests and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/check.py](check/check.py) | The tests, each one also with a planted error |
| [check/formulas.py](check/formulas.py) | Writes the two finite statements, and the case d = 4, as formulas for a SAT solver |
| [check/lrat.py](check/lrat.py) | The small checker for the certificates |
| [check/cert/](check/cert) | The certificates in the LRAT format, compressed (4.5 MB): `face3` and `face4` for Lemma 13 (a) and (b), `h4` for d = 4 |
| [check/make_certificates.sh](check/make_certificates.sh), [check/trim.py](check/trim.py) | Make the certificates again. This needs a SAT solver and is not a part of run.sh |
| [lean/](lean/README.md) | The Lean proof, with a table of what it covers |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh        # less than a minute, should end with ALL CHECKS PASS
(cd paper && tectonic -X compile paper.tex)
mkdir work && SOLVER=/path/to/cadical sh check/make_certificates.sh work      # optional, half a minute
```

The first line needs Python 3.9 or later and no packages. It uses whole numbers and exact fractions only.

- **The certificates:** every step follows from earlier ones by a simple rule. You do not have to trust the SAT solver.
- **The formulas:** separate code compares them with the distances in the body and works out the meaning of every auxiliary variable.
- **The weights:** for 12, 13 and 14 octahedra the program finds the largest weight in one copy for all real centres. The space of centres is cut into cells, and one centre in each cell is enough.
- **The covers:** for d = 3 with 10 and with 12 to 18 copies and for d = 4 with 14 copies the check is exact. The body is cut into cells, and one point in each cell is enough. For 17 octahedra these are 2519316 cells. For larger d only random points are tested; there the proof is by hand.

## Credit and prior work

- **The question and the upper bound for 2d+4 copies:** A. Joós, *Covering the crosspolytope with crosspolytopes*, Contrib. Discrete Math. 20 (2) (2025), 300–310, [arXiv:2305.00569](https://arxiv.org/abs/2305.00569).
- **Fourteen octahedra:** Y. Lyu, F. Chen, S. Wu, *Homothetic covering of crosspolytopes*, Mathematics 13 (2025), 546, [doi:10.3390/math13040546](https://doi.org/10.3390/math13040546), show that the value is 7/13. Our program confirms that their fourteen copies cover the body.
- **Finitely many points are enough:** L. Liu, C. He, S. Wu, *Finite attainment and rationality of homothetic covering functionals*, Mathematics 14 (2026), 4364, [doi:10.3390/math14234364](https://doi.org/10.3390/math14234364), show that 100 points of the octahedron force the size 7/13 for fourteen copies. They use a search tree with weights at its ends. Our weight trick is in the same spirit.
- **The step to colours and the case of four colours:** the companion paper, [covering-crosspolytope](https://github.com/12fn/open-math-progress/tree/main/papers/covering-crosspolytope).
- **Covering codes:** G. D. Cohen, A. C. Lobstein, N. J. A. Sloane, *Further results on the covering radius of codes*, IEEE Trans. Inform. Theory 32 (1986), 680–694. We know the result that we use from a later paper of G. Kéri and P. R. J. Östergård (J. Integer Seq. 9 (2006), Article 06.4.7).

**Eleven to seventeen octahedra.** Y. Lian and Y. Zhang, [arXiv:2103.10004](https://arxiv.org/abs/2103.10004) (2021), found the values for 6 to 10 octahedra. Their Theorem 1.5 also states 3/5 for 11, 12 and 13 copies, and their Theorems 1.6 and 1.7 state 4/7 for 14 to 17 copies. For 11 copies this is right. For 12 and 13 copies smaller sizes are enough, 4/7 and 5/9; the twelve centres are in the example above. For 14 copies Lyu, Chen and Wu corrected the value to 7/13, so for 15 to 17 copies it is not larger than that. We do not use these values.

**Related papers on other numbers of copies.** F. Xue, Y. Lian and Y. Zhang, [arXiv:2108.13277](https://arxiv.org/abs/2108.13277), show that 2d²+2d+1 copies of size d/(d+2) are enough. For d ≥ 7 this is smaller than all our upper bounds for 2d+k copies above, but it needs more copies than our bounds for general k allow. For fewer copies their paper gives only the size d/(d+1), which is larger than (d−1)/d. Their other results on the crosspolytope, and those of F. Chen, C. He and S. Wu, [arXiv:2606.01082](https://arxiv.org/abs/2606.01082), are upper bounds for 2ᵈ copies. **Not read:** Y. Lian, Y. Xia, F. Xue and Y. Zhang, *On the covering functionals of simplices and cross-polytopes*, Results Math. 81 (2026), Paper 82, [doi:10.1007/s00025-026-02651-2](https://doi.org/10.1007/s00025-026-02651-2), and a paper of F. Chen, S. Gao, X. Li and S. Wu (Math. Inequal. Appl. 28 (2025), 99–119). They can overlap with our bounds for general k.

**Polytopes with few vertices.** X. Li, L. Meng and S. Wu, *Covering functionals of convex polytopes with few vertices*, Arch. Math. 119 (2022), 135–146, give upper bounds for coverings of the crosspolytope and of polytopes with few vertices. We read only the review.

**What the searches found.** On 23 December 2026 the web was searched, with few queries. For 12 and 13 octahedra DataCite, Zenodo and zbMATH Open were asked too, with one query each. On arXiv we looked at the titles of all papers in convex geometry whose abstract mentions the crosspolytope or octahedron and covering (10), or covering functionals and homothetic copies (22). Nothing was found beyond the papers named here. Crossref was not searched. We make no claim to be the first. If you know of earlier work, please open an issue.

## Status

- **Dimension 3** (Section 3 of the paper) was added later. Each step was proved again when it was written into the paper. Then a further AI session refereed the section and proved all steps again. With its own programs, which are not in this repository, it confirmed the covers with 12 to 18 copies and the largest weights for 12, 13 and 14 copies. It found no gap.
- **The other proofs** were refereed by a separate AI session with its own programs. It found one serious error: the first version claimed that fourteen octahedra are needed for a smaller size than 3/5. The session found that twelve are enough. A third session checked this cover exactly.
- **When the paper was written,** every step was proved again, and all programs were written anew.
- **The text** without Section 3 was refereed by another AI session. It proved all steps again and confirmed the two finite statements and the covers with twelve copies in dimension 3 and with fourteen in dimension 4 with its own programs. It found no gap and asked for small corrections, which have been made.
- **Lean:** the main theorem for every d ≥ 3, the bound for 2d+6 copies and the values for 12 and 13 octahedra are proved in Lean 4 with the three standard axioms ([lean/](lean/README.md)). The proof does not use the certificates of the SAT solver. The bounds for 2d+k copies and for 14 to 18 octahedra are not in Lean.
- No peer review, no human expert.

## Use of AI

The proofs, the programs, the refereeing, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Joós for the question and the upper bound for 2d+4 copies.

## Licence

Code, certificates, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
