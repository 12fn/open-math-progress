# Finite abelian groups that are not critical groups of non-separable maps

## In short

Every network (graph) has a finite abelian group with as many elements as the network has spanning trees. It is called **Jacobian**, critical group or sandpile group. C. Merino, I. Moffatt and S. Noble defined such a group for a **map**, a graph drawn on an oriented surface. (Non-orientable surfaces are not treated here.) They asked:

> Is every finite abelian group the critical group of a non-separable map?

*Non-separable* means that the map is not glued together from two smaller maps at one vertex. **We show that the answer is no.** These groups never occur:

- (ℤ/3)ʳ and (ℤ/5)ʳ for r ≥ 2;
- (ℤ/3)ʳ ⊕ ℤ/2 for r ≥ 3.

Many others do:

- ℤ/d ⊕ ℤ/d occurs exactly for d different from 3 and 5;
- every group whose last invariant factor is large compared with the others occurs, with an explicit bound;
- up to order 180 exactly seven groups are missing, all from the families above.

![Two chord diagrams. Left, three chords that all cross each other, with the group Z/2 + Z/2 and four quasi-trees. Right, three chords with two crossings, with the group Z/3 and three quasi-trees](figure/chords.svg)

**What is ours and what is not.** The statements on maps above are the results of this paper. For plane maps the cases (ℤ/3)ʳ and (ℤ/5)ʳ are contained in known work on graphs. **Some facts on graphs that we use or mention are not ours:**

- The last step for (ℤ/5)ʳ uses the list of the 2-connected graphs of exponent 5. It is contained in a classification announced by **Anass Nifa** (Zenodo, October 2026).
- The graphs with the group (ℤ/8)ʳ for every r, which show that a factor can be repeated without bound, are due to Nifa.
- Two more papers of Nifa are close in idea to the statement on large last factors.

We have read only the abstracts of these papers. The last step for (ℤ/3)ʳ ⊕ ℤ/2 uses a statement on graphs that they do not mention. Details are [below](#credit-and-prior-work).

**Status.** Draft, 13 pages. The groups that do not occur are excluded by hand; a computer is used only for some groups that *do* occur. Found and written by AI agents. Two other AI sessions refereed the text, one an earlier form and one the present arrangement. Both found no gap in the proofs. **No human expert has checked it.** The tools on graphs are also proved in [Lean 4](lean/README.md), the results on maps are not. Details are [below](#status).

## A small example

It is enough to look at maps with one vertex. Such a map is a circle with chords. In the left picture there are three chords, and any two of them cross. The group has three generators a, b, c and the relations

```text
 a + b + c = 0
-a + b + c = 0
-a - b + c = 0
```

So 2a = 2b = 0 and c = -a - b. The group is ℤ/2 ⊕ ℤ/2. No 2-connected graph has this group, but this map does, and it cannot be taken apart. This is the example that led to the question. The smallest group that is missing is ℤ/3 ⊕ ℤ/3.

**The idea of the proof.** The elements of the group are counted by *quasi-trees*. Choose one at random. If d kills the group, all probabilities for single edges are multiples of 1/d, and they bound the entries of a matrix of whole numbers. For d = 3, 5, 6 few matrices are left. In the end the map turns out to be a plane graph in disguise.

**The last step** is about graphs. K₅ has 125 spanning trees and the group (ℤ/5)³. It is the only 2-connected graph with a group (ℤ/5)ʳ, r ≥ 2. But K₅ cannot be drawn in the plane. This is why (ℤ/5)³ belongs to a graph, but not to a non-separable map. The list of graphs comes from counting currents: if d kills the group, then d units of current from one end of a link to the other give whole-number potentials, and exactly d units cross each level.

![The triangle and the complete graph K5, drawn by levels of an electric potential. Three units of current cross each level of the triangle, five units each level of K5](figure/levels.svg)

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 13 pages. **Start here.** Section 1: statements, example, earlier work. Sections 2 to 5: the groups that do not occur. Section 6: the tool on graphs. Section 7: groups that occur |
| [lean/](lean/README.md) | Section 6 in Lean 4, and the two counterexamples of Nifa. Nothing on maps |
| [check/run.sh](check/run.sh) | Runs all tests and compares with [check/logs/check.log](check/logs/check.log) |
| [check/check.py](check/check.py) | The tests, with planted errors |
| [check/families.py](check/families.py) | The polynomial identities for ℤ/d ⊕ ℤ/d (part of a proof) |
| [check/table/verify.py](check/table/verify.py) | Checks one diagram for each group of the table up to order 180 (part of a proof) |
| [check/table/orbits.cpp](check/table/orbits.cpp) | The search that found these diagrams; output in [check/logs/orbits180.log](check/logs/orbits180.log) |
| [check/more_graphs.py](check/more_graphs.py) | A longer enumeration of graphs; output in [check/logs/more_graphs.log](check/logs/more_graphs.log) |
| [critgroups.py](critgroups.py) | Shared functions |
| [figure/figure.py](figure/figure.py) | Draws the figures |

## Check it yourself

```sh
sh check/run.sh        # about ten seconds, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. The script tests, from the definitions: all chord diagrams with at most 7 chords, the matrix tools on random diagrams, K₅ and the matroid R₁₀, the groups that occur, the graphs with the group (ℤ/8)ʳ for r ≤ 6, all 2-connected graphs with few vertices, and the lemma on levels. Errors are planted and have to be noticed. If something is wrong, it stops with `CHECKS FAILED` and a non-zero exit code.

**The tests are not the proof.** The statements that a group or a graph does *not* occur are proved by hand in the paper.

The search for the table takes about 90 seconds and 2 GB:

```sh
g++ -O2 -std=c++17 -o orbits check/table/orbits.cpp && ./orbits 180
```

For Lean see [lean/README.md](lean/README.md).

## Credit and prior work

- **The question on maps:** C. Merino, I. Moffatt, S. Noble, *The critical group of a combinatorial map*, Combinatorial Theory 5(3) (2025), [arXiv:2308.13342](https://arxiv.org/abs/2308.13342), last sentence of Section 9 (p. 31 of version 2). The group of a map, the matrices and the basic theorems are theirs. Their paper already contains maps with the groups ℤ/3 ⊕ ℤ/6 and (ℤ/5)² ⊕ ℤ/10.
- **Graphs, the list for exponent 5 and the groups (ℤ/8)ʳ:** Anass Nifa, five papers on Zenodo, September and October 2026. **We have read only the abstracts.**
  - [22859833](https://doi.org/10.5281/zenodo.22859833): simple planar 2-connected graphs with the group (ℤ/8)ʳ for every r, and graphs Pₙ[2K₁] of exponent 8 for all n ≥ 3. They are counterexamples to a conjecture of Gaudet, Jensen, Ranganathan, Wawrykow and Weisman and to one of M. Baker and F. Shokrieh.
  - [23548043](https://doi.org/10.5281/zenodo.23548043): "Connected regular matroids of Jacobian exponent at most five are classified." This contains the lists of graphs for the exponents 4 and 5 in Section 6 of our paper. We give a short proof because we have not seen the proof there.
  - [23622186](https://doi.org/10.5281/zenodo.23622186): the simple 2-connected graphs of exponent at most b are finitely many exactly for b ≤ 7, with eleven graphs for b = 7; bounds for 3-connected planar graphs.
  - [22865118](https://doi.org/10.5281/zenodo.22865118) and [23224615](https://doi.org/10.5281/zenodo.23224615): every finite abelian group with a pairing becomes the group of a planar graph if one adds a cyclic group of prime order ℓ, for infinitely many primes ℓ. So it was known that for given other factors infinitely many last factors occur. This overlaps in idea with our theorem on a large last factor. The difference: Nifa prescribes the pairing too; we ignore the pairing and get *every* sufficiently large last factor, with an explicit bound.
- **The case (ℤ/3)ᵏ for graphs, and the bound on degrees:** L. Gaudet, D. Jensen, D. Ranganathan, N. Wawrykow, T. Weisman, *Realization of groups with pairing as Jacobians of finite graphs*, [arXiv:1410.5144](https://arxiv.org/abs/1410.5144), Lemma 29.
- **Exponents 2 and 3 for graphs:** H. Lheem, D. Li, C. J. Quines, J. Zhang, *Exponents of Jacobians of graphs and regular matroids*, [arXiv:1910.06442](https://arxiv.org/abs/1910.06442).
- **Integer potentials between the ends of an edge:** D. Brandfonbrener, P. Devlin, N. Friedenberg, Y. Ke, S. Marcus, H. Reichard, E. Sciamma, [arXiv:1708.03069](https://arxiv.org/abs/1708.03069).
- **The general setting for the matrices:** M. Baker, C. Ding, D. Kim, *The Jacobian of a regular orthogonal matroid…*, [arXiv:2501.08796](https://arxiv.org/abs/2501.08796).

**What the searches found.** On 23 and 24 December 2026 the web, DataCite and zbMATH were searched with few queries; zbMATH did not answer all of them, and arXiv was not searched directly. We found no earlier answer to the question on maps in the places searched. The search was not complete; at first it missed the papers of Nifa. If you know of an earlier answer, please open an issue.

**What stays open:** whether (ℤ/7)³, (ℤ/5)³ ⊕ ℤ/10 and (ℤ/5)³ ⊕ ℤ/15 occur (a search did not find them), and whether the three families above contain all missing groups of maps.

## Status

- **First referee session:** an AI session read an earlier form of the text, with the results on graphs in the centre. It proved every step again from the text alone and found no gap in the proofs. It had its own programs.
- **Changed since then:** the arrangement, the introduction, the comparison with the work of Nifa, and the paragraph on (ℤ/8)ʳ. The proofs were kept, up to a few words and the numbering. A corollary on regular matroids and remarks on conjectures about graphs were left out.
- **Second referee session:** another AI session read the present arrangement, with every proof from beginning to end, and found no gap. It compared the credits to Nifa with the five abstracts. Its corrections have been made; nobody has refereed the text after them.
- **Lean:** the tools on graphs (Section 6) are checked by Lean. Theorems 1 to 4 are not.
- **All sessions used Claude models,** so their readings are not fully independent. No peer review, no human expert.

## Use of AI

The proofs, the programs, the search for prior work and the writing were done by AI agents (Claude models, Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Merino, Moffatt and Noble for the group of a map and the question, and Nifa for the results on graphs.

## Licence

Code, Lean files, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
