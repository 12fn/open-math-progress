# When are the points closer to a than to 0 closed under addition?

## In short

Mark a starting point 0 and a second point a. Colour every point that is **closer to a than to 0**. Now take two coloured points x and y and add them like arrows: first go to x, then make the step y from there. Is the point x + y coloured again?

- With the usual distance: **yes, always.** The coloured points fill one side of a straight line or of a flat plane.
- With other ways to measure distance, the border can be curved. An example is the *taxi distance*, where one may only move parallel to the axes. In a flat plane the answer is still yes, for every such distance (a *norm*). G. Zbăganu proved this in 2022.
- In space, with three or more dimensions, the answer can be no. Zbăganu asked whether the usual kind of distance is the only one for which it is yes, when the points on the border are coloured too. **We prove that this is so, with or without the border:** if the answer is yes for every point a, then the distance is the usual one, up to a linear change of coordinates. In the language of mathematics, the norm comes from an inner product.

The paper of Zbăganu ends with three open problems. All three statements turn out to be true. One half of the second problem, the plane, is already in that paper.

![Two pictures. Left, the usual distance: the grey region of the points closer to a is a half-plane. Right, the norm with fourth powers: the border is curved, and the region has a dent. In both pictures x and y lie on the border, and x + y lies inside the grey region](figure/bisector.svg)

**Status.** Draft. All theorems of the paper are **proved in Lean 4** ([lean/](lean/)). Separate AI sessions refereed the notes, an earlier version of the paper and the present version with its new, shorter proof of the main theorem. No peer review, no human expert. Details are [below](#status).

## An example by hand

Take a = (1, 1, 1) in space. The *taxi norm* of a point is the sum of its coordinates without signs, and the *maximum norm* is the largest of them.

| Norm | Point v | Distance to 0 | v − a | Distance to a | Closer to |
|---|---|---|---|---|---|
| taxi | x = (−4, 1, 1) | 6 | (−5, 0, 0) | 5 | a |
| taxi | y = (1, −4, 1) | 6 | (0, −5, 0) | 5 | a |
| taxi | x + y = (−3, −3, 2) | 8 | (−4, −4, 1) | 9 | **0** |
| maximum | x = (−2, −2, 4) | 4 | (−3, −3, 3) | 3 | a |
| maximum | y = (−2, 4, −2) | 4 | (−3, 3, −3) | 3 | a |
| maximum | x + y = (−4, 2, 2) | 4 | (−5, 1, 1) | 5 | **0** |

So for these two norms the sum of two points closer to a can be closer to 0. Zbăganu's paper has examples of the same kind for all ℓₚ norms with p ≠ 2.

## The result

Let X be a real normed space. For a ≠ 0 let L be the set of points closer to a than to 0, let M be the set of points with equal distances, and S = L ∪ M. Zbăganu's properties are, each for all a ≠ 0:

- **(M°)** L + L ⊆ L
- **(M)** S + S ⊆ S
- **(A)** if x, y are in S and x + y is not in L, then x, y and x + y are in M
- **(B)** if x, y are in S and x + y is not in L, then x + y is in M
- **(C)** if x, y are in S, then x + y is not in M

| Dimension | (M°) holds | (A), (B), (C), (M) hold |
|---|---|---|
| 1 | always | always |
| 2 | always (Zbăganu) | exactly for strictly convex norms (Zbăganu) |
| 3 or more | **only for inner products** | **only for inner products** |

A norm is *strictly convex* if its unit sphere contains no straight segment. The properties (A), (B), (C) and (M) are equivalent in every real normed space, and it is enough to ask M + M ⊆ S.

## How the proof works

Let the sets L be closed under addition, in dimension 3 or more. Say that the norm *grows* from x in the direction c if every step from x in this direction makes the norm larger.

1. **Growth adds up.** If the norm grows from x and from y in the direction c, then it also grows from x + y. This follows in a few lines from L + L ⊆ L.
2. **The unit ball has no flat pieces.** Suppose there is one, and look at a slice of it by a plane. Take the two points p and q of the slice that are farthest apart, and the direction across the line pq. The norm grows from p and from q in this direction, so it grows from p + q. This leaves no room beside the line, so the slice is only a segment. Then growth from p and from −q, in a slanted direction, gives a contradiction.
3. **Orthogonal vectors add up.** Call x orthogonal to a if no step in the direction a or −a makes x shorter. By step 1, if x and y are orthogonal to a, then so is x + y.
4. **There is a mirror in every direction w.** The vectors to which w is orthogonal contain a plane or a larger subspace E, on which a suitable linear function is 0. By step 3 the slices of the unit ball parallel to E have a common centre on the line of w. So the map that turns w into −w and leaves E fixed does not change the norm. Here dimension 3 is needed: in E one must be able to walk from p to −p without meeting 0.
5. **Two unit vectors u and v can be exchanged.** The mirror of u + v, followed by a change of sign, maps u to v and v to u and does not change the norm. This makes the mirrors symmetric, and a symmetric family of mirrors is an inner product, which can be written down directly.

Only standard facts are used: the theorem of Hahn and Banach, and one-sided derivatives of convex functions. Steps 4 and 5 prove a known theorem of R. C. James (1947). There is also a classical way: all points that become shorter by a small step in the direction −a form a cone, a plane fits between this cone and its mirror image, and then a theorem of S. Kakutani (1939) finishes the proof. The paper describes it in a remark.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 7 pages. **Start here.** Section 2 has the main proof, Section 3 the equivalence of the properties, Section 4 what was known |
| [lean/BisectorSemigroup.lean](lean/BisectorSemigroup.lean) | The Lean proof of all theorems. [lean/README.md](lean/README.md) explains the statements and lists the Lean name of each step |
| [check/check.py](check/check.py) | Exact tests: the examples, the plane case, and single steps of the proof. Each test also runs with a planted error |
| [check/logs/check.log](check/logs/check.log) | Stored output |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh                               # about 10 seconds, should end with ALL CHECKS PASS
FC=/path/to/lean/project sh lean/check.sh     # about 15 seconds, should end with LEAN CHECK PASSED
(cd paper && tectonic -X compile paper.tex)
```

The first line needs Python 3.9 or later and no packages. The tests use whole numbers and fractions only. They are not proofs, and the proofs in the paper do not depend on them. The second line needs a Lean 4.33.1 project with a built Mathlib and about 7 GB of memory, see [lean/README.md](lean/README.md).

## Credit and prior work

- **The questions and the plane case:** G. Zbăganu, *On the Semi-Group Property of the Perpendicular Bisector in a Normed Space*, Axioms 11 (2022), 125, [doi:10.3390/axioms11030125](https://doi.org/10.3390/axioms11030125). The equivalence of (M) and (C) in the plane follows from Theorems 1 and 2 there. The proof of an auxiliary lemma, Lemma 3(ii), leaves out one simple case that is used later. The theorems are right, and the short proof in our paper covers this case.
- **The classical theorems behind the main result:** R. C. James (1947) and S. Kakutani (1939). The main result is a short corollary of the theorem of Kakutani and, for strictly convex norms, also of the theorem of James. We do not claim that any step of our proof is new. That many reflections force an inner product is a classical theme; the paper names work of Skorik and Zaidenberg (1997) and of Becerra Guerrero and Rodríguez Palacios (2000).
- **H. Mann (1935):** a finite-dimensional normed space is Euclidean if all the sets L are convex, as the theorem is quoted in the literature. In dimension 3 or more this follows from our theorem. The other direction does not follow in a formal way: in the plane L + L ⊆ L holds for every norm.
- **The origin of property (A):** a question of Gy. Maksa and P. Volkmann (2000) on functions from a group to a normed space. We do not answer it in dimension 3 or more.

- **Another characterisation by bisectors, for planes:** J. Cabello Sánchez and A. Gordillo-Merino, *A characterisation of Euclidean normed planes via bisectors*, Bull. Aust. Math. Soc. 99 (2019), 121–129, [arXiv:2402.05769](https://arxiv.org/abs/2402.05769). We read the introduction and the main statement. It is about two bisectors B(−x, x) and B(−λx, λx) with a common point, a different condition from ours.

**What we have not read:**

- S. Rădulescu, M. Rădulescu, *On the Maksa–Volkmann conjecture*, talk at the 7th Congress of Romanian Mathematicians, Brașov 2011. It treated property (A). **We found no text of it.** A result there could contain a part of ours. Of a later paper by the same authors (Carpathian J. Math. 30 (2014), 253–256) we read only the abstract, which does not mention property (A)
- P. Guijarro, M. S. Tomás, *Perpendicular bisectors and orthogonality*, Arch. Math. 69 (1997), 491–496
- the papers of James, Kakutani, Mann, M. M. Day (1947), F. A. Ficken (1944), A. Skorik and M. Zaidenberg (1997), and J. Becerra Guerrero and A. Rodríguez Palacios (2000), which we know only through quotations, summaries and reviews
- D. Amir, *Characterizations of Inner Product Spaces*, 1986
- P. M. Gruber, *Über kennzeichnende Eigenschaften von euklidischen Räumen und Ellipsoiden* I–III, 1974
- H. Martini, K. J. Swanepoel, G. Weiß, *The geometry of Minkowski spaces – a survey*, 2001, and Part II, 2004
- Á. G. Horváth, *On bisectors in Minkowski normed spaces*, 2000

Any of them could contain the main theorem or something close to it. We make no claim to be the first.

**What the searches found.** On 23 December 2026 zbMATH, DataCite and the web were searched, with few queries. No solution of the three problems was found. Crossref and arXiv could not be searched on that day, and we have no list of papers that cite Zbăganu's. If you know of earlier work, please open an issue.

## Status

- **In Lean:** both theorems of the paper, the three problems and the example by hand. Lean checks the proofs. It does not check that the English text says the same, or that the result is new.
- **Refereed twice, before the proof was replaced.** One separate AI session refereed the notes, another one then read the whole paper line by line. They found no wrong step and corrected claims, credit and references. The proof of the equivalence (Section 3) is still the one that they read, with small additions.
- **New since then:** the proof of the main theorem (Section 2). The older proof was longer and used the fundamental theorem of projective geometry. The new one was found together with the Lean file. Another session read it line by line against the Lean file, shortened one step, and wrote the text of Section 2.
- **Refereed again with the new proof.** One more separate AI session read the whole revised paper and went through every step of Section 2 independently of Lean. It found no wrong step and corrected some remarks and credits. The changes made after this reading have not been read again.
- No peer review, and no human expert has checked this work.

## Use of AI

The proofs, the Lean file, the programs, the refereeing, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Zbăganu's paper for the questions and for the plane case.

## Licence

Code, Lean files, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
