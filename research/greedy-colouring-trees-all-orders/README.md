# Colouring a tree in random order: up to a constant, the path is the smallest

**In short.** Colour the vertices of a tree in random order, always with the smallest free colour. M. Krivelevich, T. Mészáros, P. Michaeli and C. Shikhelman (2020) asked whether the path has, among all trees with the same number of vertices, the smallest expected number of vertices with the first two colours. Taken literally, the answer is no: from six vertices on, some tree has a slightly smaller number ([sister page](../greedy-colouring-trees/README.md)). **But the path is almost the smallest, for every number of vertices.** No tree is below it by more than 0.0604 of a vertex.

- **The bound.** In every tree with n ≥ 2 vertices, the expected number of vertices with the first two colours is at least (1 − e⁻²)n + 6e⁻² − 13/24 = 0.86466…·n + 0.27034….
- **It is sharp once.** Equality holds for exactly one tree: a centre with three legs of 1, 2 and 2 vertices.
- **In the long run.** The smallest share of vertices with the first two colours, over all trees with n vertices, tends to 1 − e⁻² = 86.466 %. This is the value for long paths.

![For all trees with 2 to 13 vertices: the expected number of vertices with the first two colours, minus 0.86466 times the number of vertices. All points are on or above the line 0.27035. Only the tree with legs 1, 2, 2 is on the line. The path is close to 0.33.](picture.svg)

The point for two vertices lies 0.0003 above the line. Trees with a value above 0.62 are not drawn.

> **Status (24 December 2026):** proved, with a computer for one part ([PROOF.md](PROOF.md)). Found by AI sessions. Two further AI sessions refereed it. One proved the part by hand again. It found one sign error in the first program (repaired, without effect on the result) and wrong constants in two estimates (corrected). The other wrote an independent rigorous program that confirms the whole computed part. When this page was written, one estimate in that program turned out to be slightly too small and was made stricter. The author of the program confirmed this, checked the copy on this page line by line and added three missing tests. Everything was run again. The first referee session then compared this page with the proof that it had checked. It found no error in the proof, and added the comparison with the path. No human expert has checked the proof. There is no Lean proof. We found no earlier answer in the places searched, see [prior work](#prior-work).

## The rule

The vertices of a tree arrive one after the other, in a uniformly random order. Each vertex looks at its neighbours that are already coloured. It takes the smallest of the colours 1, 2, 3, … that none of them has. We count the vertices that get colour 1 or 2, and we write E₂(T) for the expected number.

**Two examples.** In a star no vertex ever needs a third colour: a leaf has only one neighbour, and all leaves that come before the centre get colour 1. So all n vertices count, and no tree has a larger number. In the path a – b – c – d, the vertex b needs a third colour if a and c have the colours 1 and 2 before b arrives. This happens in 3 of the 24 orders, and the same is true for c. So E₂ = 4 − 6/24 = 3.75. The bound for n = 4 is 3.729.

**Why 1 − e⁻²?** In a long path, a vertex far from the ends needs the third colour with probability close to e⁻² = 0.1353. So about 86.466 % of the vertices have one of the first two colours. A vertex with many neighbours sees more colours, and perhaps some clever tree has a larger share of vertices with a third colour. But then the tree also has many leaves, and leaves never need a third colour. The theorem says that branching never pays, up to a constant.

## What was asked

**Michael Krivelevich, Tamás Mészáros, Peleg Michaeli and Clara Shikhelman**, *Greedy Maximal Independent Sets via Local Limits*, AofA 2020, LIPIcs 159, 20:1–20:19, [free PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol159-aofa2020/LIPIcs.AofA.2020.20/LIPIcs.AofA.2020.20.pdf). Section 7:

> "Non-asymptotic questions about the expected cardinality of the set of vertices in the second colour class might be also of interest. For example, is it true that the path has the smallest expected number of vertices in the first two colour classes among all trees of the same order?"

The question is about each fixed number n of vertices, and there the answer is no. The sister page has the proof, and more on the source and its later versions. It left open whether the advantage over the path stays bounded, and whether some trees have a smaller share per vertex than long paths. This page answers both: it stays bounded, and in the long run no trees have a smaller share.

## The answer

**Theorem.** For every tree T with n ≥ 2 vertices, E₂(T) ≥ (1 − e⁻²)n + 6e⁻² − 13/24. Equality holds only for the tree with n = 6 vertices that has a centre with legs of 1, 2 and 2 vertices.

There is no condition on the degrees. A single vertex is left out, because there E₂ = 1 is smaller than the bound.

**Compared with the path.** For the path with n vertices, E₂ is larger than the bound by 0.0556, 0.0603, 0.0592, 0.0594, … for n = 6, 7, 8, 9, …, and the limit is 0.05941. For n ≤ 5 the path has the smallest value. So no tree with n vertices is below the path by more than 0.0604. On the other side, take a long path and add two more legs of 2 vertices at each of its ends. For large n this tree is below the path by about 0.02300. Section 8 of [PROOF.md](PROOF.md) has both calculations.

**The idea of the proof.** Suppose that some tree is below the bound. Cut off a part at its lower end, and replace it by smaller parts, each with a certain weight. The weights are chosen so that the value of the tree, compared with the bound, is larger than the average value of the smaller trees. So one of the smaller trees is also below the bound. This goes on until a very simple tree is left, and there one can calculate. The difficulty is that the rest of the tree may have any size and any degrees, and the same weights must work for all of them. The rest acts mainly through two random times: when does colour 1 first appear next to the cut, and when colour 2? The influence of its deeper levels is small, and a system of differential inequalities bounds it for all trees at once.

## What is proved by hand, and what by computer

**By hand** (Sections 1 to 8 of [PROOF.md](PROOF.md)): how the rest acts on the cut-off part; the bounds for the deeper levels, for all degrees; why the replacements come to an end; the reduction to finitely many cases, also for vertices with very many children and for very long legs.

**By computer** (Section 9): that 22 explicit functions satisfy the differential inequalities; that 8176 + 660 replacement rules work for every rest; and that the rules cover all cases, among them a list of 189,279 forms of the cut-off part.

**How the computer calculates.** The proof rests on the C++ programs in [rigorous/](rigorous/). They use interval arithmetic and polynomials with proved error bounds. So the rounding errors are included. Only the last additions of each margin are in ordinary double precision; a reserve of 10⁻⁹ covers them, and their true error is below 10⁻¹². The second referee session wrote them from the text of the proof and the data files, before it had seen the first program. The first program, [check.py](check.py), is a separate check of the same claims by another method. It works in double precision, with an error count that the program makes along the way.

## What is known and what is added

- **From the paper:** the question; the theorem that the path has the smallest expected *first* class; the method with random arrival times, which is also in older work that it cites; and the remark that this method gives the share of each colour in the limit, for sequences of graphs that converge locally.
- **The first class** is the subject of two papers by Xavier Cortés, of 12 December 2026 ([doi:10.5281/zenodo.25134953](https://doi.org/10.5281/zenodo.25134953)) and 21 December 2026 ([doi:10.5281/zenodo.25500371](https://doi.org/10.5281/zenodo.25500371)). The first one has a sharp lower bound for the first class and an answer to another statement of the source. Both treat one colour only (we read the abstracts and searched the texts for words). We claim nothing here about the first class.
- **Not found elsewhere:** the bound for the first two classes together, its case of equality, and the limit 1 − e⁻² for the smallest share.
- **Not answered:** which tree is the best for each n, and the best constant for large n. For large n the best tree is below the path by at least 0.0229 and at most 0.0595. For three colours the same statement is false: on a path three colours are always enough, as the authors of the question note.

## Prior work

**Layers.** There is a related model in physics and telecommunication. Particles arrive at the vertices in random order, and each one takes the lowest layer in which its place and the neighbouring places are free. H. G. Dehling and S. R. Fleurke studied it as the *sequential frequency assignment process* (2007; we know this paper only from later ones). There particles arrive at each vertex again and again, so one vertex can be in several layers. In our model each vertex comes once and gets one colour. The difference is visible on a long path. S. R. Fleurke and C. Külske (*A second-row parking paradox*, J. Stat. Phys. 136 (2009), 285–295, [arXiv:0811.3599](https://arxiv.org/abs/0811.3599)) have the shares 0.4323 and 0.4349 for the first two layers, the second one by a numerical solution. The first two colours have 0.4323 each. For the first colour this is the value (1 − e⁻²)/2 of P. J. Flory (1939). The same authors treated two layers on random trees, with another rule (*Multilayer parking with screening on a random tree*, J. Stat. Phys. 139 (2010), 417–431, [arXiv:0911.1065](https://arxiv.org/abs/0911.1065)). Neither paper has a bound for all trees. **The number of colours** is another question about the same rule. B. Bosek, G. Gutowski, M. Lasoń and J. Przybyło (*First-Fit Coloring of Forests in Random Arrival Model*, MFCS 2024, LIPIcs 306, 33:1–33:10, [arXiv:2404.17011](https://arxiv.org/abs/2404.17011)) showed that the rule uses on average at most (1 + o(1)) ln n / ln ln n colours on a forest with n vertices, and that this is best possible. Three papers of 2026 continue this work, mostly for other classes of graphs (arXiv 2608.29603, 2610.15468 and 2612.00702). We searched these four texts for words: they do not treat the sizes of the colour classes of trees.

**The search (24 December 2026).** We found no lower bound for the first two classes over all trees in these places:

- papers that cite the source: 7 records in OpenCitations and 8 in zbMATH, judged by titles and free reviews, and one extended web search (for the [sister page](../greedy-colouring-trees/README.md#prior-work)). A second extended web search asked for the bound itself: which tree has the smallest expected number of vertices in the first colour classes;
- the two papers of Xavier Cortés and two papers of John Fairfax-Ball on greedy independent sets (arXiv 2610.02276 and 2611.26675), full texts, searched for words;
- the two papers of Fleurke and Külske named above, full texts (the second one searched for words);
- by their abstracts: H. G. Dehling, S. R. Fleurke and C. Külske, *Parking on a random tree* (2008); S. Dhara, J. S. H. van Leeuwaarden and D. Mukherjee on random sequential adsorption on random graphs (2016); P. Parida and H. S. Dhillon on multilayer random sequential adsorption (2022); F. Frei and others, *Tree coloring: random order and predictions* (arXiv 2405.18151), which is about the number of colours;
- DataCite and zbMATH, by names and by words on greedy colouring, random order and random sequential adsorption; and public lists of recent proofs made with AI.

**Not read or not searched:** the paper of Dehling and Fleurke of 2007 (Proc. 12th WSEAS Internat. Conf. on Applied Mathematics, Cairo, 280–285); the journal version of the source; GitHub and Crossref. A title search in zbMATH, on "first-fit" together with "random", got no answer from the server.

## Checking

```sh
sh check.sh            # about a minute and a half: the rigorous programs (without two extra tests) and the picture
sh check.sh full       # about 13 minutes: also the extra tests, check.py, plants.py, verify2.py and test_rules.py
```

This needs g++ with C++17 and Python 3. The full run also needs numpy. Everything runs on one core. [check.out](check.out) is the output of a full run. The script builds the programs in a temporary folder and does not delete it.

- [rigorous/](rigorous/): the programs of the proof; `run_all.sh` starts them.
- [check.py](check.py): the second check. It begins with a self-test that compares its bounds with plain values. [plants.py](plants.py) puts 17 errors into copies of the program and the data, and all are found.
- [verify2.py](verify2.py), [test_rules.py](test_rules.py): tests with exact polynomials, not part of the proof.
- [certificate.json](certificate.json), [constants.json](constants.json), [thresholds.txt](thresholds.txt): the data; Section 9 of PROOF.md describes them.
- [picture.py](picture.py) draws the picture.

## Use of AI

The theorem, the proof, the programs, the picture, the referee reports and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Krivelevich, Mészáros, Michaeli and Shikhelman for the question.
