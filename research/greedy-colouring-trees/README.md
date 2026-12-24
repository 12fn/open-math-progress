# Colouring a tree in random order: does the path need the third colour most often?

**In short.** Colour the vertices of a tree in random order, always with the smallest free colour. M. Krivelevich, T. Mészáros, P. Michaeli and C. Shikhelman (2020) asked whether, among all trees with the same number of vertices, the path has the smallest expected number of vertices with the first two colours. **No.** For every n ≥ 6 some tree with n vertices has a smaller number.

- **Six vertices are enough.** Take a centre with three legs of 1, 2 and 2 vertices. It has 131/24 = 5.458 such vertices on average, and the path has 397/72 = 5.514.
- **The same idea works for larger trees.** The tree with legs of 1, 2 and n − 4 vertices is below the path for n = 6 and for every n ≥ 8. For n = 7 the tree with legs 2, 2, 2 is below the path.
- **The gain is small.** For the legs 1, 2, n − 4 the difference to the path tends to about −0.01023 vertices.

![Top: the path with six vertices and the tree with legs 1, 2, 2, with the number of orders in which each vertex needs a third colour: 350 in all for the path and 390 for the other tree. Bottom: the difference to the path for 5 to 16 vertices.](picture.svg)

> **Status (24 December 2026):** settled, the answer is no. Proved by hand for all n ≥ 6 ([PROOF.md](PROOF.md)). The theorem is also **proved in Lean 4** for all n ≥ 6 ([lean/](lean/)), so a computer has checked every step of a proof; the directing session compared the definitions in Lean with the question. The example with six vertices was found by one AI session, and the directing session confirmed it over all 720 orders with its own program. Another AI session found the proof for all n and wrote this page. A further AI session (also a Claude model) refereed the proof and this page on 24 December 2026. It proved every step again and found no wrong step. Its corrections are included, among them the calculations by hand for n = 5 and n = 7, which were missing. Its own programs agree with every number in the table below. No human expert has checked the proof. We found no earlier answer in the places searched, see [prior work](#prior-work).

## The rule, and an example by hand

The vertices of a tree arrive one after the other, in a uniformly random order. Each vertex looks at its neighbours that are already coloured. It takes the smallest of the colours 1, 2, 3, … that none of them has.

Take the path a – b – c – d. When does a vertex get colour 3? It needs one neighbour with colour 1 and one with colour 2. So it has two neighbours, and it is b or c.

Look at b. Its neighbour a has no other neighbour, so a gets colour 1 if it comes before b. Then c must have colour 2. For this, d must come before c. So b gets colour 3 exactly if a comes before b, d before c, and c before b. These are the orders

a d c b, d a c b, d c a b.

For example, in the order a, d, c, b the colours are a = 1, d = 1, c = 2, b = 3. In the same way, c gets colour 3 in three orders. So the path has a third colour in 6 of 24 orders, and on average 4 − 6/24 = 15/4 vertices have one of the first two colours.

The other tree with four vertices is the star. There no vertex ever needs a third colour, so all 4 vertices count. For four vertices the path is the smaller one.

**Why should the path be the smallest?** The first colour class is a set of vertices with no edge inside, and no further vertex can be added. The authors proved that the path makes this class as small as possible on average (their Theorem 1.4). The question is whether this stays true for the first two classes together.

**Where it fails.** With six vertices, count for each vertex the orders in which it needs a third colour. In the path these are 0, 71, 104, 104, 71, 0 of the 720 orders, together 350. In the tree with legs 1, 2, 2 the centre needs it in 174 orders, and the middle vertices of the two longer legs in 108 orders each, together 390. The centre has three neighbours. So it meets the colours 1 and 2 more often.

## What was asked

**Michael Krivelevich, Tamás Mészáros, Peleg Michaeli and Clara Shikhelman**, *Greedy Maximal Independent Sets via Local Limits*, 31st International Conference on Probabilistic, Combinatorial and Asymptotic Methods for the Analysis of Algorithms (AofA 2020), LIPIcs 159, 20:1–20:19, [free PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol159-aofa2020/LIPIcs.AofA.2020.20/LIPIcs.AofA.2020.20.pdf). Section 7:

> "Non-asymptotic questions about the expected cardinality of the set of vertices in the second colour class might be also of interest. For example, is it true that the path has the smallest expected number of vertices in the first two colour classes among all trees of the same order?"

Here "order" means the number of vertices. The authors add that the statement is false for the first three classes, because three colours are enough for the path.

The question is also in the last arXiv version ([1907.07216v6](https://arxiv.org/abs/1907.07216v6), 27 September 2023, Section 9). The journal version is in Random Structures & Algorithms 64 (2024), 986–1015, [doi:10.1002/rsa.21200](https://doi.org/10.1002/rsa.21200). We have not read the journal version itself.

## The answer

Write E₂(T) for the expected number of vertices with colour 1 or 2, P_n for the path with n vertices, and S(a, b, c) for the *spider*: a centre with legs of a, b and c vertices.

**Theorem.** Let D(n) = E₂(S(1, 2, n − 4)) − E₂(P_n). Then D(5) = 0, and for n ≥ 6

D(n) − D(n − 1) = (−1)ⁿ [ n⁴ + 2n³ − 5n² − 22n + 56 − 2(n² − 5n + 8) 2ⁿ ] / (8 · n!).

So D(6) = −1/18, D(7) = +9/560 and D(8) = −163/8064. D(n) is negative for n = 6 and for every n ≥ 8, and it tends to 81/(8e) − 5/e² − 367/120 = −0.0102304….
For n = 7, E₂(S(2, 2, 2)) − E₂(P_7) = −5/168.

**The idea of the proof.** Give each vertex a random arrival time between 0 and 1. If a vertex arrives at time t, the parts of the tree at its neighbours are independent. So the colour chances are polynomials in t, and they can be computed from the leaves inwards. Far from the changed end, the two trees look almost the same. The influence of the centre on a vertex at distance j is at most 1/j!. So the difference converges very fast. It is enough to look at n ≤ 10 and to bound the rest.

## The smallest value over all trees

We computed E₂ exactly for all trees with up to 16 vertices. The programs do not prove anything for larger n.

| n | trees | path | smallest value | difference | trees below the path | smallest for |
|---|---|---|---|---|---|---|
| 5 | 3 | 14/3 | 14/3 | 0 | 0 | the path and S(1, 1, 2) |
| 6 | 6 | 397/72 | 131/24 | −0.0556 | 1 | S(1, 2, 2) |
| 7 | 11 | 383/60 | 1779/280 | −0.0298 | 2 | S(2, 2, 2) |
| 8 | 23 | 2319/320 | 16117/2240 | −0.0518 | 3 | legs 1, 2, 2, 2 |
| 9 | 47 | 12265/1512 | 40763/5040 | −0.0239 | 4 | legs 2, 2, 2, 2 |
| 10 | 106 | 1809641/201600 | 180113/20160 | −0.0422 | 9 | comb |
| 11 | 235 | 1785563/181440 | 32626751/3326400 | −0.0326 | 10 | two forks |
| 12 | 551 | 33299101/3110400 | 14194531/1330560 | −0.0376 | 14 | comb |
| 13 | 1301 | 230926559/19958400 | 1997078513/172972800 | −0.0248 | 16 | see check.out |
| 14 | 3159 | 171583919/13798400 | 715103573/57657600 | −0.0325 | 29 | comb |
| 15 | 7741 | 207044141599/15567552000 | 137701906291/10378368000 | −0.0316 | 38 | see `check.py 15` |
| 16 | 19320 | 9878617483151/697426329600 | 205403927503/14529715200 | −0.0276 | 40 | comb |

For up to four vertices the path is the only tree with the smallest value. From n = 6 on, the best tree is unique in this table. A *comb* is a path with one leaf attached to each of its vertices. "Two forks" is the tree in which two centres, three steps apart, have two more legs each: 2, 2 and 1, 2.

**Does the gain grow with n?** No. The [second page](../greedy-colouring-trees-all-orders/README.md) proves, with a computer for one part, that no tree is below the path by more than 0.0604. The computations here had suggested it. For the path, E₂ per vertex tends to 1 − e⁻² = 0.8647. The comb loses its advantage: it is above the path at 28 vertices, and per vertex it tends to about 0.8671. A long path with two legs of length 2 at both ends stays about 0.0230 below the path. We also tried some 4,500 periodic trees with floating-point numbers. None was below 1 − e⁻² per vertex.

## What is known and what is added

- **From the paper:** the question, and the theorem that the path has the smallest expected *first* class. This theorem stands. The method with arrival times is also in the paper and in older work that it cites.
- **A second statement of the same section.** The authors also expected that the expected size of the first class can only grow under a certain change of the tree, called KC-transformation. This was answered by Xavier Cortés on 12 December 2026: it can also shrink, and the smallest examples have nine vertices ([doi:10.5281/zenodo.25134953](https://doi.org/10.5281/zenodo.25134953)). The same paper has a sharp lower bound for the first class. We claim nothing here about the first class.
- **Not found elsewhere:** the answer for the first two classes, the formula for D(n), and the table.
- **Not answered:** which tree is the best for each n. The [second page](../greedy-colouring-trees-all-orders/README.md) shows that the gain stays bounded, and that in the long run no trees have a value per vertex below 1 − e⁻².

This is a small answer to a side question of a paper with other main results.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- DataCite: records with the names of the authors, and records on random greedy sets on trees, greedy colouring, colour classes, KC-transformations and random sequential adsorption. We judged most hits by their titles;
- the two papers of Xavier Cortés on the first class (12 and 21 December 2026), searched for words about colours and further classes;
- two papers of John Fairfax-Ball (arXiv 2610.02276 and 2611.26675) on greedy independent sets, searched in the same way;
- OpenCitations: the seven papers listed as citing the journal version, by title. The conference version has no entries there;
- zbMATH: two searches in plain words, which gave mostly whole conference volumes;
- one extended web search for papers that cite the source;
- our own list of results, and public lists of recent proofs made with AI.

**Not searched:** GitHub and Crossref.

## Checking

```sh
sh check.sh             # about two seconds, needs Python 3.9
python3 check.py 16     # the table up to 16 vertices, about 12 seconds
lean Six.lean           # about three seconds, Lean 4.33.1 without libraries
```

[check.py](check.py) works with exact fractions. It compares the recursion with all orders for all 25 trees with up to 7 vertices. It compares the formula for D(n) with the recursion for n = 6, …, 30, and it checks the pieces of the proof and the final bounds. Then it goes through all trees with up to 14 vertices ([check.out](check.out)). At the end, six false statements must be recognised as false ("planted errors" in the output). [Six.lean](Six.lean) lets the Lean kernel count all 720 orders for both trees with six vertices: 3970 for the path, 3930 for the spider. The folder [lean/](lean/) has the proof for all n ≥ 6 in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only, together with the exact formula for D(n) − D(n − 1). The limit and the table of the best trees are not in Lean. The program for the periodic trees is not included. [picture.py](picture.py) draws the picture.

## Use of AI

The example, the proof, the programs, the picture, the search and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Krivelevich, Mészáros, Michaeli and Shikhelman for the question.
