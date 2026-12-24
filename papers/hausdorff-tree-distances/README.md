# Hausdorff distances between partially resolved trees are NP-hard

## In short

Biologists draw the history of species as a tree. Often the data do not decide every branching, and then a node has more than two children. Such a tree is **partially resolved**. It stands for all the fully resolved trees that one gets by deciding the open branchings in some way, its **full refinements**.

How far apart are two such trees? For two fully resolved trees one can count the groups of three species on which they disagree. This is the **triplet distance**. For two partially resolved trees one can compare the two *sets* of refinements. The **Hausdorff distance** is the largest distance from a refinement of one tree to the closest refinement of the other, in both directions.

**A small example.** The tree A is fully resolved. In the tree B the top node has three children, so B has three full refinements.

![The tree A, the tree B, and the three full refinements of B with their distances 1, 3 and 3 from A](figure.svg)

Write ab|c if a and b are closer to each other than to c. Bold entries show where a refinement disagrees with A:

| tree | a, b, c | a, b, d | a, c, d | b, c, d | distance from A |
|---|---|---|---|---|---:|
| A | ab\|c | ab\|d | ac\|d | bc\|d | |
| B | ac\|b | open | ac\|d | open | |
| R1 | **ac\|b** | ab\|d | ac\|d | bc\|d | 1 |
| R2 | **ac\|b** | **ad\|b** | ac\|d | **cd\|b** | 3 |
| R3 | **ac\|b** | **bd\|a** | ac\|d | **bd\|c** | 3 |

The refinement nearest to A has distance 1, the farthest has distance 3. The Hausdorff distance of A and B is the larger number, 3.

With more species the number of refinements grows very fast. In 2011 Mukul Bansal, Jianrong Dong and David Fernández-Baca asked whether the Hausdorff distance can still be computed efficiently, that is, in polynomial time. They suspected that it cannot, in the precise sense of **NP-hardness**. **We prove that they were right,** for the triplet distance and for the quartet distance, its counterpart for trees without a root. If P ≠ NP, no algorithm computes these distances in polynomial time for all pairs of trees.

- **This is a statement about the worst case.** It does not say that trees from real data are difficult. The trees in the proof are large and artificial.
- **A part was known in another form.** Finding the *nearest* refinement is hard by a theorem of Manuel Lafond and Celine Scornavacca from 2017 on consensus trees. The paper explains the translation. New, as far as we found, is the step from the nearest to the *farthest* refinement, which decides the Hausdorff distance.
- **Status:** hand proof. One AI referee checked the proof notes, and a second AI referee checked the text of the paper. Both used separate programs, and neither found an error in the proof. **Nothing is checked in Lean, nothing is peer reviewed, and no human expert has reviewed it.**

## What is proved

Let A be a fully resolved tree and let B have **exactly one unresolved node**. Then the Hausdorff distance of A and B is the distance from A to the farthest full refinement of B. For the triplet distance (rooted trees) and for the quartet distance (unrooted trees):

| Question | Complexity | Remark |
|---|---|---|
| Is the Hausdorff distance at least t? | NP-complete | answers the question of 2011 |
| Is the Hausdorff distance at most t? | coNP-complete | the complement |
| Is some full refinement of B at distance at most t from A? | NP-complete | for triplets a consequence of Lafond and Scornavacca, Theorem 11; for quartets with step 4 below |

For **two arbitrary trees**, "at least t" is NP-hard and "at most t" is coNP-hard. The question "at least t" lies in the class $`\Sigma_2^p`$. We do not know whether it is complete for this class.

## Why it is true

**1. Many trees in one pair.** Take k fully resolved trees $`R_1,\dots,R_k`$ with the same n labels. Group the leaves in two ways: by tree, which gives A, and by label, which gives B. The refinements of B correspond to the trees M on the n labels, and

```math
d(A,B_M)=\frac{(k^3-k)(n^3-n)}{9}+\sum_{i=1}^{k}d(R_i,M) .
```

So the nearest refinement of B is the consensus tree (median tree) of $`R_1,\dots,R_k`$. This is where the theorem of 2017 applies.

**2. From nearest to farthest.** Let the number of labels be p + 1 with a prime p. A classical group of $`p^3-p`$ permutations moves every ordered triple of labels to every other one exactly once. Apply all of them to a tree R. In the resulting list each triplet appears in all three forms equally often, so *every* tree M has the same total distance from the list. Take R itself out of the list. Then the total distance of the rest is a constant *minus* d(R, M), and nearest becomes farthest.

**3. A direct proof.** The published proof of the theorem of 2017 is a sketch. The paper therefore starts from a classical NP-complete problem, Feedback Arc Set: order the points of a network of arrows such that as few arrows as possible point backwards. For each arrow one changes a single triplet in the balanced list. If there are m arrows and at least b must point backwards, then the farthest refinement has distance C + m − 2b and the nearest C − m + 2b, with an explicit number C.

**4. Quartets.** Attach the same very large tree with s leaves to both roots. The quartet distance is then s times the triplet distance, plus an error that is smaller than s.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 8 pages. **Start here.** Sections 2 to 5 are the complete proof |
| [check/example.py](check/example.py), [check/figure.py](check/figure.py) | The example above, computed from the definition, and the picture |
| [check/grouped.py](check/grouped.py) | The formula in step 1, on actual trees with all refinements |
| [check/balance.py](check/balance.py) | The group, the balanced list, the scores of digraphs, and the step from nearest to farthest |
| [check/reduction.py](check/reduction.py) | The whole construction for all 64 digraphs on three points: 96 leaves, 142,880 triplets, 15 refinements |
| [check/quartets.py](check/quartets.py) | Step 4 for small trees, quartet by quartet |
| [check/large.py](check/large.py) | The construction for six digraphs on five points: 720 leaves, 61,949,040 triplets, 945 refinements. The tree A is built, and the refinements of B are compared with it by label classes |
| [check/trees.py](check/trees.py) | The common functions |
| [check/referee/](check/referee/) | The first AI referee's own programs. Only paths, the printed lines and comments were changed. `quartets_check.py` also counts all quartets for 96 old and 5 new leaves |
| [check/run.sh](check/run.sh) | Runs the programs and compares the output with the `.log` files |

## Check it yourself

```sh
sh check/run.sh         # a few seconds on one core, should end with ALL CHECKS PASS
sh check/run.sh long    # also the large case and the referee's programs, about half a minute
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.10 or later. Only the long version needs a package, numpy.

**What the programs do not show.** The theorem rests on the proof alone. The programs test its steps in small cases. The quartet version of the smallest case would have 3,322,057 leaves and was not built.

## Credit and prior work

- **The definitions, the question and the suspicion of hardness:** M. S. Bansal, J. Dong and D. Fernández-Baca, "Comparing and aggregating partially resolved trees", Theoretical Computer Science 412 (2011), 6634–6652, [doi:10.1016/j.tcs.2011.08.027](https://doi.org/10.1016/j.tcs.2011.08.027), [arXiv:0906.5089](https://arxiv.org/abs/0906.5089). On page 29 of the [authors' manuscript](https://compbio.engr.uconn.edu/wp-content/uploads/sites/2447/2018/05/BDF_PartiallyResolvedTrees_TCS.pdf) they write: "Another natural question is whether or not the Hausdorff triplet (quartet) distance between two partially-resolved trees can be computed in polynomial time."
- **Hardness of the consensus tree, and with it of the nearest refinement:** M. Lafond and C. Scornavacca, "On the weighted quartet consensus problem", [CPM 2017](https://doi.org/10.4230/LIPIcs.CPM.2017.28), Theorem 11 for triplets and Theorem 4 for quartets.
- **The same pattern for orders in place of trees:** F. J. Brandenburg, A. Gleißner and A. Hofmeier, "Comparing and aggregating partial orders with Kendall tau distances", [report MIP-1102](https://www.fim.uni-passau.de/fileadmin/dokumente/fakultaeten/fim/forschung/mip-berichte/MIP-1102.pdf), 2011. For a total order against a partial order the nearest version is NP-complete (Theorem 2), and "Hausdorff distance at most k" is coNP-complete (Theorem 3). They reverse the order to pass from nearest to farthest. Trees have no reversal, and the balanced list takes its place.
- **Reading an order from the path to a special leaf:** L. van Iersel, S. Kelk and M. Mnich, [arXiv:0712.2932](https://arxiv.org/abs/0712.2932), page 11. They refer to the thesis of D. Bryant (1997) and to B. Y. Wu (2004), [doi:10.1023/B:JOCO.0000021936.04215.68](https://doi.org/10.1023/B:JOCO.0000021936.04215.68). *We have not read these two works and cite them second-hand.*
- **Copying labels and balancing the copies:** J. Byrka, S. Guillemot and J. Jansson, "New results on optimizing rooted triplets consistency", [doi:10.1016/j.dam.2010.03.004](https://doi.org/10.1016/j.dam.2010.03.004), Theorem 5 of the conference version. Their balance is approximate, and their triplets need not come from one tree.
- **Related problems in species tree estimation:** M. Rabiee and S. Mirarab, [doi:10.1186/s12864-020-6607-z](https://doi.org/10.1186/s12864-020-6607-z), on trees that respect a constraint tree, and M. Rabiee, E. Sayyari and S. Mirarab, [doi:10.1016/j.ympev.2018.10.033](https://doi.org/10.1016/j.ympev.2018.10.033), on grouping individuals by species.

There is a [journal version](https://doi.org/10.1016/j.tcs.2018.10.005) of the paper of Lafond and Scornavacca. We have not read it. Of the works of Brandenburg, Gleißner and Hofmeier and of Byrka, Guillemot and Jansson we have read the report and the conference version, not the journal versions.

**What the searches found.** We searched on 22 December 2026, during the work and then in a separate audit by another AI session. We found no earlier proof that these Hausdorff distances are NP-hard.

**The searches have limits.** GitHub was covered only by a few targeted reads. Most citing works were screened by title only, and one citation index did not answer. Work that is not indexed, or that uses other terms, can be missed. If you know of earlier work, please open an issue.

## What is still open

- Is the general problem complete for $`\Sigma_2^p`$, or is it in NP?
- What happens if every node has few children, but many nodes are unresolved?
- What if B is completely unresolved? Then one looks for the fully resolved tree that is farthest from a given one.
- How well can the distances be approximated? The proof says nothing about this. Bansal, Dong and Fernández-Baca have an approximation under an extra condition.
- A Lean formalisation.

## Use of AI

GPT-6.3 Astra (OpenAI) produced the proof and the first programs. Claude models (Anthropic) did the refereeing, the prior-work audit and the writing.

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Bansal, Dong and Fernández-Baca for the definitions and the question, and Lafond and Scornavacca for the hardness of the consensus tree.

## Licence

Code, figure and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
