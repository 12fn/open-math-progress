# Sharing alignment columns between two processor cores is NP-complete when repeated work is saved

**In plain English.** Biologists reconstruct family trees of species from an *alignment*: a table with one row of letters per species. To judge a tree, a program works through the table column by column, at every branching point of the tree. If two columns look the same in all rows below a branching point, the work there is done once and used twice. This trick is called *site repeats*. Large tables are shared between several processor cores. But a core only saves work on repeats among **its own** columns. So one wants to share out the columns in such a way that the busiest core has as little work as possible.

Baar and coauthors wrote in 2019 that they suspect this to be NP-hard, which means that no fast method can find the best division in all cases, unless P = NP. They had not found a proof. **We give one, already for two cores and an alignment with only two different letters**, and for every fixed number of cores. The proof is short and routine.

**An example you can check by hand.** This is the example of Baar and coauthors (their Figure 1): four species a, b, c, d and five columns. The tree joins a with b, then c with d, then both pairs.

| | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| a | G | G | C | C | G |
| b | A | A | G | G | A |
| c | C | T | C | G | T |
| d | G | C | A | G | C |

The work of a core is the number of *different* columns it sees at a–b, plus the same at c–d, plus the same for whole columns. Compare two ways to share the five columns:

| Core | at a–b | at c–d | whole columns | work |
|---|---|---|---|---:|
| 1, 2, 5 | GA → 1 | CG, TC → 2 | 2 | **5** |
| 3, 4 | CG → 1 | CA, GG → 2 | 2 | **5** |
| | | | | |
| 1, 3 | GA, CG → 2 | CG, CA → 2 | 2 | **6** |
| 2, 4, 5 | GA, CG → 2 | TC, GG → 2 | 2 | **6** |

Both ways give three columns to one core and two to the other, but the first is better. It is the best possible: a single core with all five columns has the work 2 + 4 + 4 = 10, and two cores together cannot have less than that.

**What this does and does not say:**

1. **The question is older than 2019.** Constantin Scholl's bachelor thesis (Karlsruhe, November 2015) already suspects hardness and calls it an open question.
2. **If the number of cores is part of the input, there is a proof in one paragraph,** from the problem 3-Partition ([PROOF.md, Section 6](PROOF.md#6-the-number-of-cores-in-the-input)). That is the version in the sources. **The point of this page is the fixed number of cores,** two for instance, where that proof gives nothing.
3. **With a fixed number of species (and a fixed set of letters) the problem is easy.** One merges equal columns, as programs do anyway, and then only a constant number of different columns is left. This is not new.
4. **The tables in the proof are artificial.** They have far more rows than columns, and very many identical rows. **So the result says nothing about how well the authors' heuristics work on real data.** It also says nothing about approximate solutions.
5. **The reduction is routine.** It starts from Minimum Bisection, a classical NP-complete problem. The one step that is special to this problem is to see that the tree does not get in the way.

> **Checking status (22 December 2026):** hand proof, tested by programs on small cases. **Nothing is checked in Lean.** One AI referee (Anthropic's Claude) read the notes on which this page is based and tested them with its own programs. It found no error in the mathematics and asked for a repair of one citation and for clearer wording. It also supplied the step from two cores to every fixed number. A second AI referee, also Claude, read this page and PROOF.md with all three theorems, and tested them with other programs for two, three and four cores. It found no error in the theorems and asked for small repairs, among them the size of the instance in the proof for point 2. All this is included here. The second referee also wrote the remark on trees without cherries in PROOF.md, Section 8. **That remark has not been refereed by anyone else. There has been no peer review, and no human expert has checked this page.**

> **Prior-work audit (22 December 2026):** a separate AI audit looked for earlier answers. **We found no earlier proof** for two cores or for a fixed number of cores. GitHub files were searched for the topic on the same day, with no hit. GitHub search does not cover everything, and recent or unindexed work may be missing.

## The source

Ivo Baar, Lukas Hübner, Peter Oettig, Adrian Zapletal, Sebastian Schlag, Alexandros Stamatakis and Benoit Morel, *Data Distribution for Phylogenetic Inference with Site Repeats via Judicious Hypergraph Partitioning*, IPDPSW 2019 ([DOI](https://doi.org/10.1109/IPDPSW.2019.00038)), preprint [bioRxiv 579318](https://www.biorxiv.org/content/10.1101/579318v1). Page numbers are those of the preprint. On p. 9 they write:

> While we suspect that the optimal phylogenetic data distribution problem under site repeats is NP-hard, we have thus far, not been able to devise a proof, mainly because of the unclear restrictions that the structure of the phylogenetic tree induces on any mapping.

The problem is stated on pp. 2 and 3: one alignment, one given tree, a number of cores, and the largest load is to be as small as possible. The load of a core is "directly proportional to the accumulated number of repeats classes over all inner nodes of the given phylogenetic tree" (p. 3).

**Earlier.** Constantin Scholl, *The divisible load balance problem with shared cost and its application to phylogenetic inference*, [bachelor thesis](https://cme.h-its.org/exelixis/pubs/bachelorConstantin.pdf), Karlsruhe, 9 November 2015. After recalling that the problem without repeats is NP-hard, the thesis says "we suspect that the current problem, that has one additional optimality condition, is NP-hard as well" (PDF p. 11), and in the conclusion (PDF p. 33):

> Whether the data distribution problem is NP-hard remains an open question.

The paper of the same title by Scholl, Kobert, Flouri and Stamatakis ([bioRxiv 035840](https://www.biorxiv.org/content/10.1101/035840v3), 2016) repeats both sentences (PDF pp. 2 and 10). There the alignment may have several parts, each with a start-up cost, and two quantities are to be made small "without being able to directly compare them" (PDF p. 4). With a single part, and the largest cost of a core as the goal, it is the problem of 2019.

**What stands.** Everything in these papers. They state a suspicion, and it is confirmed for the formal problem.

## The result

**Theorem 1.** Given an alignment with two letters, a rooted binary tree on its rows and a number T, it is NP-complete to decide whether the columns can be split between **two** cores so that each has a load of at most T.

**Theorem 2.** The same holds for every fixed number c ≥ 2 of cores.

The tree is given with the alignment. All columns in the proof are different, so merging equal columns does not help.

**How the proof works.** In Minimum Bisection the vertices of a graph are to be split into two equal halves with few edges between them. Take one column for each vertex.

* A few rows at the bottom of the tree carry the binary number of each column. Above them all columns differ, so every further node on the path to the root costs exactly the number of columns of the core. This makes unequal shares too expensive.
* For each edge hang a *cherry* on the path, that is, a pair of rows with its own small branching point. One row has the letter C at the two ends of the edge and A elsewhere, the other has only A. The cherry costs 1, and **1 more if the core holds an end of the edge** (for a core with at least three columns). An edge between the two halves is paid for by both cores, an edge inside a half by one only.
* Further cherries for single vertices balance the degrees, and everything is repeated many times to drown the cost of the first rows.

So for equal shares the load of a core is a constant plus a multiple of the number of edges between the halves, up to a small remainder. For more than two cores one adds a heavy clique for each further core. The proof is in [PROOF.md](PROOF.md), with a [gadget of 17 rows](PROOF.md#8-a-small-gadget-and-remarks) whose loads, 38 and 40, can be checked by hand.

## What is ours and what is not

**Not ours:**

- **The question and the model:** Scholl (2015); Scholl, Kobert, Flouri and Stamatakis (2016); Baar and coauthors (2019). The technique of site repeats is due to Kobert, Stamatakis and Flouri (Systematic Biology 2017, [DOI](https://doi.org/10.1093/sysbio/syw075); cited from Baar and coauthors, not read).
- **The older problem without repeats:** Kassian Kobert, Tomáš Flouri, Andre Aberer and Alexandros Stamatakis, *The divisible load balance problem and its application to phylogenetic inference*, WABI 2014 ([report](https://cme.h-its.org/exelixis/pubs/Exelixis-RRDR-2014-3.pdf)), Corollary 1, PDF p. 5: NP-hard, with a reduction from Partition that uses two bins. It needs an alignment with many parts and equal numbers of columns per core, so it does not answer the question here. The latest treatment is by Bals, Flouri, Kobert, Pissis and Stougie ([arXiv:2611.09267](https://arxiv.org/abs/2611.09267), November 2026). They mention site repeats as "another variation of the load-balancing problem" (p. 2) and state no hardness for it.
- **Minimum Bisection:** M. R. Garey, D. S. Johnson and L. Stockmeyer, *Some simplified NP-complete graph problems*, Theoretical Computer Science 1 (1976), 237–267, Theorem 1.3, p. 242. Their version has two distinguished vertices that must be separated. The version without them has the same proof, and [we write it out](PROOF.md#3-minimum-bisection).
- **3-Partition:** a standard fact from the textbook of Garey and Johnson (1979), which we did not open for this page.
- **Merging equal columns** (point 3 above): common practice.

**Related models:**

- **Shared memory pages.** Michael Sindelar, Ramesh Sitaraman and Prashant Shenoy, *Sharing-aware algorithms for virtual machine colocation*, SPAA 2011 ([PDF](https://groups.cs.umass.edu/ramesh/wp-content/uploads/sites/3/2019/12/Sharing-aware-algorithms-for-virtual-machine-colocation.pdf)). In their tree model (PDF p. 3) the items are leaves of a tree, and a server pays once for each tree node that its items use. If all branching points of our tree lie on one path going down from the root, our problem is a case of this. For a fixed number of cores that case can be solved in polynomial time ([PROOF.md, Section 8](PROOF.md#8-a-small-gadget-and-remarks)), so it is the cherries that make the problem hard. They note that the packing problem is NP-hard because it contains bin packing (PDF p. 5). That is hardness of the more general problem, so it does not imply Theorem 1. This is the closest older cost model the audit found.
- **Submodular load balancing.** Zoya Svitkina and Lisa Fleischer, *Submodular approximation: sampling-based algorithms and lower bounds* ([arXiv:0805.1071](https://arxiv.org/abs/0805.1071)), Sections 1 and 5. The load of a core is a monotone submodular function of its columns, so our problem is a special case of theirs. Again nothing follows about hardness here.
- **Judicious partitioning of hypergraphs,** the general problem behind the program of Baar and coauthors, is known to be NP-hard. Baar and coauthors cite Zhang, Tang and Yan (2015) for this, and Noah Wahl and Lars Gottesbüren (*Greedy Heuristics for Judicious Hypergraph Partitioning*, SEA 2023, p. 1) cite Shahrokhi and Székely (1994). **We have read neither of the two cited papers.** The general statement does not settle the question, because the hypergraphs here must come from a tree.

**Ours, as far as the audit found:** Theorems 1 and 2. The proof for the number of cores in the input (Theorem 3) was made during the audit. It was not found in print, but it is easy.

## What stays open

- **Different rows.** The proof uses many identical rows, which programs usually remove first. We do not know whether the problem stays hard when all rows must be different.
- **Approximation.** How close to the best division can a fast method always get? The proof gives nothing here.
- **Realistic tables,** with many more columns than rows. For a constant number of rows the problem is easy, but the constant is huge, so this is no practical method.

## Check it yourself

```sh
sh check.sh        # about 5 seconds, needs only Python 3.9
sh check.sh all    # also the programs of the referee and the auditor, needs networkx
```

Set `PYTHON` to choose an interpreter. The theorems rest on the hand proofs. The programs test small cases.

| Program | What it does |
|---|---|
| [sites.py](sites.py) | The definitions and the three reductions. Loads are counted directly from the letters below each branching point |
| [example.py](example.py) | The example above and the gadget with 17 rows ([example.out](example.out)) |
| [check.py](check.py) | Builds the alignments and trees of the proof and finds the best division by trying all of them ([check.out](check.out)). Two cores: all 156 graphs with 6 vertices, 20 with 8 and 4 with 10, for every k. Three and four cores: 76 instances. Number of cores in the input: 48 instances. It also tests the load formula, the variant without the root, the merging of equal columns, and the step from Max Cut to Minimum Bisection |
| [audit/sites_check.py](audit/sites_check.py) (by the referee) | Two cores again, with another program: 71 graphs, 1071 values of the threshold ([sites_check.out](audit/sites_check.out)) |
| [audit/sites_c3.py](audit/sites_c3.py) (by the referee) | Three cores, 40 instances ([sites_c3.out](audit/sites_c3.out)) |
| [audit/three_partition.py](audit/three_partition.py) (by the auditor) | Number of cores in the input, 24 instances ([three_partition.out](audit/three_partition.out)) |

**Referee fixes applied.** The version of Minimum Bisection is stated and proved. The bound k ≤ n²/4 is justified. "Hard for two cores" and "hard for every fixed number" are separate statements, each with a proof. The relation to the model of 2016 is worded more carefully. The easy case of few rows, the identical rows and the silence about approximation are stated. After the second report: the size of the instance in Theorem 3, the empty block in the load formula, the condition that the path goes down from the root, and the remark on trees without cherries were added. The programs of the second referee are not included.

## Not checked

- GitHub, beyond one search in files.
- The published text of Baar and coauthors (IPDPSW 2019). We compared the definitions and quotations with the preprint only.
- The proofs in the cited papers, apart from the step from Max Cut to Minimum Bisection.
- The papers marked above as not read, and the 2017 heuristic of Morel, Flouri and Stamatakis for the same problem.

## Use of AI

The search that led to this question was started by an AI system, OpenAI's GPT-6.3 Astra, and was interrupted. That system also had the idea of the reduction from Minimum Bisection and tested it with a first program. A Claude agent (Anthropic) wrote the proof down and tested it again. Other Claude agents refereed the notes, with the extension to every fixed number of cores, and made the prior-work audit, with Theorem 3. Another Claude agent wrote this page, PROOF.md, `sites.py`, `example.py`, `check.py` and `check.sh`, and changed comments and output lines in the programs in `audit/`. A further Claude agent refereed the page and wrote the remark on trees without cherries. The work was directed by Finnegan Norris. Please cite Scholl and Baar and coauthors for the question.
