# Small counterexamples to the distance antimagic conjecture

**The conjecture on this page was already disproved, publicly, before this page.** The project [TRBF/kogaion](https://github.com/TRBF/kogaion) published the disproof on 2 December 2026 (folder `problems/kamatchi-arumugam-distance-antimagic`). Its counterexample is the complete graph $`K_{60}`$ with a new vertex in the middle of every edge. This graph has 1830 vertices, and the proof is checked in Lean. The project also gives the same construction from $`K_n`$ for every n ≥ 203, and it checked that all graphs with at most 10 vertices and all trees with at most 26 vertices satisfy the conjecture.

**Moreover, that the conjecture fails for some large graphs already follows from a paper of 2021** by Axenovich, Caro and Yuster ([arXiv:2102.02487](https://arxiv.org/abs/2102.02487), European Journal of Combinatorics 112 (2023), 103712), for both forms of the conjecture that are discussed below. They do not mention distance antimagic labelings. The kogaion write-up already names a deduction of this kind, as a sketch that it did not check. A short one is written out in [PROOF.md, Section 8](PROOF.md#8-what-follows-from-axenovich-caro-and-yuster).

This page adds smaller examples, a few variants, and one more order in the check of small graphs.

## In plain English

Take a graph with N vertices and write the numbers 1, 2, …, N on the vertices, each number once. The *weight* of a vertex is the sum of the numbers on its **neighbours**. The graph is called *distance antimagic* if this can be done so that all N weights are different.

If two vertices have exactly the same neighbours, they always have the same weight, and it is impossible. In 2013 Kamatchi and Arumugam conjectured that this is the only obstacle.

**An example you can check by hand.** Take four points, called *hubs*, and join each two of them through a new point of their own, a *pair vertex*. This is $`K_4`$ with every edge subdivided. It has 4 + 6 = 10 vertices. Give the hubs the numbers 1, 2, 3, 5. The weight of a pair vertex is the sum of its two hubs:

| hubs | 1, 2 | 1, 3 | 1, 5 | 2, 3 | 2, 5 | 3, 5 |
|---|---:|---:|---:|---:|---:|---:|
| weight of the pair vertex | 3 | 4 | 6 | 5 | 7 | 8 |
| number on the pair vertex | 4 | 6 | 7 | 8 | 9 | 10 |

The six weights are different. The last row uses up the other numbers, and it gives the hubs the weights 17, 21, 24 and 26. So all ten weights are different and the labeling works. The numbers 1, 2, 3, 4 on the hubs would not work, because 1 + 4 = 2 + 3.

**Why this must break down.** With n hubs, the numbers on the hubs must have all their *pair sums* different. Such numbers cannot lie close together. If a + d = b + c, then also d − c = b − a. So different pair sums mean that the same difference can hardly ever occur again (at most twice, as it turns out). But numbers that are near each other in the list have small differences, and there are only a few small differences to share out. The numbers are pushed apart: for large n they need a range of about n² numbers. The graph has only n(n + 1)/2 vertices, so only about half as many numbers are available.

The table shows the exact values. The *span* is the largest minus the smallest number.

| hubs n | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | **14** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| smallest span with different pair sums | 2 | 4 | 7 | 12 | 18 | 24 | 34 | 45 | 57 | 71 | 86 | **105** |
| span available, n(n + 1)/2 − 1 | 5 | 9 | 14 | 20 | 27 | 35 | 44 | 54 | 65 | 77 | 90 | **104** |

At n = 14 the numbers no longer fit, by just one. One can save a vertex: take 13 hubs and hang one more vertex, a *leaf*, on each hub. The weight of a leaf is the number of its hub. So the leaves act like a 14th hub with the number 0. We need 14 numbers from 0 to 104 with different pair sums, and again the span 105 would be necessary. This graph has 13 + 78 + 13 = **104 vertices**.

## The results

We write $`S_n`$ for $`K_n`$ with every edge subdivided once, and $`L_n`$ for $`S_n`$ with one leaf at each of the n hubs. They have n(n + 1)/2 and n(n + 3)/2 vertices. For n ≥ 3 they are connected, and no two vertices have the same neighbours.

1. **A counterexample with 104 vertices** [hand reduction and exhaustive computer search]. The graph $`L_{13}`$ is not distance antimagic. Its 169 edges are in [graph104.txt](graph104.txt): the hubs are 1 to 13, the pair vertices 14 to 91, the leaves 92 to 104. The next one is $`S_{14}`$ with 105 vertices. The search was done by programs from three separate sessions, with the same result. **104 is the smallest order we found. We do not know that it is the smallest possible.** Within the two families it is: $`L_n`$ for n ≤ 12 and $`S_n`$ for 3 ≤ n ≤ 13 do have labelings.
2. **A proof by hand for larger graphs.** $`S_n`$ is not distance antimagic for every n ≥ 33, and $`L_n`$ for every n ≥ 32. The smallest graph covered by hand has 560 vertices. The proof has some room to spare, so one can attach a path to one hub to reach the orders in between: **for every N ≥ 741 there is a connected counterexample with exactly N vertices.**
3. **Closed neighbourhoods and other distances** [by hand from 1 and 2]. In the *closed* version a vertex counts its own number too. For each graph G in 1 and 2, the complement of G is a connected counterexample to the closed version. The same complement is a counterexample if one counts the vertices at distance exactly 2. A related graph does it for the distances 0 and 2 together.
4. **Few edges at each vertex, or the same number at each vertex** [by hand, existence only]. There are connected counterexamples of arbitrarily large order N in which every vertex has at most a constant times log N neighbours. There are also connected *regular* counterexamples, for the usual and for the closed version. We give no explicit graph for these statements.
5. **Small graphs** [computer]. All graphs with at most **11** vertices in which no two vertices have the same neighbours are distance antimagic. There are 912,908,876 such graphs with 11 vertices. Two separate programs agree. By complements the closed version also holds up to 11 vertices. **The orders 12 to 103 are open.**

**Not touched:** trees (Conjecture 3.2 of Kamatchi and Arumugam), and graphs whose degrees stay below a fixed bound. All our graphs contain many cycles, and their degrees grow.

> **Checking status (22 December 2026):** hand proofs for points 2 to 4, computer-assisted for points 1 and 5 and for the graphs in point 3 that come from point 1. The notes behind this page were checked by one separate AI referee, with its own programs. The verdict was "sound with fixes", and the fixes are made here. The referee also found the improvement from 34 to 33 in point 2. A second AI referee then read the whole text of this page, without seeing the first report, and checked the hand proofs, the file with the 104-vertex graph, small cases of every construction and the smallest spans up to n = 12 with its own programs. The verdict was "ready with fixes", and these fixes are made here too. It did not repeat the long searches. **The orders 119 and 120 rest on one program.** **Nothing on this page is checked in Lean. There has been no peer review, and no human expert has checked it.**

> **Prior work (22 December 2026):** files on GitHub were searched for the topic on this day, and this search found the kogaion project. Before that, zbMATH, Crossref, arXiv, DataCite and Zenodo, the survey of Gallian (29th edition, November 2026) and the web were searched, and no statement was found there that the conjecture is false. The full texts of the papers of 2024 to 2026 on such labelings were not all read. We make no claim of priority.

## The source

N. Kamatchi and S. Arumugam, [*Distance antimagic graphs*](https://combinatorialpress.com/jcmcc-articles/volume-084/distance-antimagic-graphs/), Journal of Combinatorial Mathematics and Combinatorial Computing 84 (2013), 61–67. On p. 66 they write:

> We do not have an example of a graph to show that the converse is not true. Hence we take the risk of making the following conjecture.
>
> **Conjecture 3.1.** A graph $`G`$ is distance antimagic if and only if $`N(u)\ne N(v)`$ for any two distinct vertices $`u,v`$ in $`V(G)`$.

Here $`N(v)`$ is the set of neighbours of v. Rinovia Simanjuntak and Kristiana Wijaya, [arXiv:1312.7405](https://arxiv.org/abs/1312.7405), p. 10, repeat it and extend it to a set D of distances:

> **Conjecture 3.2.** A graph is D-distance antimagic if and only if it does not contain two vertices with the same D-neighborhood.

The case D = {1} is the first conjecture, and D = {0, 1} is the closed version. The points 1 to 3 give counterexamples for D = {1}, {0, 1}, {2} and {0, 2}.

**What stands.** One direction of the conjecture is clear and true. All positive results in these papers stand, and so does the tree conjecture as an open question.

## How the proofs work

**The reduction** is one line: the weight of a pair vertex is the sum of the numbers on its two hubs, so the numbers on the hubs have different pair sums. Such sets are called *weak Sidon sets* or *well-spread sets*.

**By hand.** Take 33 numbers with different pair sums and look at the differences between numbers that are at most 9 places apart in the list. There are 252 of them. At most 31 values can occur twice, and none three times. So the sum of these differences is at least (1 + … + 221) + (1 + … + 31). On the other hand it is at most 45 times the span, minus 240 for the ends of the list. This gives a span of at least 562, and $`S_{33}`$ has room only for 560. The general case is in [PROOF.md, Section 3](PROOF.md#3-the-hand-proof).

**By computer.** For 14 numbers this estimate is too weak, and all possibilities are tried. This takes about 6 to 11 billion steps, depending on the program. There is no short certificate. A reader can write such a search in 30 lines.

| Program | Session | Method | Steps | Time |
|---|---|---|---:|---:|
| [search1.c](search1.c) | first | from left to right, with differences; the last r numbers need the smallest span known for r numbers | 10,075,936,764 | 3 min 42 s |
| [search2.cpp](search2.cpp) | second | from left to right, with sums, for the labels 1 to 104 themselves; the same rule for the last numbers | 10,533,502,409 | about 6 min |
| [audit/search3.cpp](audit/search3.cpp) | referee | from the outside to the inside, each span alone, **no table of smaller spans** | 6,045,713,609 | 1 min 37 s |

The first two share a rule for cutting the search short, the third does not use it. The third also shows that the span 105 is possible, with only one set up to reflection: 0, 1, 6, 14, 27, 44, 54, 66, 69, 85, 94, 101, 103, 105.

**A little more by computer.** The third program finds no 15 numbers with a span of at most 119. So $`L_{14}`$ (119 vertices) and $`S_{15}`$ (120 vertices) fail as well. With the small spans from the table the hand estimate also reaches $`L_{31}`$ and $`S_{32}`$ (527 and 528 vertices). Not settled here are $`L_n`$ for 15 ≤ n ≤ 30 and $`S_n`$ for 16 ≤ n ≤ 31.

## What is ours and what is not

**Not ours:**

- **Kamatchi and Arumugam (2013), Simanjuntak and Wijaya (2013):** the conjectures.
- **The kogaion project (2 December 2026):** the disproof, the graphs $`S_n`$, the reduction to different pair sums, the case n = 60 in Lean, n ≥ 203 by a theorem of Ruzsa, a second proof with random graphs, all graphs up to order 10 and trees up to order 26.
- **Also the counting by hand is of the same kind as theirs.** For n = 60 they use the differences of numbers at most 6 places apart, and leave out the repeated ones. Their write-up does not look for the smallest n with this counting. It does record, from one of its checks, that numbers with different pair sums still fit for n ≤ 13. With 9 places instead of 6 their counting already works for every n ≥ 37, because then 19n² − 757n + 2070 > 0. For n ≤ 36 no number of places is enough. We count the repeated differences too and use the ends of the list, and this gives 33. Behind both is the classical method of Erdős and Turán for Sidon sets. That different edge sums on $`K_n`$ are a condition of Sidon type is folklore, as the kogaion write-up says.
- **Maria Axenovich, Yair Caro and Raphael Yuster (2021, 2023):** the theorem that gives counterexamples of large order to the closed version, and the remark that open neighbourhoods are the same problem in the complement (their Section 5). The random argument behind our point 4 is of their kind, which goes back to Bollobás and Pikhurko.
- **Small orders:** up to 8 by Simanjuntak, Nadeak, Yasin, Wijaya, Hinding and Sugeng ([Symmetry 13 (2021), 2071](https://doi.org/10.3390/sym13112071)). The kogaion write-up also cites a check of order 9 in two GitHub repositories of `zach7036`, which we have not opened. The project [OpenTorus](https://github.com/maximilianbehr/OpenTorus/blob/main/examples/distance-antimagic/README.md) reports order 9 as well (note of 17 August 2026). Order 10 is due to the kogaion project.

**Ours, as far as we know:** the leaves, which save a vertex; the counterexample with 104 vertices; the hand proof from n = 33 on; a counterexample of every order N ≥ 741; the explicit graphs for the other distance sets; the statements on degree O(log N) and on regular graphs; and the order 11.

## What stays open

- **The smallest counterexample.** It has between 12 and 104 vertices.
- **Trees,** Conjecture 3.2 of Kamatchi and Arumugam, and **bounded degree,** for example graphs with three edges at each vertex.
- **A small regular counterexample.** Our proof gives no explicit order.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9, gcc and g++
sh check.sh all    # also the long searches, about half an hour, up to about 1 GB of memory
```

Set `PYTHON`, `CC` and `CXX` to choose an interpreter and the compilers.

| Program | What it does |
|---|---|
| [example.py](example.py) | The example with 10 vertices, the file `graph104.txt`, and labelings of $`S_n`$ for n = 3 to 13 and of $`L_n`$ for n = 1 to 12 ([example.out](example.out)) |
| [bounds.py](bounds.py) | The inequalities of the hand proof for n up to 20,000, and the comparison with the kogaion counting ([bounds.out](bounds.out)) |
| [constructions.py](constructions.py) | Complements, other distance sets, attached paths, and the regular graphs, tested on small cases ([constructions.out](constructions.out)) |
| [spans.cpp](spans.cpp) | The smallest spans in the table, by the second session. The short check goes to n = 11, the long one to n = 13 ([spans.out](spans.out), [spans13.out](spans13.out)) |
| [search1.c](search1.c), [search2.cpp](search2.cpp), [audit/search3.cpp](audit/search3.cpp) | The three searches in the table above ([search1.out](search1.out), [search2.out](search2.out), [audit/search14.out](audit/search14.out)), and the case of 15 numbers, 7 min 36 s ([audit/search15.out](audit/search15.out)) |
| [audit/brute.py](audit/brute.py) (by the first referee, like all programs in `audit/`; "the referee" in the tables and in PROOF.md is the first one) | Plain enumeration for 4 to 7 numbers, as a test of `search3.cpp` ([audit/brute.out](audit/brute.out)) |
| [orders/smallorders.c](orders/smallorders.c), [orders/order11.c](orders/order11.c) | All graphs up to order 10, then order 11 ([smallorders.out](orders/smallorders.out), [order11.out](orders/order11.out)) |
| [audit/orders.cpp](audit/orders.cpp) | The same for all orders up to 11, generated and labeled in another way, about 2 min 30 s ([audit/orders.out](audit/orders.out)) |
| [audit/count.py](audit/count.py) | The number of graphs with different neighbourhoods, from a formula ([audit/count.out](audit/count.out)) |

**About order 11.** Both programs extend each of the 12,005,168 graphs of order 10 by one vertex, and test 1,859,461,835 extensions. Many graphs appear more than once in this list, so the programs do not count graphs. The number 912,908,876 comes from the formula in `count.py`. The referee's program also checks that its list is complete: the extensions, weighted by their symmetries, add up to exactly $`2^{55}`$, the number of all graphs on 11 labeled points.

**Referee fixes applied.** *Second referee:* the credit to the kogaion write-up is more complete (the case n ≤ 13, and the sketch of a deduction from the paper of Axenovich, Caro and Yuster), and three passages of PROOF.md are more exact (the word "threshold" in Section 4, the second form in Section 5, the remark in Section 6). *First referee:* The credit to the kogaion project comes first. A false inequality in the remark on bounded degree is replaced. The smallest span for 14 numbers is given as exactly 105. A statement on labelings of other families, which was more than had been computed, is left out. In point 4 "connected" is added with its reason.

## Not checked

- **The kogaion repository and its Lean code.** We read only the write-up and did not run anything.
- The proofs in the paper of Axenovich, Caro and Yuster. Our results do not use them. We compared the quotations with the scan of the paper of 2013 and with the arXiv versions, and did not compare with the journal text of 2023.
- **The older literature on well-spread sets** (Kotzig, Phillips and Wallis, Graham and Sloane, Ruzsa). The smallest spans, 105 included, may be printed there. We did not look them up, and claim nothing new about them.
- The long searches were not run again for this page. The outputs are those of the original runs, without the lines with the running times. For the second search and for `order11.c` the times are estimates.

## Use of AI

The notes, the programs, the refereeing and the text of this page were made by Claude models (Anthropic). The starting observation came from an AI audit of another result. The work was directed by Finnegan Norris. For this page `example.py`, `bounds.py`, `constructions.py` and `check.sh` were written anew, some comments in the other programs were changed, and in `audit/count.py` a library function was replaced. Please cite the kogaion project for the disproof, and Axenovich, Caro and Yuster for the result behind it.
