# One-way streets on which every street meets all other colours

**In short.** A town has only one-way streets. At every crossing k streets begin and k streets end. Each street has one of 2k + 1 colours, and the 2k streets at a crossing have different colours. Look at any street. The streets that end where it begins, and the streets that begin where it ends, should together show all other colours. B. Zelinka asked in 1995 whether such a town exists for every k, and gave examples for k = 1 and k = 2. **Yes, for every k.** The possible numbers of crossings are also known exactly.

- **A simple construction.** There is one crossing for each choice of k of the 2k + 1 colours. This gives 3, 10, 35, 126, 462, … crossings for k = 1, 2, 3, 4, 5, …
- **No smaller one.** The number of crossings is always a multiple of the binomial coefficient C(2k + 1, k). So Zelinka's example for k = 2, with 10 crossings, has the smallest possible size.
- **Every multiple occurs,** also if the town must be connected.

![Left: three crossings in a directed triangle with the colours 1, 2, 3. Right: ten crossings, named by the pairs of the colours 1 to 5, with twenty one-way streets in five colours.](picture.svg)

> **Status (24 December 2026):** settled, the answer is yes. Proved by hand ([PROOF.md](PROOF.md)). The theorem is also **proved in Lean 4** for all k ([lean/](lean/)), so a computer has checked every step of a proof. One AI session found a larger construction, with (2k + 1)!/2 crossings, and the directing session checked it with its own program for k ≤ 3. Another AI session found the small construction and the exact numbers, and wrote this page and the Lean proof. A further AI session (also a Claude model) refereed the page on 24 December 2026. It derived every step again, compiled the Lean proof, compared its definitions with the paper, and tested the results with its own programs. It found no error in the theorem or its proof. It corrected one sentence of this page and added the remark on graphs with given colours, which no other session has checked. No human expert has checked the page. We found no earlier answer in the places searched. A survey by Zelinka of 1998 could not be read, and it may contain an answer. See [prior work](#prior-work).

## The construction, with an example by hand

Take k = 2 and the colours 1, 2, 3, 4, 5. The crossings are the ten pairs 12, 13, …, 45. The name of a crossing tells which colours leave it.

**The extra colour.** Write the colours 1 to 5 on a circle. Put an opening bracket at the colours of the pair and a closing bracket at the others. Match the brackets around the circle in the usual way. There are two opening and three closing brackets, so one closing bracket stays alone. Its colour is the extra colour of the pair. For example, 12 gives ( ( ) ) ), and the last bracket stays alone, so the extra colour is 5.

| pair | 12 | 13 | 14 | 15 | 23 | 24 | 25 | 34 | 35 | 45 |
|---|---|---|---|---|---|---|---|---|---|---|
| extra colour | 5 | 5 | 3 | 4 | 1 | 1 | 4 | 2 | 2 | 3 |

**The streets.** Add the extra colour to the pair. This gives three colours. Leave out one of the two old colours. The street goes to the pair that is left, and it has the colour that was left out.

So from 12, with the extra colour 5, there are two streets: colour 1 to the crossing 25, and colour 2 to the crossing 15.

**Check one street.** Take the street with colour 1 from 12 to 25. The streets that end at 12 come from 23 with colour 3 and from 24 with colour 4. The streets that begin at 25 have the colours 2 and 5. Together these are 2, 3, 4, 5, all colours except 1.

For general k, take the choices of k colours out of 2k + 1, and use the same bracket rule.

**Why it works.** The bracket rule has one important property: different pairs give different triples. So every triple comes from exactly one pair. A street of colour c from A goes to B = A + extra − c. The colours that enter A are exactly those outside A + extra. The colours that leave B are those of B. Together these are all colours except c. The proof page has the details.

## What was asked

**Bohdan Zelinka**, *Edge-domatic numbers of directed graphs*, Czechoslovak Mathematical Journal 45 (120) (1995), no. 3, 449–455, [doi:10.21136/CMJ.1995.128531](https://doi.org/10.21136/CMJ.1995.128531), [free at DML-CZ](http://dml.cz/dmlcz/128531). On pages 453 and 454:

> "Let G be an undirected graph regular of degree 2k and let there exist a partition of the edge set of G into 2k + 1 matchings. It would be interesting to find a condition under which G could be directed in such a way it becomes a regular digraph of degree k and the partition becomes an edge-domatic partition of the resulting digraph; we will call it an MM-partition."

> "**Problem.** Does there exist a graph of this kind for every positive integer k? We will show only two examples."

The words in the paper:

- Digraphs are finite and have no loops. Two vertices of a digraph may be joined by two opposite edges. For an MM-partition this is impossible: G is an undirected graph, and an edge with an opposite one would have only 2k − 1 other edges next to it, too few for 2k colours.
- Two edges of a digraph are *adjacent* if one ends where the other one begins.
- A partition of the edges is *edge-domatic* if each edge is adjacent to edges of all classes other than its own.
- A *matching* is a set of edges without common ends. Here the direction does not matter.
- The digraph is *regular of degree k* if k edges enter and k edges leave each vertex.

In a digraph that is regular of degree k, each edge is adjacent to at most 2k edges. So 2k + 1 classes are the most that an edge-domatic partition can have. The paper says this too.

## The answer

**Theorem.** Let k ≥ 1.

1. There is a regular digraph of degree k with an MM-partition and C(2k + 1, k) vertices.
2. The number of vertices of any such digraph is a multiple of C(2k + 1, k). More exactly, let the number be t · C(2k + 1, k). Then each set of k colours is the set of outgoing colours at exactly t vertices.
3. For every t ≥ 1 there is a connected one with t · C(2k + 1, k) vertices.

| k | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| smallest number of vertices | 3 | 10 | 35 | 126 | 462 | 1716 |

**The idea for part 2.** Count vertices by their outgoing colours. Let Q be a set of k + 1 colours and c one of them. Compare two kinds of vertices: those where exactly the colours outside Q enter, and those where exactly the colours Q − c leave. A vertex can be of both kinds. Then it has no edge of colour c, and it counts once on each side. The edges of colour c match all other vertices of the first kind with all other vertices of the second kind. So the two kinds are equally many. This holds for each c in Q, and one can go from any set of k colours to any other one in such steps. So all sets of k colours occur equally often.

**All examples.** The proof page also describes all digraphs with an MM-partition. Those with the smallest number of vertices belong to the perfect matchings between the sets of k and the sets of k + 1 colours. For k = 2 there are 60 such matchings. Up to renaming the colours, there are 3 kinds. Zelinka's example is one kind, and the picture shows another one.

**Two results of the paper follow at once.** For k = 1 the connected examples are the directed cycles whose length is a multiple of 3 (Example 1). A tournament has 2k + 1 vertices, and this is smaller than C(2k + 1, k) for k ≥ 2. So the directed triangle is the only tournament with an MM-partition (Theorem 4).

## What is known and what is added

- **From the paper:** the notions, the problem, the examples for k = 1 and k = 2, and the theorem on tournaments.
- **An undirected relative** is in another paper of the same author: B. Zelinka, *Odd graphs*, Archivum Mathematicum (Brno) 21 (1985), 181–187, [free at DML-CZ](http://dml.cz/dmlcz/107232), Theorem 4. Take the k-sets of 2k + 1 colours as vertices, join two of them if they have no common colour, and give the edge the one colour that is in neither of them. Then each edge meets edges of all other colours, and 2k + 1 is the largest possible number of colours. These edges have no directions, and only k + 1 of them meet at a vertex. So our small construction has the same vertices but other edges. The paper does not speak of directions. **Well known** are also the perfect matchings between the k-sets and the (k + 1)-sets of 2k + 1 elements, and explicit rules for them. See H. A. Kierstead and W. T. Trotter, *Explicit matchings in the middle levels of the Boolean lattice*, Order 5 (1988), 163–171, [doi:10.1007/BF00337621](https://doi.org/10.1007/BF00337621), and D. A. Duffus, H. A. Kierstead and H. S. Snevily, *An explicit 1-factorization in the middle of the Boolean lattice*, J. Combin. Theory Ser. A 65 (1994), 334–342, [doi:10.1016/0097-3165(94)90030-2](https://doi.org/10.1016/0097-3165(94)90030-2). Matching of brackets for this purpose was pioneered by C. Greene and D. J. Kleitman, *Strong versions of Sperner's theorem*, J. Combin. Theory Ser. A 20 (1976), 80–88, [doi:10.1016/0097-3165(76)90079-0](https://doi.org/10.1016/0097-3165(76)90079-0), as P. Gregor, S. Jäger, T. Mütze, J. Sawada and K. Wille write in *Gray codes and symmetric chains* ([arXiv:1802.06021](https://arxiv.org/abs/1802.06021)). Our bracket rule is their rule in mirror image. They write the brackets on a line, but the circle gives the same matching. By the paper of Gregor and others, it is also one of the "lexical" matchings of Kierstead and Trotter. So the matching is known, and only its use for the digraph is added here. We have not read the three older papers. We checked their data in zbMATH.
- **Not found elsewhere:** the link between these matchings and Zelinka's problem on directed graphs, and the exact numbers of vertices.
- **The other question of the paper:** when can a given graph G, with a given partition into 2k + 1 matchings, be directed in this way? There is a simple test, but we have no condition in words. (For undirected graphs, Zelinka characterized those with the largest possible edge-domatic number in *Edge-domatically full graphs*, Math. Slovaca 40 (1990), 359–365. We know this only from the summary.) For a connected G, choose which k colours leave one vertex. This fixes the directions of all edges, so at most C(2k, k) cases have to be tried ([PROOF.md](PROOF.md), Section 7).
- **Not answered:** which undirected graphs have such a partition and directions, if only the graph is given.

The proof is short. This is a small answer to a side question of a paper.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- papers that cite the source: none in OpenCitations, and one in zbMATH. It is P. V. Ceccherini and I. Havel, *On edge domatic number of hypercubes*, Math. Slovaca 52 (2002), 369–375, [free at DML-CZ](http://dml.cz/dmlcz/129285). By a search for words it is about undirected graphs and does not mention the problem;
- zbMATH: papers whose reference lists have Zelinka's papers on edge-domatic numbers or on domatic numbers of directed graphs, papers with "edge-domatic" from 1995 on, and papers by Zelinka from 1993 on about edges of directed graphs. We judged them by title and review;
- DataCite: records on edge-domatic numbers, on domatic numbers of digraphs and on MM-partitions, by title;
- one extended web search with the words of the problem;
- our own list of results, and public lists of recent proofs made with AI.

**Not read, and a possible place of an earlier answer:** B. Zelinka, *Domatic numbers of graphs and their variants: a survey*, in T. W. Haynes, S. T. Hedetniemi and P. J. Slater (eds.), Domination in Graphs: Advanced Topics, Marcel Dekker, 1998, 351–377. According to its review it covers edge-domatic numbers. In zbMATH 24 papers cite it, and by their titles none is about the edges of directed graphs.

A code search on GitHub (two queries: "edge-domatic" with digraph, and "edge-domatic" with Zelinka) showed no page on the problem.

**Not searched:** Crossref.

## Checking

```sh
sh check.sh             # about 15 seconds, needs Python 3.9
```

[check.py](check.py) tests the conditions word for word. It does this for the construction with k = 1, …, 6, for the matrix with 10 vertices in the paper, and for larger examples. For k = 2 it finds all examples with 10 vertices from the 60 matchings. A search that uses only the definition goes through all connected examples for k = 1 with up to 12 vertices and for k = 2 with up to 10 vertices. It finds only the sizes 3, 6, 9, 12 and 10. The referee's own program, which is not in this folder, went up to 20 vertices for k = 2 and also allowed opposite edges. It found only the sizes 10 and 20. With one marked vertex, for which the entering and the leaving colours are fixed, it found 1,049,424 connected examples with 20 vertices, exactly as many as the description of all examples gives. At the end, four false examples must be refused ("planted errors"). The output is in [check.out](check.out), and [picture.py](picture.py) draws the picture.

The folder [lean/](lean/) has the theorem in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only. Its final theorems are about the number of vertices. The sharper sentence in part 2, that all sets of k colours occur equally often, is the lemma `count_const` there.

## Use of AI

The proof, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Zelinka for the problem.
