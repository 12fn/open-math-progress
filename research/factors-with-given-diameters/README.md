# Splitting a complete graph into three graphs with given diameters: how many vertices are needed?

**In short.** Split the edges of the complete graph K_n into three connected graphs on all n vertices, with the diameters a, b and c. What is the least possible n? Pavel Hrnčiar (1990) proved that it is a + b + c − 8 if all three diameters are larger than 65, and asked two questions about small equal diameters.

- **The formula a + b + c − 8 already holds from 6 on.** The only exception is 6, 6, 6, where 9 vertices are enough. For the diameters 3, 4 and 5 there are similar formulas, and the page has all of them.
- **First question: no.** For no d is the least number for d, d, d equal to 3d − 10.
- **Second question: d = 7.** From 7 on the least number for d, d, d is 3d − 8, and for d = 6 it is smaller.

![Top: the complete graph with seven vertices, split into three factors. Bottom: the same three factors, drawn as a cycle of four edges with a tail of three edges. Each of them has diameter 5.](picture.svg)

> **Status (24 December 2026):** settled for all diameters from 3 on, with the help of a computer. The proof is by hand ([PROOF.md](PROOF.md)) except for 14 finite cases with at most 11 points. These were checked by an exhaustive search, and again by a SAT solver whose proofs were checked step by step. One AI session found a proof for all diameters from 7 on, with 25 cases for the computer. A second AI session checked the reduction, replaced most of the cases by a proof by hand, extended the result to the diameters 3 to 6, and wrote this page. A third AI session (also a Claude model) refereed it. It derived every step again, found no error in the proof, and confirmed the 14 cases with a formula of its own. It also tried, up to symmetry, all ways to split K_6, K_7 and K_8 into three connected factors, and those of K_9 with a diameter of 7 or 8, and found exactly what the theorem says. There is no proof in Lean, and no human expert has checked it. We found no earlier answer in the places searched, but the paper of 1968 that began the subject could not be read, see [prior work](#prior-work).

## The question, and an example by hand

The *distance* of two vertices is the length of a shortest path between them. The *diameter* of a graph is its largest distance. In the complete graph K_n any two of the n vertices are joined. Give each edge one of three colours. The edges of one colour, together with all n vertices, form a *factor*. How long can all three diameters be at the same time?

Long diameters need many vertices. A graph with diameter 5 has at least 6. But every edge must be used, and each edge makes a distance equal to 1. So long paths of different colours get in each other's way.

The picture shows seven vertices and three factors with diameter 5. All three have the same shape. In factor 1 the path 0 – 1 – 2 – 3 leads to the cycle 3 – 4 – 5 – 6, and from 0 to 5 one needs five steps. You can check with the picture that each of the 21 edges is used exactly once.

**How to go on from there.** The vertex 0 is the end of the tail in factor 1. Add a vertex 7. Join it to 0 in factor 1, so the tail gets longer. For any other vertex t, the edge from 7 to t gets the colour that the edge from 0 to t has. Only for t = 1 is this impossible, and here we take factor 2. There 0 and 1 have the same neighbours, so this edge makes no distance shorter. Now factor 1 has diameter 6, and the other two still have diameter 5. This step can be repeated, for each of the three factors. So a + b + c − 8 vertices are enough whenever all diameters are at least 5.

**Why fewer are not enough.** In each factor, write at each vertex its distance from an end of a longest shortest path. So each vertex gets three numbers x, y, z. The x take all values from 0 to a, the y from 0 to b and the z from 0 to c. Any two vertices are joined in some factor, so they differ by at most 1 in one of the three numbers. The question is now about points in a box, and the graphs are gone. If there were too few points, then many of them would be the only ones with their y and with their z. Such points can be close to only a few others in y and z, so they must be close in x. But the x have to run from 0 to a.

## What was asked

**P. Hrnčiar**, *On decompositions of complete graphs into three factors with given diameters*, Czechoslovak Mathematical Journal 40 (115) (1990), no. 3, 388–396, [doi:10.21136/CMJ.1990.102391](https://doi.org/10.21136/CMJ.1990.102391), [free scan](http://dml.cz/dmlcz/102391). A factor is "a subgraph of G containing all vertices of G", and in a decomposition "every edge of G belongs to exactly one of them". F(d₁, d₂, d₃) is the least n for which K_n has a decomposition into three factors with these diameters, and f(d) = F(d, d, d). The main result (page 394):

> "**Theorem 1.** If 65 < d₁ ≦ d₂ ≦ d₃ < ∞ then F(d₁, d₂, d₃) = d₁ + d₂ + d₃ − 8."

The paper ends with (page 395):

> "**Problem 1.** Is there positive integer d such that f(d) = 3d − 10?
> Remark. It is possible to show that the inequality f(d) ≧ 3d − 10 holds for every positive integer d.
> **Problem 2.** Determine the greatest positive integer d such that f(d) = 3d − 8 and f(d − 1) < 3(d − 1) − 8.
> Remark. f(5) = 6, f(6) = 9 (see [1], [2])."

Here [1] is the paper of Bosák, Rosa and Znám and [2] is a paper of Palumbíny, both listed below. If n vertices are enough, then every larger number is enough too; the source quotes this from [1]. The source also lets one factor be disconnected (d₃ = ∞) and settles that case (Theorem 2, page 394, together with a result of [1]). On this page all three factors are connected.

## The answer

**Theorem.** Let 3 ≤ a ≤ b ≤ c. Then the least number of vertices is

| diameters | F(a, b, c) | exceptions |
|---|---|---|
| a ≥ 6 | a + b + c − 8 | F(6, 6, 6) = 9 |
| a = 5, b ≥ 7 | b + c − 3, the same formula | |
| a = 5, b = 5 or 6 | b + c − 4, one less | |
| a = 4 | the larger one of c + 1 and b + c − 5 | F(4, 4, 4) = 6 |
| a = 3 | the larger one of c + 1 and b + c − 6 | F(3, 3, 3) = F(3, 4, 4) = 6, F(3, 3, 4) = F(3, 3, 5) = F(3, 4, 5) = 7 |

For equal diameters:

| d | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|
| f(d) | 6 | 6 | 6 | 9 | 13 | 16 | 19 | 22 |
| 3d − 8 | 1 | 4 | 7 | 10 | 13 | 16 | 19 | 22 |

So f(d) = 3d − 10 never happens (Problem 1), and d = 7 is the only number as in Problem 2.

**What the computer does.** By hand, the lower bound comes down to 14 cases. For each of them one has to know that there are no 7 to 11 points in a certain small box with the two properties above. The search takes about 15 seconds for all cases.

## What is known and what is added

- **Known:** the formula for all diameters above 65 (Hrnčiar 1990). The upper bound d₁ + d₂ + d₃ − 8 for diameters from 5 on, and the weaker bound d₁ + d₂ + d₃ − 3 for diameters from 3 on (J. Bosák, A. Rosa and Š. Znám 1968, as quoted by Hrnčiar in 1990 and 1993). The values f(3) = f(4) = f(5) = 6 and f(6) = 9: they follow from the results of D. Palumbíny in a paper of 1972 (Theorems 2 and 3 on pages 239 and 241, and the remark on pages 241 and 242), which also shows K_9 split into three factors of diameter 6.
- **Not found elsewhere:** the formula when the smallest diameter is 65 or less, and the answers to the two problems.
- **It may be known in part:** some of the values for the diameters 3, 4, 5 and 6 may already be in the paper of 1968. Small diameters were studied there: for one disconnected factor, Hrnčiar quotes from it all values with a smallest diameter from 2 to 5.
- **Not treated:** the diameter 2, and more than three factors. The diameter 2 is a different problem with a long history. L. Stacho and E. Urland (1996) proved that K_12 has no decomposition into three factors of diameter 2. According to the review of their paper in zbMATH, this completes the case in which one diameter is 2 and the other two are finite. We have not read the paper itself (J. Combin. Math. Combin. Comput. 21 (1996), 147–159).

This is a small answer to a question from a specialised corner of graph theory.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- zbMATH: papers with the paper of 1990 in their list of references (only the survey named below), 35 papers that cite Bosák together with the words "factors with given diameters", 7 papers that cite Palumbíny's paper, and title searches for complete graphs, factors and diameters. We judged the hits by title and, where zbMATH shows one, by the review;
- P. Hrnčiar, *On decompositions of complete graphs into factors with given diameters*, Acta Univ. M. Belii, Ser. Math. 1 (1993), 21–26, [free PDF](https://actamath.savbb.sk/pdf/acta0104.pdf). It is about more than three factors. For three factors it repeats the bound 65;
- three older papers, read in the free scans of the Czech Digital Mathematics Library: D. Palumbíny, *On a certain type of decompositions of complete graphs into factors with equal diameters*, Mat. Časopis 22 (1972), 235–242, [free scan](http://dml.cz/dmlcz/126516) (equal diameters only, see above); J. Březina, Mat. Časopis 23 (1973), 17–33, [free scan](http://dml.cz/dmlcz/126998) (in Slovak; a computer search for K_12 and diameter 2); Ľ. Niepel, Math. Slovaca 30 (1980), 3–11, [free scan](http://dml.cz/dmlcz/136225) (diameters and radii; for three factors only general bounds);
- OpenCitations (one paper cites the source, the survey named below) and DataCite (no record with "factors with given diameters");
- one extended web search in plain words;
- our own list of results, and public lists of recent proofs made with AI.

**Not read:**

- J. Bosák, A. Rosa, Š. Znám, *On decompositions of complete graphs into factors with given diameters*, Theory of Graphs (Proc. Colloq. Tihany 1966), Budapest 1968, 37–56;
- D. Palumbíny, *On decompositions of complete graphs into factors with equal diameters*, Boll. Un. Mat. Ital. (4) 7 (1973), 420–428;
- J. Bosák, *Decompositions of Graphs*, Kluwer and Veda 1990, a book by one of the authors of the paper of 1968;
- B. Bollobás, *Extremal Graph Theory*, Academic Press 1978, which Hrnčiar cites for factors of diameter 2;
- M. D. Plummer, *Graph factors and factorization: 1985–2003: a survey*, Discrete Math. 307 (2007), 791–821, [doi:10.1016/j.disc.2005.11.059](https://doi.org/10.1016/j.disc.2005.11.059). It cites the paper of 1990, so it is the most likely place for a later result. For small diameters the paper of 1968 and the book are the most likely places.

A code search on GitHub (one query: Hrnciar with diameters and decomposition) found nothing.

**Not searched:** Crossref and MathSciNet.

## Checking

```sh
sh check.sh     # about 25 seconds, needs Python 3.9 and a C++ compiler
sh full.sh      # about three minutes, needs also the SAT solver CaDiCaL 2 (CADICAL=path) and 700 MB of temporary space
```

- [check.py](check.py) computes the diameters for the 20 small decompositions from which all others are made. It tests the step that adds a vertex, and builds a decomposition with F(a, b, c) vertices for all 3 ≤ a ≤ b ≤ c ≤ 10 and for four larger triples. It also goes through all ways to split K_6 into three trees. At the end, planted errors must be recognised.
- [search.cpp](search.cpp) is the exhaustive search for the 14 cases in [cases.txt](cases.txt). The output of both programs is in [check.out](check.out).
- [full.sh](full.sh) checks the 14 cases in the second way: [cnf.py](cnf.py) writes a formula, CaDiCaL writes a proof that it cannot be satisfied, and [lrat.py](lrat.py) checks this proof. It also tests eight cases that the proof by hand covers, among them 7, 7, 7 with 12 points. The output is in [full.out](full.out). The proofs of the solver are too large for this folder (up to 31 MB for the 14 cases), so they are made again.
- [picture.py](picture.py) draws the picture.

## Use of AI

The proof, the programs, the picture, the search and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Hrnčiar for the questions and for the formula above 65.
