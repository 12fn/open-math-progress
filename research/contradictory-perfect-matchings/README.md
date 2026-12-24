# How many perfect matchings are needed to show that a graph is not Pfaffian?

**In short.** A graph is *Pfaffian* if its edges can be directed so that all its perfect matchings get the same sign. If a graph is not Pfaffian, then some set of perfect matchings contradicts every choice of directions. C. H. C. Little and F. Rendl called such a set *intractable*. They conjectured in 1991 that the smallest one always has 6 members, and that in a second version with circuits it always has 3. **Both conjectures are false.** No fixed number is enough.

- **An example with 12 vertices.** The graph in the picture has exactly ten perfect matchings. They contradict each other, but no smaller set of them does. So the minimum is 10 and not 6.
- **All sizes occur.** For every N ≥ 3 there is a graph with the minimum 2N for perfect matchings and N for circuits.

**Most of this was already in print.** The graphs, and the main step for the example and its larger relatives, are in **S. Norine and R. Thomas, *Minimally non-Pfaffian graphs*** (2008). In the proof of their Theorem 3.3 they show that no smaller non-empty set of perfect matchings covers every edge an even number of times. With their Theorem 3.2 this refutes the first conjecture at once. That it does so is not said in the places we read. This page adds:

- the link between the two papers;
- the exact minimum for all graphs of the family of Norine and Thomas (for the graphs as in the picture it follows from their paper), and so the list of all values that occur;
- the version with circuits (the second conjecture);
- a direct proof, and a proof in Lean 4 for the first conjecture.

![Left: a graph with 12 vertices: a pentagon u1 to u5, five vertices v1 to v5 joined to the u with the same number, and two vertices w1 and w2 joined to all v. Right: its ten perfect matchings in two rows of five, the upper row with sign plus and the lower row with sign minus.](picture.svg)

> **Status (24 December 2026):** settled, both conjectures are false. Proved by hand ([PROOF.md](PROOF.md)). For the first conjecture the graphs with n = 5, 7, 9, … below are also **proved in Lean 4** ([lean/](lean/)), so a computer has checked every step of that part. An AI session found the counterexamples by a random search, and then found the same graphs in the paper of Norine and Thomas. The directing session confirmed the cases n = 3, 5, 7, 9 with its own program. Another AI session (also a Claude model) refereed the page on 24 December 2026. It derived every step again, found no error in the proofs, compared the Lean statement with the paper of 1991, and computed both minima for all graphs G(k, M) with k = 2, 3, 4, 5 with its own program. It added the remark on near bipartite graphs, which no other session has checked. No human expert has checked the page. Some works that we could not read may contain an earlier remark, see [prior work](#prior-work).

## Signs, and what "intractable" means

A *perfect matching* is a set of edges such that every vertex is in exactly one of them. Little and Rendl call it a 1-factor.

**The sign.** Give every edge a direction. Write the edges of a perfect matching in a row, each from its tail to its head. Then all vertices of the graph stand in this row. Do the same with a second perfect matching. If the second row can be made from the first by an even number of exchanges of two vertices, then the two perfect matchings have the same sign, otherwise opposite signs. The order in which the edges are written does not matter, because moving one edge past another one takes an even number of exchanges. The first one gets the sign plus.

**Why signs?** If all signs are equal, then the number of perfect matchings can be computed quickly, by a determinant. This is a method of P. W. Kasteleyn. It works for every planar graph, but not for every graph.

**Contradiction.** If the direction of one edge is reversed, then all perfect matchings with this edge change their sign. Now let S be a set of perfect matchings such that

- (a) every edge is in an even number of members of S, and
- (b) an odd number of members of S have the sign minus.

Then every reversal changes an even number of signs in S. So (b) stays true for all directions. The number of members of S is even, because each vertex is in one edge of each member. So the signs in S are never all equal, and the graph is not Pfaffian. Little and Rendl call S *intractable*. Little proved in 1973 that every non-Pfaffian graph has such a set.

**The smallest example.** The graph K_{3,3} has three vertices on each side, and all nine edges between the sides. It has six perfect matchings, one for each order of three things. Every edge is in two of them, and three are even and three are odd orders. So all six together are intractable.

## The example with 12 vertices

Take a pentagon u_1 u_2 u_3 u_4 u_5, vertices v_1, …, v_5, and two vertices w₁, w₂. Join each v_i to u_i, to w₁ and to w₂. The same can be done with a circuit of n vertices, for any odd n ≥ 5. The graph has 2n + 2 vertices and 4n edges.

**The perfect matchings.** The vertex w₁ must go to some v, and w₂ to another one. The other v's have no choice left: each goes to its own u. Two u's remain, and they must be neighbours on the circuit, say u_i and u_{i+1}. So w₁ and w₂ go to v_i and v_{i+1}, in one of the two orders. This gives M_i (w₁ to v_i) and M_i′ (w₁ to v_{i+1}). There are exactly 2n perfect matchings.

**Property (a) allows only all or nothing.** Let S be a set with property (a).

- The edge u_i u_{i+1} is only in M_i and M_i′. So S contains both of them or none.
- The edge w₁ v_i is only in M_i and M_{i−1}′. So S contains both of them or none.

Going once around the circuit, we see that S is empty or contains all 2n. The set of all 2n has property (a): the edges u_i u_{i+1}, w₁ v_i and w₂ v_i are in two of them, and u_i v_i is in 2n − 4.

**Property (b).** Direct all edges at w₁ and w₂ away from w₁ and w₂. If v_i and v_{i+1} are exchanged in the row for M_i, then we have a row for M_i′. This is one exchange. So M_i and M_i′ have opposite signs, and exactly n of the 2n signs are minus. As n is odd, the set is intractable.

So the only intractable set has 2n members. For n = 5 these are ten. This refutes the first conjecture. In the picture the edges are directed from the w's to the v's, from the u's to the v's, and from u_i to u_{i+1}. ∎

For n = 3 the same graph has the minimum 6. It is K_{3,3} with one vertex replaced by a triangle. For even n the number of minus signs is even, and the graph has no intractable set.

## What was asked

**C. H. C. Little and F. Rendl**, *Operations preserving the Pfaffian property of a graph*, Journal of the Australian Mathematical Society (Series A) 50 (1991), 248–257, [doi:10.1017/S1446788700032730](https://doi.org/10.1017/S1446788700032730) (free). After three examples of non-Pfaffian graphs, each with an intractable set of six 1-factors (K_{3,3}, the Petersen graph and a graph with 12 vertices):

> "Conjecture 1. In any non-Pfaffian graph the cardinality of a minimum intractable set of 1-factors is 6."

> "Conjecture 2. In any non-Pfaffian graph the cardinality of a minimum intractable set of alternating circuits is 3."

An *alternating circuit* is a circuit that consists of the edges in which two perfect matchings differ. It counts as minus ("clockwise even") if these two have opposite signs. A set of alternating circuits is intractable if every edge is in an even number of them and an odd number of them are minus.

## The answer

Norine and Thomas define a graph G(k, M) for a cycle with 2k + 1 vertices and a matching M of this cycle. For M empty it is the graph above with n = 2k + 1. For each edge {i, i + 1} of M, the three edges u_i u_{i+1}, v_{i+1} w₁ and v_i w₂ are removed, and the two edges u_i v_{i+1} and v_i u_{i+1} are added.

**Theorem.** Let N = 2k + 1 − |M| ≥ 3. In G(k, M) the smallest intractable sets of perfect matchings have exactly 2N members, and the smallest intractable sets of alternating circuits have exactly N members.

| graph | vertices | edges | perfect matchings | smallest set of perfect matchings | smallest set of circuits |
|---|---|---|---|---|---|
| k = 2, M with two edges (called *cubeplex*) | 12 | 18 | 10 | 6 | 3 |
| k = 2, M with one edge | 12 | 19 | 12 | **8** | **4** |
| k = 2, M empty (the picture) | 12 | 20 | 10 | **10** | **5** |
| k = 3, M with one edge | 16 | 27 | 20 | **12** | **6** |
| k = 3, M empty | 16 | 28 | 14 | **14** | **7** |
| k, M empty | 4k + 4 | 8k + 4 | 4k + 2 | **4k + 2** | **2k + 1** |

In every non-Pfaffian graph the minimum for perfect matchings is even and at least 6, and the minimum for circuits is at least 3. So every possible value occurs.

The first graph of the table is the third example of Little and Rendl.

**The idea for general M.** An edge of M joins two of the indices to one block. There are N blocks. Each perfect matching has a *type*: one of N places on the cycle and one of two orders for w₁ and w₂. Property (a) says that the numbers of members of the 2N types are all even or all odd. The sign depends only on the type, and an odd number of the types have a minus sign. So an intractable set needs a member of each type. One member of each type is enough, if the choices inside the blocks are made well.

**Where the conjectures are true.** Both are true for bipartite graphs and for near bipartite graphs. (A graph is near bipartite if it is not bipartite, every edge is in a perfect matching, and two edges can be removed such that the rest is bipartite and every edge of the rest is in a perfect matching of the rest.) This follows from theorems of Little (1975) and of Fischer and Little (2001), see [PROOF.md](PROOF.md), Section 9.

**Not answered.** Is there a counterexample with fewer than 12 vertices? About 181,000 random non-Pfaffian graphs with 10 vertices, reduced until no edge could be removed, all had the minimum 6. This is weak evidence: the same program also found the minimum 6 in all of about 55,000 graphs with 12 vertices, and so it missed the counterexamples that exist there.

## What is known and what is added

- **From Little and Rendl (1991):** the definitions and the two conjectures. The criterion with intractable sets is from Little (1973), and the method of signs is from Kasteleyn.
- **From Norine and Thomas (2008):** the graphs G(k, M); that they are non-Pfaffian (Theorem 3.2); that every graph obtained by removing an edge is Pfaffian (Theorem 3.3); and, inside the proof of Theorem 3.3, the list of all perfect matchings for M empty and the fact that no smaller non-empty set of them has property (a). Their paper and the survey of Thomas do not mention the paper of 1991 or the word "intractable". But the paper thanks Charles Little, an author of the two conjectures, for comments on an earlier version. So the authors may have known the link. They answer another conjecture, which Little had made in a private communication (the survey names Fischer and Little): that K_{3,3}, the Petersen graph and two graphs with 12 vertices are the only minimal non-Pfaffian graphs.
- **From Little (1975) and Fischer and Little (2001):** the theorems on bipartite and near bipartite graphs, and the sets of six perfect matchings for the three graphs in these theorems.
- **Added here:** see the list at the top, and the remark on bipartite and near bipartite graphs. For somebody who knows both papers, the first conjecture is refuted in two lines.

## Prior work

- C. H. C. Little, *Kasteleyn's theorem and arbitrary graphs*, Canadian Journal of Mathematics 25 (1973), 758–764.
- C. H. C. Little, *A characterization of convertible (0,1)-matrices*, Journal of Combinatorial Theory, Series B 18 (1975), 187–208, [doi:10.1016/0095-8956(75)90048-9](https://doi.org/10.1016/0095-8956(75)90048-9).
- S. Norine, R. Thomas, *Minimally non-Pfaffian graphs*, Journal of Combinatorial Theory, Series B 98 (2008), 1038–1055, [doi:10.1016/j.jctb.2007.12.005](https://doi.org/10.1016/j.jctb.2007.12.005). We read the [authors' copy](https://thomas.math.gatech.edu/PAP/minnonpfaf.pdf).
- R. Thomas, *A survey of Pfaffian orientations of graphs*, International Congress of Mathematicians 2006, vol. III, 963–984. It has the same graphs in Section 9.
- I. Fischer, C. H. C. Little, *A characterisation of Pfaffian near bipartite graphs*, Journal of Combinatorial Theory, Series B 82 (2001), 175–222, [doi:10.1006/jctb.2000.2025](https://doi.org/10.1006/jctb.2000.2025), [arXiv:math/0002062](https://arxiv.org/abs/math/0002062).

**The search (24 December 2026).** We found no statement that the two conjectures are settled in these places: the paper of Norine and Thomas and the survey; S. Norine, *Matching structure and Pfaffian orientations of graphs*, thesis, Georgia Institute of Technology, 2005 ([free](https://repository.gatech.edu/handle/1853/7232)), which announces the infinite family on page 10 and cites the paper of 1991 only for another theorem; M. H. de Carvalho, C. L. Lucchesi and U. S. R. Murty, *On the number of dissimilar Pfaffian orientations of graphs* (2005), by a search for words; C. H. C. Little, F. Rendl and I. Fischer (2002) and Fischer and Little (2001); M. Abreu, D. Labbate, F. Romaniello and J. Sheehan, *Even orientations and pfaffian graphs* (2022), which quotes the definition from the paper of 1991 but not the conjectures; the arXiv papers 2603.00334, 2610.29817 and 2611.00468 on Pfaffian graphs, by a search for words; the list in zbMATH of 20 papers that cite Little and Rendl and of 11 that cite Norine and Thomas, by titles and the reviews that are free; the lists of papers in OpenCitations that cite these two; DataCite; public lists of recent proofs made with AI; one extended web search; and two code searches on GitHub ("intractable" with "1-factors", Pfaffian and conjecture: no file; "Little" with "Rendl" and Pfaffian: 31 files, by their names word lists, lists of arXiv papers and other unrelated files, of which we opened two).

**Not read.** We could not get the text of these three works. An earlier remark on the conjectures may be in one of them, most likely in the first or the last:

- A. A. A. Miranda, C. L. Lucchesi, *Matching signatures and Pfaffian graphs*, Discrete Mathematics 311 (2011), 289–294, [doi:10.1016/j.disc.2010.10.014](https://doi.org/10.1016/j.disc.2010.10.014);
- M. H. de Carvalho, C. L. Lucchesi, U. S. R. Murty, *A generalization of Little's theorem on Pfaffian orientations*, Journal of Combinatorial Theory, Series B 102 (2012), 1241–1266, [doi:10.1016/j.jctb.2012.07.004](https://doi.org/10.1016/j.jctb.2012.07.004);
- C. L. Lucchesi, U. S. R. Murty, *Perfect Matchings. A Theory of Matching Covered Graphs*, Springer, 2024, [doi:10.1007/978-3-031-47504-7](https://doi.org/10.1007/978-3-031-47504-7).
  The review of this book in zbMATH names the paper of 1991 for a theorem on bricks and braces, and it does not mention the conjectures.

We also have not read the papers of Kasteleyn and the two papers of Little (1973 and 1975). Their theorems are quoted here from the papers of Little and Rendl and of Fischer and Little.

**Not searched:** Crossref.

## Checking

```sh
sh check.sh             # about a second, needs Python 3
```

[check.py](check.py) finds all perfect matchings by exhaustive search and works with integers only. For M empty and n = 3, 5, …, 13 it finds all sets with property (a) and the signs for five choices of directions. For k = 2 and 3 and all M, and for k = 4 with at most one edge in M, it goes through all sets with property (a) and finds the smallest intractable ones. For k = 2 and 3 it also finds the smallest intractable sets of circuits. For all M up to symmetry and k = 2, …, 5 it tests the statements of Sections 3 to 7 of the proof. It tests the three sets of six perfect matchings that are used for near bipartite graphs. At the end, six false statements must be recognised as false ("planted errors" in [check.out](check.out)). [picture.py](picture.py) draws the picture. The folder [lean/](lean/) has the proof for M empty and the first conjecture in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only. The case of general M and the second conjecture are not in Lean. The program for the random graphs is not included.

## Use of AI

The search for counterexamples, the proof, the programs, the picture, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Little and Rendl for the conjectures, and Norine and Thomas for the graphs and the main step.
