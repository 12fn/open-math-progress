# If a graph and its complement are both hard to dominate, the graph has a large matching

**In short.** Some vertices of a graph *dominate* it if every other vertex is a neighbour of one of them. Let γ(G) be the smallest number of vertices that dominate the graph G, and let μ(G) be the largest number of edges that one can choose such that no two of them share a vertex. (Such a choice is called a *matching*.) Write G̅ for the complement of G: two vertices are joined in G̅ exactly if they are not joined in G. The following is a conjecture in a paper of D. Marcu (1993), which we know from its review:

(γ(G) − 1)(γ(G̅) − 1) ≤ μ(G) for every graph G.

**This is true.** We also show when there is equality.

- **Only one graph is sharp.** Equality holds for the 3 × 3 rook graph, where it says 2 · 2 = 4. The only other cases are graphs without edges, where it says 0 = 0.
- **Many vertices are needed.** On the way we get n ≥ 2(γ(G) − 1)(γ(G̅) − 1) for the number n of vertices. A classical theorem says n ≥ γ(G)γ(G̅). The new inequality is the stronger one if both numbers are at least 4, or if one is 3 and the other is at least 5.

![Three copies of the 3 × 3 rook graph: three cells that dominate it, two cells that leave one cell free, and a matching with four edges.](picture.svg)

> **Status (24 December 2026):** proved by hand ([PROOF.md](PROOF.md)). Both inequalities are also **proved in Lean 4** for all finite graphs ([lean/](lean/)), so a computer has checked every step of a proof. Two things are not in Lean: the statement about equality (except for the example), and the slightly sharper bound n ≥ 2pq + 2 in part 2 of the theorem below. Their proof uses a search over all graphs with nine vertices and four small cases that were done by SAT solvers. One AI session (a Claude model) found the proof and wrote this page. A further AI session (also a Claude model) refereed it on 24 December 2026. It went through every step again and found no error in the proof. It repeated the search and the four cases with its own programs, and it corrected statements of this page about earlier work. No human expert has checked the proof. We know the paper of 1993 only from its review. We found no earlier proof in the places searched, see [prior work](#prior-work).

## An example by hand

Take a board with 3 × 3 cells. The cells are the vertices. Two cells are joined if they are in the same row or in the same column, so a rook can go from one to the other in one move.

- **γ(G) = 3.** The three cells of a diagonal dominate the board. Two cells never do: they use at most two rows and two columns, so a row and a column are free, and the cell where these cross is not reached.
- **γ(G̅) = 3.** In the complement, two cells are joined if they are in different rows and in different columns. The three cells of the first row dominate it: a cell in another row is joined to the two of them that are in other columns. Again two cells are not enough. If they are in one row, the third cell of that row is not reached. The same holds for a column. If they are in different rows and columns, the cell in the row of the first and the column of the second is not reached.
- **μ(G) = 4.** There are nine cells, so a matching has at most four edges, and the picture shows four.

So (3 − 1)(3 − 1) = 4 = μ(G). This is equality.

For another example take a cycle with five vertices. It is its own complement, both domination numbers are 2, and 1 · 1 = 1 is less than μ = 2.

## What was asked

**D. Marcu**, *Note on the domination number of a graph*, Demonstratio Mathematica 26 (1993), 103–105, [doi:10.1515/dema-1993-0111](https://doi.org/10.1515/dema-1993-0111). The review in zbMATH ([482152](https://zbmath.org/482152)) writes β for the domination number and μ for the matching number. It says that the author proves

> "if β(G) ≥ 2 and β(G̅) ≥ 2 then β(G) ≤ μ(G̅)",

and conjectures

> "that (β(G) − 1)(β(G̅) − 1) ≤ μ(G)."

We have not read the paper itself. We know the conjecture only as the review states it, and we do not know whether the question is older. The review names no conditions on G, and none are needed.

## The answer

Put p = γ(G) − 1 and q = γ(G̅) − 1.

**Theorem.** For every graph G with n ≥ 1 vertices:

1. μ(G) ≥ pq. As G and G̅ can change places, also μ(G̅) ≥ pq.
2. n ≥ 2pq. If p, q ≥ 1, then even n ≥ 2pq + 2, except for the 3 × 3 rook graph (n = 9, p = q = 2). This sharper form and part 3 use the computer cases named in the status.
3. μ(G) = pq only for graphs without edges and for the 3 × 3 rook graph.

**The idea of the proof.** No p vertices dominate G. So any p vertices have a common neighbour in the complement. In the same way, any q vertices have a common neighbour in G. If we use both facts in turn, we find more and more different neighbours of a vertex, and at the end at least (q − 1)p + 1 of them in G. This is almost what we want. A matching with pq edges needs only p − 1 more.

By a theorem of Tutte and Berge, the size of a largest matching can be read off from a suitable set S of vertices: take the vertices of S out of the graph, so that it falls into separate pieces, the *components*. Then the size is |S| plus half the number of vertices of each piece, each half rounded down. Suppose that some components are single vertices. All neighbours of such a vertex are in S. If each of these vertices had very few non-neighbours in S, we could dominate G with p vertices: one of them, a few vertices of S, and half of each larger component. So one of them has enough non-neighbours in S as well. Its neighbours and non-neighbours together make S large enough.

If S is small compared with the number of components, a short count is enough. Otherwise the largest matching uses all vertices except at most one, so it has about n/2 edges, and we need that n is large. For p, q ≥ 3 this follows from counting common neighbours. For p = 2 we choose the vertices one after the other, always one that dominates as many of the remaining vertices as possible.

## Some values

| graph | n | γ(G) | γ(G̅) | (γ(G) − 1)(γ(G̅) − 1) | μ(G) |
|---|---|---|---|---|---|
| cycle with 5 vertices | 5 | 2 | 2 | 1 | 2 |
| 3 × 3 rook graph | 9 | 3 | 3 | 4 | 4 |
| 3 × 4 rook graph | 12 | 3 | 3 | 4 | 6 |
| 4 × 4 rook graph | 16 | 4 | 3 | 6 | 8 |
| Paley graph with 13 vertices | 13 | 3 | 3 | 4 | 6 |
| Paley graph with 17 vertices | 17 | 3 | 3 | 4 | 8 |

Among all graphs with at most nine vertices, the 3 × 3 rook graph is the only one with γ(G) ≥ 3 and γ(G̅) ≥ 3.

## What is known and what is added

- **Jaeger and Payan (1972)** proved γ(G)γ(G̅) ≤ n (F. Jaeger, C. Payan, *Relations du type Nordhaus–Gaddum pour le nombre d'absorption d'un graphe simple*, C. R. Acad. Sci. Paris Sér. A 274, 728–730). We cite this from memory. The proof is short, and we give one.
- **Payan and Xuong (1982)** studied the graphs with equality there ([doi:10.1002/jgt.3190060104](https://doi.org/10.1002/jgt.3190060104)). We have not read this paper. As far as we remember, the 3 × 3 rook graph is the only graph in their list for which both numbers are at least 3. If so, our case of nine vertices, which we do by a search, is part of their theorem.
- **Known tools:** a graph without isolated vertices has γ(G) ≤ n/2 (Ore) and γ(G) ≤ μ(G). The Tutte–Berge theorem describes the largest matchings.
- **Close to n ≥ 2pq (from memory):** J. P. Joseph and S. Arumugam proved γ(G) + γ(G̅) ≤ n/2 + 2 if neither graph has an isolated vertex, that is n ≥ 2(p + q). For p, q ≥ 2 our bound contains this. V. I. Arnautov (1974), C. Payan (1975) and L. Lovász (1975), in three separate papers, proved γ(G) ≤ n(1 + ln(d + 1))/(d + 1), where d is the smallest degree. If p, q ≥ 2, this bound and our Lemma 1, used for G or for G̅, give n ≥ 2pq + 2 at once, except for 50 pairs p ≤ q with q ≤ 11. So for large numbers n ≥ 2pq is neither hard nor close to the truth.
- **Not found elsewhere:** the proof of the conjecture, the inequality n ≥ 2pq, and the statement about equality.
- **Not answered:** how large μ(G) and n must really be if both domination numbers are large. We expect much more than pq. For n, the logarithmic bound above already shows this.

## Prior work

**The search (24 December 2026).** We found no proof and no counterexample in these places:

- zbMATH: the papers of the author with "domination" in the title; titles with "domination" and "complement"; titles with "domination", "matching" and "number";
- OpenCitations: no paper is listed as citing the paper of 1993. We went through the titles of 101 records that cite Payan and Xuong (1982);
- DataCite: records on domination numbers with complements, products, matching numbers and Nordhaus–Gaddum inequalities;
- one extended web search for papers that cite the source;
- our own list of results, and public lists of recent proofs made with AI.

Most hits were judged by title or review only. Not read, but close to the subject: the survey of Nordhaus–Gaddum relations by M. Aouchiche and P. Hansen (2013), and papers on domination in a graph and its complement by W. Goddard, M. A. Henning and others (1992) and by W. J. Desormeaux, T. W. Haynes and M. A. Henning (*Domination parameters of a graph and its complement*, 2018). DataCite lists no arXiv version of the survey or of the paper of 2018. **Not searched:** GitHub, Crossref, MathSciNet, and arXiv directly.

## Checking

```sh
sh check.sh                 # about five seconds; Python 3.9 and a C++ compiler
python3 equality_sat.py     # about 25 seconds; needs the package python-sat
```

[check.py](check.py) works with integers only. It tests the theorem and the degree bounds on all labelled graphs with up to six vertices and on some larger ones. It also goes through the short lists of cases in Section 3 of the proof. At the end four false statements must be recognised as false. [small_graphs.cpp](small_graphs.cpp) goes through all graphs with up to nine vertices. It prints every graph with equality and both domination numbers at least 2, and it finds one. The output of both is in [check.out](check.out). [equality_sat.py](equality_sat.py) does the four cases for the statement about equality, with its output in [equality_sat.out](equality_sat.out). The inequalities μ(G) ≥ pq and n ≥ 2pq do not need it. The referee session wrote a second encoding of the four cases. It assumes less: some vertex has exactly q + 1 neighbours in the complement, but this need not be the smallest number. A solver found all four impossible, and a separate small program checked the solver's proofs step by step. These files are not on this page. The Lean proof has no gaps (`sorry`) and uses the three standard axioms only. [picture.py](picture.py) draws the picture.

## Use of AI

The proof, the programs, the Lean files, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite the paper of D. Marcu (1993) for the question.
