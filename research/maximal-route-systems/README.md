# Which routes can be added to the shortest routes of a network?

**In short.** L. Nebeský (1994) wrote down five simple rules for a list of permitted routes in a network. The list of all shortest routes always satisfies them. Can this list be made longer without breaking a rule? In a *bipartite* network it cannot. (Bipartite means: the crossings can be coloured with two colours such that every street joins different colours.) Nebeský conjectured that in every other network it can. **This is false.**

- **Six crossings are enough.** Colour one crossing violet, two blue and three orange, and join any two crossings of different colours. This network is not bipartite, but no route can be added to its shortest routes.
- **There are counterexamples of every size from 6 on.** For at most 5 crossings the conjecture is true; this was checked by a computer program for all such networks, not proved by hand.
- **For networks of this kind the answer is complete.** Take three or more colours. No route can be added exactly if at most one colour has only one crossing and at most two colours have fewer than three.

![Left: the network with one violet, two blue and three orange vertices; vertices of different colours are joined. Right: if the route a, d, x were added, the rules would give the route z, a, d, a, y, which visits a twice.](picture.svg)

> **Status (24 December 2026):** settled, the conjecture is false. Proved by hand ([PROOF.md](PROOF.md)). The counterexamples of every size from 6 on are also **proved in Lean 4** ([lean/](lean/)), so a computer has checked every step. One AI session found a counterexample with six vertices by a search over all small graphs. A second one (also a Claude model) checked it, found the simpler example above and the general theorem, and wrote this page. A third AI session (also a Claude model) refereed the page on 24 December 2026. It derived every step again, found no error in the proofs, confirmed the table and Theorems 2 and 3 on small graphs with its own program, and compared the Lean statements with the paper. No human expert has checked the page. We found no earlier answer in the places searched, but three papers on related subjects could not be read, see [prior work](#prior-work).

## The rules

Think of a street network with crossings. A company keeps a list of permitted routes. A route is a sequence of crossings, each joined to the next by a street, and **it never visits a crossing twice**. A single crossing also counts as a route. The rules are:

1. Every single street is a permitted route.
2. Every permitted route may be driven backwards.
3. One may stop one crossing earlier.
4. If a permitted route passes u and later v, then the part from u to v may be replaced by any permitted route from u to v. The result is again on the list, so it must not visit a crossing twice.
5. From every crossing there is a permitted route to every other one.

Rule 4 is the strong one. It makes most lists impossible. For example, "all routes" breaks it already in a triangle a, b, c: in the route a, b, c replace b, c by the route b, a, c. The result a, b, a, c visits a twice.

The list of all shortest routes satisfies all five rules. If a part of a shortest route is replaced by another shortest one, the total length stays the same.

**A network where a route can be added:** the triangle a, b, c. The shortest routes are the single crossings and the three streets, in both directions. One may add the route a, c, b and its reversal.

**A network where nothing can be added:** the square a, b, c, d. Suppose a, b, c, d is on the list. The route a, d, c is a shortest one. Replace a, d in it by a, b, c, d. The result a, b, c, d, c visits c twice.

The second argument works in every bipartite network. This is Nebeský's Theorem 3.

## What was asked

**Ladislav Nebeský**, *Route systems of a connected graph*, Mathematica Bohemica 119 (1994), 407–414, [doi:10.21136/MB.1994.126114](https://doi.org/10.21136/MB.1994.126114) (free). In the paper, S(G) is the set of all shortest paths of the graph G. A set of paths that satisfies the five rules is called a *route system*. It is *maximal* if it is not a proper part of another route system. The paper ends with:

> "**Conjecture.** Let G be a connected graph. Then S(G) is a maximal route system on G if and only if G is bipartite."

The direction "if" is Theorem 3 of the paper. For the other direction the paper proves one case, Theorem 4: if G has exactly one shortest path between any two vertices and is not a tree, then S(G) is not maximal.

## The counterexample by hand

The vertices are d (violet), a, b (blue) and x, y, z (orange). Vertices of different colours are joined. We write routes without commas. The shortest routes are the single vertices, the 11 edges, and all routes of three vertices whose ends have the same colour, such as z a x.

**The network is not bipartite,** because a, d, x is a triangle.

**Suppose that a d x is permitted.**

- In z a x replace a x by a d x: z a d x. Stop earlier: **z a d** is permitted.
- Backwards, x d a is permitted. In x a y replace x a by x d a: x d a y. Leave out the first vertex (rules 2 and 3): **d a y** is permitted.
- In z d y replace z d by z a d: z a d y. Then replace d y by d a y: **z a d a y**. This visits a twice, which is impossible.

This argument uses only that a and d are neighbours and not orange, and that there are three orange vertices. So no route of three vertices with different colours can end in an orange vertex. The only other possibility is a x d or b x d, up to the direction. In a d b replace a d by a x d: a x d b. So x d b is permitted. Backwards it ends in the orange vertex x, which is impossible.

**Longer routes.** Let u v w t be permitted. Then u v w is permitted, so u and w have the same colour by what we have just proved. So u t w is a shortest route. Replace u t in it by u v w t: u v w t w visits w twice. So no route with four vertices is permitted, and by rule 3 no longer one.

So only the shortest routes are left. ∎

## The general theorems

**Theorem 1.** For every n ≥ 6 there is a connected graph with n vertices that is not bipartite and for which S(G) is a maximal route system. One example has colour classes with 1, 2 and n − 3 vertices.

A *complete multipartite* graph is a graph as above: the vertices are divided into parts, and two vertices are joined exactly if they lie in different parts.

**Theorem 2.** Let G be a complete multipartite graph with at least three parts. Then S(G) is a maximal route system if and only if at most one part has exactly one vertex and at most two parts have one or two vertices.

So it is maximal for the part sizes (1, 2, 3), (2, 2, 3), (1, 3, 3), (3, 3, 3) and (1, 2, 3, 3). It is not maximal for (1, 1, r), (1, 2, 2) and (2, 2, 2).

**Theorem 3.** Let G be a connected graph with at least two vertices. Then S(G) is a maximal route system on G if and only if S(B) is a maximal route system on B for every block B of G.

A *block* is a largest connected part that does not fall apart if one of its vertices is removed. Theorem 3 gives many more counterexamples: glue K(1, 2, 3) and bipartite graphs together at single vertices.

**All small graphs.** A program went through all connected graphs with up to 7 vertices.

| vertices | connected graphs | not bipartite | of these, S(G) maximal |
|---|---|---|---|
| 3 | 2 | 1 | 0 |
| 4 | 6 | 3 | 0 |
| 5 | 21 | 16 | 0 |
| 6 | 112 | 95 | 2 |
| 7 | 853 | 809 | 40 |

So, by this computation, the conjecture is true for at most 5 vertices. The two graphs with 6 vertices are K(1, 2, 3), with 11 edges, and the graph that is left if the edge dx is removed from it.

## What is known and what is added

- **From the paper:** the rules, the conjecture and Theorems 3 and 4 quoted above. They stand.
- **Not found elsewhere:** the counterexamples and Theorems 1 to 3 of this page. Theorem 3 is a routine step.
- **Not answered:** which graphs in general have a maximal S(G).

This is a small answer to the last question of a paper with other main results.

## Prior work

**The search (24 December 2026).** We found no answer in these places:

- zbMATH: the reviews of the papers of L. Nebeský on shortest paths, as far as zbMATH shows them (for four papers, of 2000 to 2007, it does not); papers with "route systems" in the title; and later papers that have this source in their reference list. The last search gave one paper, H. M. Mulder and L. Nebeský, *Guides and shortcuts in graphs*, Discrete Mathematics 313 (2013), 1897–1907, [doi:10.1016/j.disc.2012.09.022](https://doi.org/10.1016/j.disc.2012.09.022). We could **not** read the paper itself. Its [summary](https://hdl.handle.net/1765/72723) names signpost systems and step systems (sets of triples of vertices, not of paths) and results on cycles, spanning trees and Hamiltonian cycles. It does not mention route systems;
- the first paper on the subject, L. Nebeský, *Route systems and bipartite graphs*, Czechoslovak Mathematical Journal 41 (1991), 260–264, [doi:10.21136/CMJ.1991.102457](https://doi.org/10.21136/CMJ.1991.102457), and M. Changat and H. M. Mulder, *Route systems on graphs*, Mathematica Bohemica 126 (2001), 607–612, [doi:10.21136/MB.2001.134203](https://doi.org/10.21136/MB.2001.134203). Both were read in full. The second one cites the source, but neither of them treats the conjecture;
- OpenCitations: no paper is listed as citing the source;
- DataCite: ten searches with the names of the authors and words of the subject;
- one extended web search with the words of the conjecture. It led to a paper of 2026, *Step Systems on Graphs* ([doi:10.1007/s10013-026-00808-8](https://doi.org/10.1007/s10013-026-00808-8)). According to the search result it contains a similar statement about another object, that a graph is bipartite exactly if its step system is a maximal signpost system. According to its summary the paper shows that one of eight axioms of Nebeský is not needed, and it characterizes the step systems of bipartite graphs and of other classes. We could **not** read this paper, and we found no preprint of it. Two preprints of 2026 on related subjects ([arXiv:2604.07115](https://arxiv.org/abs/2604.07115) and [arXiv:2609.30035](https://arxiv.org/abs/2609.30035)) were searched by words: route systems do not occur in them;
- our own list of results, and public lists of recent proofs made with AI.

**Three papers that we could not read** might say something about the question: the paper of Mulder and Nebeský (2013) and *Step Systems on Graphs* (2026), both named above, and L. Nebeský, *The interval function of a connected graph and road systems*, Discrete Mathematics 307 (2007), 2067–2073, [doi:10.1016/j.disc.2005.12.051](https://doi.org/10.1016/j.disc.2005.12.051). By its title the last one is the closest: a *road system* may be a kind of route system. Five papers are listed as citing it, none of them, by title, on our question. **Not searched:** GitHub and Crossref.

## Checking

```sh
sh check.sh          # about two seconds, needs Python 3.9
python3 check.py 7   # the table up to 7 vertices, about three seconds
```

[check.py](check.py) uses no rounding and no packages. For K(1, 2, 3) it takes each of the 468 paths that are not shortest and applies the rules until a vertex is visited twice. It repeats every step of the proof by hand. Then it goes through all connected graphs with up to 6 vertices. If S(G) is not maximal, it builds a larger route system and tests all five rules directly. Theorem 2 is tested for all part sizes with up to 9 vertices, and Theorem 3 for all graphs with up to 6 vertices ([check.out](check.out)). At the end, false statements must be recognised as false ("planted errors" in the output).

The folder [lean/](lean/) has a proof in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only: Theorem 1, the direction "if" of Theorem 2, that S(G) is a route system for every connected graph, and Theorem 3 of the paper. The direction "only if" of Theorem 2, Theorem 3 of this page and the table are not in Lean. [picture.py](picture.py) draws the picture.

## Use of AI

The examples, the proofs, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite L. Nebeský for the rules and the question.
