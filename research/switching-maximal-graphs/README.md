# Friends, strangers, and leaving the group: can a best group always spare somebody?

**In short.** In a group of people, any two are friends or strangers. A part of the group may *switch*: each of its members becomes a stranger to all friends outside the part, and a friend to all strangers outside the part. Call the group *best* if no switching gives more friendships. S. Kozerenko (2015) asked whether every best group has a person who can leave so that the rest is again a best group. **No.** There is a best group of seven people in which nobody can leave.

- **Seven people are enough.** Put them on a ring. Neighbours are strangers, all others are friends. These are 14 friendships, and no switching gives more. If anybody leaves, 10 friendships remain, and a switching gives 11.
- **For which numbers of people does this happen?** Exactly for 7, 9, 11 and for every number from 13 on. For seven people the ring is the only example.
- **Even many people may have to leave.** There are arbitrarily large best groups in which more than 4% of the people have to leave before the rest is a best group again.

![Left: seven people on a ring, neighbours are strangers. Middle: after person 7 has left, there are 4 friendships between 1, 3, 5 and 2, 4, 6. Right: after 2, 4, 6 have switched, there are 5. Bottom: the numbers of people for which there is such an example.](picture.svg)

> **Status (24 December 2026):** settled, the answer is no. Proved by hand ([PROOF.md](PROOF.md)). For the examples with more than seven people the proof uses two small tables and one check over all sets of 16 vertices, all made by computer. The list of the numbers of people and the statement about 4% are also **proved in Lean 4** ([lean/](lean/)), so a computer has checked every step of a proof. That the ring is the only example with seven people is proved by hand and confirmed by a search over all graphs, but it is not in Lean. One AI session found the ring and an infinite family. The directing session confirmed the ring and an example with 14 people with its own program. A second AI session found the other results and wrote the proofs, the Lean proof and this page. A third AI session (also a Claude model) refereed the page on 24 December 2026. It derived every step again, found no error in the proofs, and confirmed the examples up to 22 vertices, the list for up to 12 vertices and the seven-vertex statement with its own programs. No human expert has checked the page. We found no earlier answer in the places searched, see [prior work](#prior-work).

## The example, by hand

Seven people 1, 2, …, 7 stand on a ring. Neighbours are strangers. So there are 7 pairs of strangers and 21 − 7 = 14 friendships.

**No switching helps.** Suppose that a part of k people switches. We may take k ≤ 3, because it makes no difference whether a part or the rest switches. There are k(7 − k) pairs between the part and the rest. Each person has only two strangers, so at most 2k of these pairs are strangers. This is at most half of the pairs: 2 of 6 for k = 1, 4 of 10 for k = 2, 6 of 12 for k = 3. A switching exchanges friends and strangers in these pairs. So the number of friendships does not grow.

**Nobody can leave.** By symmetry let person 7 leave. The others are now a row 1, 2, 3, 4, 5, 6, where neighbours are strangers. There are 5 pairs of strangers and 10 friendships. Let 2, 4 and 6 switch. Between 2, 4, 6 and 1, 3, 5 there are 9 pairs. All 5 pairs of strangers are among them, and 4 friendships. After the switching there are 5 friendships and 4 pairs of strangers. So the number of friendships grows from 10 to 11.

## What was asked

**Sergiy Kozerenko**, *On graphs with maximum size in their switching classes*, Commentationes Mathematicae Universitatis Carolinae 56 (2015), no. 1, 51–61, [doi:10.14712/1213-7243.015.105](https://doi.org/10.14712/1213-7243.015.105), [free PDF](http://dml.cz/dmlcz/144188). The picture with friends is also from this paper. Best groups are called *s-maximal graphs* there: the people are the vertices, the friendships are the edges. On page 59:

> "We do not know if every nontrivial s-maximal graph G contains a vertex v ∈ V(G) such that G − v is also s-maximal. However, we can prove the following result."

Then follows Theorem 3.14: there is such a vertex if some vertex has degree (n − 1)/2, where n is the number of vertices. This is the smallest degree that is possible in an s-maximal graph. Corollary 3.13 gives such a vertex for all s-maximal graphs without a Hamiltonian cycle. The paper does not explain "nontrivial", and it asks for no bound on n. It calls the graph without vertices s-maximal, so "nontrivial" may only exclude this graph. Our examples have at least seven vertices, so they answer the question in any case.

The problem behind this is from the thesis of J. Hage (*Structural aspects of switching classes*, Leiden, 2001): to characterize the graphs with the most edges in their switching class. We know the thesis only from the paper.

## The answer

We call an s-maximal graph *stuck* if it has at least one vertex and G − v is s-maximal for no vertex v.

**Theorem 1.** A stuck graph with n vertices exists exactly for n = 7, 9, 11 and for every n ≥ 13. For n = 7 the complement of the 7-cycle is the only one.

**Theorem 2.** For every k ≥ 1 there is an s-maximal graph with n = 7ᵏ vertices from which one has to delete at least 2n/49 vertices before an s-maximal graph is left.

**The other examples.** For odd n, begin with the ring 0, 1, …, 6 and add pairs of people x, y. All added people are friends of each other and of person 0. Each x is a friend of 1, 2, 3 and a stranger to 4, 5, 6. Each y is a friend of 4, 5, 6 and a stranger to 1, 2, 3. For even n ≥ 18 the same works if each person of the ring is first replaced by two friends. The signs are then a little different, see [PROOF.md](PROOF.md). For n = 14 the doubled ring itself is an example. For n = 16 take the numbers 0 to 15 on a circle, where two are strangers if their distance is 1, 3 or 8.

**Why there are none for the other numbers.** If nobody can leave, then everybody has clearly more friends than strangers. With few people this leaves so few strangers that a switching cannot help after somebody has left. This is half a page of counting.

**Why many have to leave.** Replace each person of the ring by a group of the same size. Then there are seven switchings after which the number of friendships is exactly the same as before. If a few people leave and the seven groups lose different numbers, one of these switchings gives an advantage. So all groups must lose the same number, or many people must leave. This can be repeated inside each group.

## What is known and what is added

- **From the paper:** the notion, the criterion that at least half of the pairs between any part and the rest must be friends, and the calculation with which Theorem 3.14 is proved. We use both. Proposition 3.2 of the paper says that a graph with n vertices is s-maximal if every degree is at least 3n/4 − 1. The counting that excludes the small numbers of vertices is of the same kind. With our bound for the degrees, this proposition, applied to the graph without the deleted vertex, already excludes 1 to 6, 8 and 10; only 12 needs slightly more care. The example does not contradict anything in the paper. A later paper has a result on deleting **two** vertices: V. Haponenko and S. Kozerenko, *On all-path convex, gated and Chebyshev sets in graphs*, Le Matematiche 80 (2025), no. 2, 661–678, [doi:10.4418/2025.80.2.8](https://doi.org/10.4418/2025.80.2.8), Theorem 3.18. Let u and v be two vertices of an s-maximal graph G with n vertices, and let every vertex of G have exactly one nearest vertex in the set {u, v}. Then u and v are adjacent, both have the degree n/2, and G without u and v is s-maximal. This does not apply to our examples: in a stuck graph all degrees are larger than n/2, and the graphs of Theorem 2 have an odd number of vertices. From those, more than 4% of the vertices have to go.
- **Not found elsewhere:** the example, the list of the possible numbers of vertices, and Theorem 2.
- **Not answered:** the best constant in Theorem 2. Computations suggest that 4/21 may be true instead of 2/49 for these graphs, and other graphs may be better. Also open here: how many stuck graphs there are for 9 and more vertices, and how to recognize them.

This is a small answer to a side question of the paper.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- the source, read completely;
- zbMATH: the papers that cite the source. These are two versions of one paper by V. Jelínek, E. Jelínková and J. Kratochvíl on the difficulty of switching to few edges, and a paper of V. Haponenko and S. Kozerenko (2025, see above), of which we read the part on s-maximal graphs and searched the rest for the word "switching". It does not mention the question. Also the 33 papers with "switching classes" in the title and the papers since 2015 with "Seidel switching" in the title, all by title only;
- [arXiv 1603.00254](https://arxiv.org/abs/1603.00254), the free version of the paper by Jelínek, Jelínková and Kratochvíl, searched for the places that mention the source: they name other results of it, and not this question. The title is *On the hardness of switching to a small number of edges*. We have not read the journal version (Journal of Graph Theory 113 (2026), no. 2, 237–251, [doi:10.1002/jgt.70063](https://doi.org/10.1002/jgt.70063));
- OpenCitations: no paper is listed that cites the source;
- DataCite: records on switching classes, on Seidel switching and on switching-maximal graphs, and the records with the name of the author, mostly by title. Also records on the frustration index of signed complete graphs, which is another language for the same thing (strangers are negative edges);
- one extended web search;
- our own list of results, and public lists of recent proofs made with AI.

One code search on GitHub had two hits. One only cites the source, and the other was judged by its file name.

**Not searched:** Crossref, and the thesis of J. Hage.

## Checking

```sh
sh check.sh        # about 30 seconds, needs Python 3.10
sh check.sh all    # also all graphs with up to 8 vertices, needs g++
```

[check.py](check.py) uses whole numbers only. It checks the ring with the definition itself, all graphs with up to 6 vertices, and the examples for n = 7, 9, 11, 13, 14, 15, 16 and 18 over all sets of vertices. Then it checks the table and the formula from which all larger examples follow, and Theorem 2 for one level ([check.out](check.out)). At the end, five false statements must be recognised as false. [exhaustive.cpp](exhaustive.cpp) goes through all labelled graphs with up to 8 vertices ([exhaustive.out](exhaustive.out)). It finds 360 stuck graphs with seven vertices, and all of them are complements of a 7-cycle. For 8 vertices it finds none. The folder [lean/](lean/) has the Lean proof, without gaps (`sorry`) and with the three standard axioms only. [picture.py](picture.py) draws the picture.

## Use of AI

The examples, the proofs, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Kozerenko for the question.
