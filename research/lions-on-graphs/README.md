# Sometimes lions must move together: a small graph for an open question on lions and contamination

**In short.** Some lions walk on a graph and clean it. Dirt spreads back along the edges. D. Bertschinger, M. M. Reddy and E. Mann (2022) asked: if k lions can clean a graph without ever sharing a vertex, can k lions also do it when only one of them moves at a time? They expected that the answer is no. It is no, and small graphs show it:

- **On the graph K_{2,3}, with 5 vertices, two lions can clean everything in three steps.** They never share a vertex. But both have to move in the same step. If only one lion moves per step, two lions never succeed, and three are needed.
- **The same happens for every number k ≥ 2 of lions,** on a graph with k + 3 vertices: the complete graph without the edges of a triangle and without one more edge that has no vertex in common with the triangle.

![Four pictures of the graph K 2,3. Lions start on x and 1, go to 2 and y, then to x and 3, then to 1 and y. The clean set grows from two to three, four and five vertices.](picture.svg)

> **Status (24 December 2026):** true. The proof is by hand ([PROOF.md](PROOF.md)). The theorem is also **proved in Lean 4** for every k ≥ 2 ([lean/](lean/)), so a computer has checked every step of a proof of it; the directing session compared the rules of the game in Lean with those of the paper. It was found and written by an AI session. A complete computer search confirms the theorem for k = 2, 3, 4, 5. For K_{2,3} a second program, written by another AI session, gives the same answer. A further AI session (also a Claude model) refereed the proof and this page on 24 December 2026. It proved the theorem on its own before it read the proof, found every step right, and confirmed the computed statements with its own programs. Its corrections to the text are included. No human expert has checked the proof. We found no earlier answer in the places searched. The question is quoted from the conference paper of 2022. We have not read the journal version of 2023, and an answer could be there, see [prior work](#prior-work).

## The game

At the start the vertices with a lion are clean, all others are contaminated. We say *dirty*. In every step each lion stays or walks along an edge, all at the same time. Dirt spreads from a dirty vertex to all neighbours, with two exceptions. It does not get to a vertex on which a lion stands after the step. And it does not pass an edge along which a lion walks in this step. The lions want to make the whole graph clean.

A clearing is *polite* if at most one lion moves in each step. It is *non-stacked* if there are never two lions on the same vertex.

## The example by hand

The graph K_{2,3} has the vertices x, y on one side and 1, 2, 3 on the other side. Each of x, y is joined to each of 1, 2, 3. There are two lions.

| | lions on | clean | why |
|---|---|---|---|
| start | x, 1 | x, 1 | |
| step 1 | 2, y | 1, 2, y | 1 stays clean: only y is a danger, and a lion walks along the edge 1y. But x gets dirty again from 3. |
| step 2 | x, 3 | x, y, 2, 3 | 2 is guarded by the walk 2 → x, and y by the walk y → 3. But 1 gets dirty again from x. |
| step 3 | 1, y | all | only 1 was dirty. A lion goes there from x and guards x by this walk. |

**Why does it fail with one lion at a time?** A walking lion guards the vertex that it leaves. Here two such vertices have to be guarded at once. With one move per step only one vertex can be guarded in this way. The proof goes backwards from the end. Just before the last step, two lions would have to stand on x and y, with two of the vertices 1, 2, 3 already clean. Before the lions get there, only two kinds of positions are possible. Each of them can come only from the other one. So there is no way back to a start.

## What was asked

**Daniel Bertschinger, Meghana M. Reddy and Enrico Mann**, *Lions and Contamination: Monotone Clearings*, 18th Scandinavian Symposium and Workshops on Algorithm Theory (SWAT 2022), LIPIcs 227, paper 17, [doi:10.4230/LIPIcs.SWAT.2022.17](https://doi.org/10.4230/LIPIcs.SWAT.2022.17). Theorem 3.6 there says that a polite clearing with k lions can be turned into a non-stacked clearing with k lions. Then, on page 17:8:

> "Though we were unable to prove it, we believe that the converse of Theorem 3.6 is false, because the time taken by polite lions might be much higher when compared to clearings where multiple lions can be moved simultaneously, even when stacking is not allowed."

> "Open Question 2. Is the converse of Theorem 3.6 also true or are there graphs with a non-stacked clearing but no polite clearing?"

We read the question with the same number k of lions on both sides, as in Theorem 3.6. With enough lions every graph has a polite clearing.

The authors add that the converse is true for monotone clearings, in which a clean vertex never gets dirty again. So in every example some vertex has to get dirty again. In ours this happens to x and to 1.

## The answer

**Theorem.** Let k ≥ 2, and let G_k be the complete graph on k + 3 vertices without the three edges of a triangle and without one edge that has no vertex in common with the triangle. Then G_k has a non-stacked clearing with k lions, but no polite clearing with k lions. With k + 1 lions it has a polite clearing.

For k = 2 this is K_{2,3}. The other k − 2 vertices of G_k are joined to everything. A lion stays on each of them, and the last two lions play on K_{2,3}. The work is to show that polite lions cannot do better in some other way. The proof does this for all k at once, and it also covers polite lions that may share vertices.

**Computed, not proved by hand:** the comparison on all connected graphs with at most 5 vertices. Polite lions need more than non-stacked lions on exactly two of them: K_{2,3}, and K_{2,3} with one more edge between two of the vertices 1, 2, 3. So 5 is the smallest number of vertices.

## What is known and what is added

- **From the paper:** the rules, the two notions, Theorem 3.6, the question, and the belief that the converse is false.
- **Added:** the examples G_k and the proof.
- **Not answered:** how large the difference can be. In all our examples one more lion is enough for polite lions. We do not know a graph where polite lions need two more.

## Prior work

**A newer paper on the same game.** D. Kim, E. Woo and D. Shin, *Lions and Contamination: Trees and General Graphs*, [arXiv:2604.18949](https://arxiv.org/abs/2604.18949) (April 2026), compare the number of lions with the pathwidth of the graph, answer Open Question 1 of the paper, and show that a subgraph can need more lions than the whole graph. We read its introduction and its Sections 4 to 7. It uses polite lions only in the monotone case, and it does not speak about Open Question 2.

**The search (24 December 2026).** We found no earlier answer in these places:

- DataCite: all records since 2022 with the words "lions" and "contamination", and records that cite the paper;
- OpenCitations: it lists no citations, neither for the conference paper nor for the journal version;
- one extended web search for papers that cite the paper;
- our own list of results, and public lists of recent proofs made with AI.

**Not searched:** GitHub, zbMATH, Crossref.

**Not read.** There is a journal version: Computational Geometry 110 (2023), 101961, [doi:10.1016/j.comgeo.2022.101961](https://doi.org/10.1016/j.comgeo.2022.101961). We have not seen it. So we do not know whether the question is still there in the same words, or whether the authors answer it there. One hint: D. Kim, E. Woo and D. Shin (2026) quote Open Question 1 as an open question of the journal version.

## Checking

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

[lean/](lean/) has a proof in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only. It is shorter than the one in PROOF.md and gives a more general reason: if a graph has at least k + 3 vertices, and the pairs of vertices that are *not* joined contain no path with 4 vertices, then k polite lions always leave at least two vertices dirty. [lean/README.md](lean/README.md) explains the definitions and this proof. The comparison of all graphs with at most 5 vertices is not in Lean.

[check.py](check.py) plays the three steps for k = 2, …, 8. It searches all positions for k = 2, …, 5. For k = 2, 3, 4 it also tests the backward argument of the proof on all states and all polite steps. It tries all connected graphs with at most 5 vertices. Three changed situations must give the opposite answer; the output calls them "planted errors" ([check.out](check.out)). [picture.py](picture.py) draws the picture.

## Use of AI

The proof, the programs, the picture, the search and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Bertschinger, Reddy and Mann for the question and the definitions.
