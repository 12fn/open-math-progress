# Remark: a graph known since 2009 answers two conjectures of 2012 on minimum semidefinite rank

**In short.** In 2012 Rachel Cranfill, Lon H. Mitchell, Sivaram K. Narayan and Taiji Tsutsui conjectured a simple test for graphs that can be described by vectors in dimension three (Conjectures 3.2 and 3.9 of their paper). **The two conjectures do not hold.** A counterexample has ten vertices, and it is **not new**: the graph was already printed, with the property that matters, in the thesis of Felix Arends (2009) and in a paper of Uijlen and Westerbaan (2014). A paper of Arends, Ouaknine and Wampler (2011) states the result of the thesis, without a picture of this graph. These texts are about another subject, the Kochen–Specker theorem in quantum physics. We found no place where the two subjects are connected.

**What this page adds is only this:**

1. the link between the known graph and the two conjectures;
2. a short proof by hand for **complex** vectors (the earlier papers work with real vectors, the conjectures are about complex Hermitian matrices);
3. the exact value of the minimum semidefinite rank of this graph, which is 4.

![The graph H: a cycle x1 to x8, a vertex u joined to x1, x2, x5, x6, and a vertex w joined to x3, x4, x7, x8](figure.svg)

*The graph H. The counterexample G is its complement: two vertices are joined in G exactly if they are not joined here. G has 29 edges.*

**The question in terms of vectors.** Give each vertex of G a vector, so that two vectors are perpendicular exactly if the two vertices are **not** joined in G, that is, if they are joined in the picture. The smallest dimension in which this is possible is the *minimum semidefinite rank* msr(G). If the picture has a cycle of length four, then dimension three is not enough (the paper proves this for graphs without duplicate vertices, a condition explained below). The conjecture says that nothing else can go wrong. The graph H has no cycle of length four, but dimension three is not enough for it.

**Dimension four is enough, and this can be checked by hand:**

| | | | |
|---|---|---|---|
| u = (−1, −2, 2, 1) | x1 = (0, −1, 0, −2) | x2 = (−3, 2, 1, −1) | x5 = (−2, −1, −2, 0) |
| w = (−1, 0, 0, 1) | x3 = (−1, −1, −2, −1) | x4 = (−1, 4, −1, −1) | x6 = (2, −2, −1, 0) |
| | x7 = (1, 1, 0, 1) | x8 = (−1, 2, −2, −1) | |

Exactly the 16 lines in the picture are pairs of perpendicular vectors. For example u · x1 = 2 − 2 = 0 and x1 · x2 = −2 + 2 = 0, but u · w = 1 + 1 = 2.

**Why three is not enough.** In dimension three the vectors x1, x2, x5, x6 lie in the plane perpendicular to u, and the others in the plane perpendicular to w. Describe each of them by its slope t in its plane. Going once around the cycle x1, x2, …, x8 multiplies the slope by $`1/c^4`$, where c is the cosine of the angle between the planes. But after one round one is back at x1. So c = 1, and the planes would be the same. The proof is in [PROOF.md](PROOF.md).

> **Checking status (23 December 2026):** short hand proof, with exact tests. The notes behind this page were refereed once, by a separate AI session. The ten-vertex example with its proof was found by that session, in answer to notes that used a larger graph. The search for prior work then showed that the graph is known. The hand proof was then checked by a second session, and the proof and the text of this page were refereed by a third one, with its own program for the vectors. Its corrections are made here. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** the graph and its key property for real vectors are known, see below. We found no earlier text that connects them with the two conjectures. GitHub was searched by name and key phrase on the same day, with no hit. A web search showed an extract of a GitHub issue on the other example below, the complement of the Heawood graph. We did not open it. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source of the conjectures

Rachel Cranfill, Lon H. Mitchell, Sivaram K. Narayan and Taiji Tsutsui, [*Induced trees, minimum semidefinite rank, and zero forcing*](https://doi.org/10.2140/involve.2012.5.411), Involve 5 (2012), no. 4, 411–420.

> **Conjecture 3.2** (p. 414). Let G be a connected graph with no duplicate vertices. Then msr(G) ≤ 3 if and only if $`C_4`$ is not a subgraph of $`\overline G`$.

> **Conjecture 3.9** (p. 415). Suppose G is a connected graph without duplicate vertices. If OS(G) = 3, then msr(G) = 3.

Here msr(G) is the least rank of a positive semidefinite **Hermitian** matrix whose entries outside the diagonal are non-zero exactly at the edges of G (p. 413). Two vertices are duplicates if they have the same closed neighbourhood. OS(G) is the ordered subgraph number (pp. 413–414).

**What stands.** One half of Conjecture 3.2 is proved in the paper: if msr(G) ≤ 3, then the complement has no $`C_4`$. Nothing here contradicts the other results of the paper. We use Lemma 3.6 and Proposition 3.7. We did not referee the paper.

## The remark

**Proposition.** Let H be the graph in the picture and G its complement. Then G is connected and has no duplicate vertices, $`C_4`$ is not a subgraph of $`\overline G=H`$, OS(G) = 3, and **msr(G) = 4.** So both conjectures do not hold.

## Where the graph comes from

- **Felix Arends,** *A Lower Bound on the Size of the Smallest Kochen-Specker Vector System in Three Dimensions*, MSc thesis, University of Oxford, 2009. **Figure 4.6 on p. 58, on the right, is the graph H.** The caption is: "The only two square-free graphs on 10 vertices for which no embedding was found." Proposition 14 on the same page: "The two graphs shown in Fig. 4.6 are not embeddable." The proof there is numerical. In the thesis a graph is *embeddable* if its vertices can be given different directions in real three-dimensional space so that joined vertices get perpendicular directions.
- **Felix Arends, Joël Ouaknine and Charles W. Wampler,** *On Searching for Small Kochen-Specker Vector Systems*, WG 2011, Lecture Notes in Computer Science 6986, extended version [arXiv:1111.3301](https://arxiv.org/abs/1111.3301), p. 5: "all square-free graphs with 9 or fewer vertices are embeddable, while there are only two distinct (up to isomorphism) unembeddable square-free graphs with 10 vertices [1]." Here [1] is the thesis.
- **Sander Uijlen and Bas Westerbaan,** *A Kochen-Specker system has at least 22 vectors (extended abstract)*, EPTCS 172 (2014), 154–164 ([arXiv:1412.8544](https://arxiv.org/abs/1412.8544)). **The middle graph on p. 162 is H.** The text there says: "For the second graph, we also have a similar direct proof." That proof is not printed in this version.

"Not embeddable" is stronger than what the conjectures need for real vectors: also vertices that are not joined may be perpendicular there. So **for real symmetric matrices the conjectures were already contradicted by these results.** The step to complex matrices needs an argument. That is the reason for the hand proof.

**Another known example.** The complement of the Heawood graph, with 14 vertices, comes from the Fano plane. F. Barioli, W. Barrett, S. M. Fallat, H. T. Hall, L. Hogben, B. Shader, P. van den Driessche and H. van der Holst, *Parameters related to tree-width, zero forcing, and maximum nullity of a graph*, J. Graph Theory 72 (2013), 146–177, Example A.20, state that its minimum semidefinite rank is 4 for real matrices. We know this example only from search extracts.

## What is not claimed

- The graph is not new, and that it cannot be realised by real vectors is not new.
- We say nothing about whether ten is the smallest possible number of vertices for the two conjectures. The lists above concern "embeddable" for real vectors, which is not the same as msr ≤ 3.
- We did not treat the other graph in Figure 4.6.
- We do not say which graphs have msr(G) ≤ 3.
- Li, Bright and Ganesh (IJCAI 2024, p. 1904) also tested graphs of this kind over the complex numbers by computer. They may well have tested this graph.

## Check it yourself

```sh
sh check.sh        # about a second, needs Python 3.9
```

Set `PYTHON` to choose an interpreter.

| Program | What it does |
|---|---|
| [check.py](check.py) | Compares [graph.txt](graph.txt) with the 16 edges read from Arends's figure, checks all conditions of the conjectures, computes OS(G) from the definition, checks the ten vectors and the rank 4, and tests the step t → t/c⁴ with exact complex numbers ([check.out](check.out)) |
| [figure.py](figure.py) | Draws the picture from the edge list |

## Not checked

- The edges of Arends's graph were read from the figure by eye, by two sessions. The middle graph in the paper of Uijlen and Westerbaan was compared by eye.
- The full version of the paper of Uijlen and Westerbaan (New Generation Computing 34 (2016), 3–23) was not read. It may contain the direct proof that is announced.
- The two conjectures were compared with the page images of the article, including the bar over G.

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Arends (2009), and Arends, Ouaknine and Wampler (2011), for the graph.
