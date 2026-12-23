# Chordal graphs and BQP completability: the bound 2 cannot be raised

**First, what was known.** This page answers a question from a preprint of 2020 on quadratic optimisation. In another language, that of *cut polytopes*, the question had been studied before. Barahona (1983) showed that two such polytopes can be described side by side if the graphs overlap in at most 3 nodes and these are all joined to each other. Chimani, Juhnke-Kubitzke, Nover and Römer ([arXiv 1903.01817](https://arxiv.org/abs/1903.01817), 2019) point out that the reason for this is lost from 4 nodes on, and ask for a description there. Kaparis, Letchford and Mourtos (*On cut polytopes and graph minors*, Discrete Optimization, 2023) describe the polytope of the first such case (Lemma 3). An overlap of 4 nodes there is an overlap of 3 here. **So the failure below is a known kind of fact in new clothes.** What we did not find in print is the small example and the complete answer for this question.

**In short.** Let $`x_1,\dots,x_n`$ be random numbers that are 0 or 1. We are told the probabilities of $`x_i=1`$ for all i, and of $`x_i=x_j=1`$ for *some* pairs i, j. The pairs form a graph. Suppose that the information is consistent on every group of nodes in which all pairs are known. Is there always one random choice of all the numbers that fits everything? If this is so for every such information, the graph is called *BQP completable*.

In 2020 Enrico Bettiol, Immanuel Bomze, Lucas Létocart, Francesco Rinaldi and Emiliano Traversi proved that such a graph must be chordal (every cycle of length at least 4 has a shortcut), and that a chordal graph is completable if any two of its maximal cliques share at most 2 nodes. They conjectured that all chordal graphs are completable.

**This does not hold. Exactly the graphs in their theorem are completable:** the chordal graphs in which any two maximal cliques share at most 2 nodes. So the bound 2 is sharp.

**The example, to be checked by hand.** Five numbers, all pairs known except 4, 5. Both descriptions below are consistent: for the block 1, 2, 3, 4 choose one of the rows 1000, 0100, 0010, 1111 at random, each with probability 1/4, and for the block 1, 2, 3, 5 one of 0001, 1100, 1010, 0110. They agree on $`x_1,x_2,x_3`$: each is 1 with probability 1/2, and each pair with probability 1/4.

| | $`x_4=1`$ | $`x_i=x_4=1`$ (i = 1, 2, 3) | | $`x_5=1`$ | $`x_i=x_5=1`$ (i = 1, 2, 3) |
|---|---|---|---|---|---|
| block 1, 2, 3, 4 | 1/4 | 1/4 | block 1, 2, 3, 5 | 1/4 | 0 |

- If $`x_4=1`$, then $`x_1=x_2=x_3=1`$. So this happens with probability at least 1/4.
- If $`x_5=1`$, then $`x_1=x_2=x_3=0`$. So this happens with probability at least 1/4.
- Together "all three equal" has probability at least 1/2. But the numbers for $`x_1,x_2,x_3`$ fix this probability: it is 1 − 3 · 1/2 + 3 · 1/4 = **1/4**. A contradiction.

> **Checking status (23 December 2026):** short hand proof, with an exact computer test. The notes behind this page were refereed once, by a separate AI session with its own programs. The verdict was "sound, but close to known work". The text of this page was then refereed once, by another AI session, and its corrections are included. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** see the first lines and [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md). GitHub issues were searched by topic on the same day, with nothing found. The code search did not answer.

## The source

E. Bettiol, I. Bomze, L. Létocart, F. Rinaldi and E. Traversi, [*Mining for diamonds — matrix generation algorithms for binary quadratically constrained quadratic problems*](https://optimization-online.org/wp-content/uploads/2020/04/7764.pdf), preprint, Optimization Online 7764, April 2020, p. 16:

> **Proposition 6 (Conjecture)** Chordal graphs are BQP completable.
>
> By combining this result with Proposition 4, we would get that a graph is BQP completable if and only if it is chordal. To the best of our knowledge, the conjecture stated above has not been studied yet. […] Our preliminary experiments seem to support the conjecture; see below.

The article appeared later in Computers & Operations Research (2022). We have not seen that text and do not know what it says at this point.

**What stands.** All proved statements of the preprint, among them Proposition 4 (not chordal: not completable), Proposition 5 and Corollary 1 (overlaps of at most 2). The example shows that Corollary 1 is best possible.

## What is proved

**Theorem.** A graph is BQP completable if and only if it is chordal and any two maximal cliques share at most 2 nodes. The second condition can be replaced by: it has no induced $`K_5`$ minus an edge.

The part "if", and the part about graphs that are not chordal, are due to the authors. The rest is in [PROOF.md](PROOF.md).

**For the optimisation method** this means: with blocks that overlap in 3 or more variables, the bound from the blocks can be strictly weaker than the bound from the whole matrix.

## What is not proved

- How large the difference of the two bounds can be, or how often it is seen in practice. The experiments of the authors are not affected.

## Check it yourself

```sh
sh check.sh        # about one second, needs Python 3.9
```

Set `PYTHON` to choose an interpreter. [check.py](check.py) checks the example with exact fractions and compares the two forms of the condition on all chordal graphs with up to 6 numbered nodes ([check.out](check.out)).

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Bettiol and others for the question, and the three papers on cut polytopes named above.
