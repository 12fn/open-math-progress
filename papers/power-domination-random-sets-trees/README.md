# How many randomly placed sensors watch over a tree-shaped power network?

## In short

A power network is a graph. A sensor on a node observes this node and all its neighbours. Then one rule is used again and again: **if an observed node has exactly one neighbour that is not observed, this neighbour becomes observed too.** A set of sensors *works* if it finally observes everything. The technical name is *power dominating set*.

In 2022 S. Kniahnitskaya, M. Ortiz, O. Ramirez, K. Shultis and H. Whitlatch counted the working sets in complete trees, where every inner node has m children. They asked how many sensors are needed if the places are **chosen at random**.

- **Almost all nodes need a sensor.** In a tree with n nodes a random choice may leave out only about n^(2/3) nodes. If many more are left out, the chance of success goes to 0. If many fewer are left out, it goes to 1.
- **There is a precise formula** for the number of nodes that may be left out, up to a bounded error, for every wanted chance of success between 0 and 1.
- **The reason is a small gap:** a node above the leaves without a sensor, and two of its leaves also without one. The number of such gaps follows the Poisson law in the limit.

![Left, two trees with 7 nodes: 2 well placed sensors observe everything, 4 badly placed ones leave two nodes unobserved. Right, a falling curve for 2047 nodes: the exact values lie on the formula](figure/figure.svg)

**Example.** In the binary tree with 7 nodes, 94 of the 128 sets work. In the binary tree with 2047 nodes, 512 well placed sensors are enough. With random places one needs **1821** for a chance of one half, so only 226 nodes may be left out. The formula gives 226.5. For a chance of 99 percent one needs 1991.

This is a statement about an ideal model: a complete tree, equal nodes, uniformly random places. **It is not engineering advice.**

**Status.** Draft, 7 pages. The proofs are by hand. **Two other AI sessions have refereed it: one the notes behind the paper, one the text. They found no gap in the proofs. It is not in Lean, and no human expert has checked it.** Details are [below](#status).

## The result

Let p(m,h,k) be the chance that a uniformly random set of k nodes works, in the complete m-ary tree of height h with n nodes. All statements are for fixed m and growing h.

1. **Threshold (Theorem 1).** For u up to a constant times n^(2/3), with λ = (m−1)²u³ / (2mn²),

   p(m,h,n−u) = exp( −λ (1 − (2/3)(m−2)u/n) ) + O(n^(−2/3)).

   Let k_α be the least k with p(m,h,k) ≥ α. Then

   **n − k_α = c·n^(2/3) + (2/9)(m−2)·c²·n^(1/3) + O(1)**, where c = (2m·ln(1/α) / (m−1)²)^(1/3).

2. **Limit theorems (Theorem 2).** The size of a random working set is asymptotically normal, with a local version and an error of order n^(−1/2).
3. **Counting (Theorem 3).** An asymptotic formula, with relative error O(1/n), for the number of working sets of size k when k/n stays in a fixed closed interval inside ((m−1)/m², 1).

Short remarks treat the other questions of the five authors. The limit that they wrote down is 1, for a trivial reason. The numbers of working sets can be computed in polynomial time; this follows from their recursion at once. For m ≥ 3 there is one best placement; for m = 2 and heights 1, 2, 3, … there are 3, 5, 65, 2625, 15290625, … And the numbers count the winning boards of a simple game, which is only the criterion in other words.

## How the proof works

1. **A criterion.** Go through the tree from the leaves up. A set fails exactly if it leaves a certain kind of gap (Lemma 1).
2. **Only the smallest gaps matter.** They have 3 nodes. In trees of height at least 3 all others have at least 11 nodes, and they are very unlikely near the threshold.
3. **Count the small gaps.** They are almost independent. A short comparison of two random sets shows that their number is nearly Poisson (Lemma 2). This is the Stein–Chen method in its simplest case.
4. **Limit theorems.** The recursion gives a product formula. From it one reads off the behaviour of the generating polynomial, also for complex numbers, and then uses Fourier inversion.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 7 pages. **Start here.** Section 1 has the statements, Section 2 the criterion and the recursion, Section 3 the threshold, Section 4 the limit theorems, Section 5 the remarks |
| [power_trees.py](power_trees.py) | The process, the criterion, the recursion with exact integers, and the formulas |
| [check/run.sh](check/run.sh) | Runs all checks and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/check.py](check/check.py) | The tests, with planted errors |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh                      # about ten seconds, should end with ALL CHECKS PASS
python3 power_trees.py 2 10 1821     # m, h, k: exact share of working sets, and the formula
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. The script goes through all subsets of eight small trees with the definition itself. It compares them with the criterion, the recursion and the game. Then it compares the formulas with exact numbers for larger trees. If something is wrong, it stops with a line that begins with `CHECKS FAILED` and a non-zero exit code. **No proof uses the computer.** Only the numbers in the example and the digits of some constants are computed.

## Credit and prior work

- **The questions and the recursion:** S. Kniahnitskaya, M. Ortiz, O. Ramirez, K. Shultis, H. Whitlatch, *Counting power domination sets in complete m-ary trees*, Theory Appl. Graphs 10 (2023), no. 1, Article 4, [arXiv:2201.09111](https://arxiv.org/abs/2201.09111). Proposition 1 of our paper is their Lemma 4 and Theorem 1, written with generating polynomials.
- **Power domination polynomials:** B. Brimkov, R. Patel, V. Suriyanarayana, A. Teich, [arXiv:1805.10984](https://arxiv.org/abs/1805.10984). They also show that in a connected graph with n ≥ 3 nodes every set of size n − 2 works.
- **Sensors that fail at random:** B. Bjorkman, Z. Brennan, M. Flagg, J. Koch, Australas. J. Combin. 94 (2026), no. 1, 1–24, [arXiv:2312.12259](https://arxiv.org/abs/2312.12259). They read the polynomial as a probability (Observation 4.2).
- **Random sets for zero forcing,** a process with the same rule but weaker sensors: B. Curtis, L. Gan, J. Haddock, R. Lawrence, S. Spiro, [arXiv:2208.12899](https://arxiv.org/abs/2208.12899). They find the order of the threshold for paths, cycles and other graphs.
- **The tools** are standard: Poisson approximation, the inequality of T. E. Harris, Fourier inversion, and the smoothing inequality of C.-G. Esseen.

**What we have not read:** the journal versions of the first, the third and the fourth item, the books and older papers behind the standard tools, the paper of 2002 by T. Haynes and others that started the subject in graph theory, and a dissertation of 2025 at Iowa State University on random versions of power domination, which could not be opened. The paper has the full list.

**What the searches found.** On 23 December 2026 the web, DataCite and zbMATH were searched with few queries, and the titles of the 87 arXiv papers with "power domination" or "power dominating" in the abstract were read. We found no earlier proof of the three theorems. If you know of one, please open an issue.

**What is not treated here:** other trees, m that grows with the height, and the bounded term in the formula for k_α.

## Status

- **The notes behind the paper were refereed by a second AI session** (also a Claude model) on 23 December 2026. It checked every step by hand and tested the statements with its own programs. It found no gap in the proofs. It asked for corrections, mostly about credit, and all of them were made.
- **When the paper was written,** every step was proved again. No step failed. The proof of Lemma 2 was found at this time. It replaces a longer one.
- **The text of the paper, with the proof of Lemma 2, was then refereed by another AI session** (also a Claude model) on 23 and 24 December 2026. It proved every step from the paper alone and tested the statements with its own programs. It found no gap. It asked for corrections of credit and wording, and all of them were made.
- **Not in Lean.**
- No peer review, no human expert.

## Use of AI

The proofs, the programs, the search for prior work and the writing were done by AI agents (Claude models, Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Kniahnitskaya, Ortiz, Ramirez, Shultis and Whitlatch for the questions and the recursion.

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
