# The domination game on large king graphs

## In short

Two players take turns to place chess kings on an empty n × n board. A king covers its own square and all squares next to it. **Each new king must cover at least one square that was not covered before.** The game ends when the whole board is covered. One player, Dominator, starts and wants the game to be short. The other one, Staller, wants it to be long.

**How long is the game if both play as well as possible?** Dominator has a simple plan: cut the board into 3 × 3 blocks and place a king in the middle of each block. If n = 3k, there are k² blocks, so the game has at most 2k² − 1 moves. In a bachelor's thesis at Delft in 2024, J. Op de Beek found by computer that this is the exact length for n = 3, 6 and 9, and conjectured it for all n = 3k.

- **On large boards Dominator can do better.** For every n from 37 on, the game is shorter than the simple plan says. So the conjecture is false for n = 39, 42, 45, …
- **On small boards the formula is right wherever it could be checked.** It holds for all boards with both sides divisible by 3 that could be searched completely, for example 6 × 15 and 9 × 9. The proof of the failure needs much larger boards, from 37 × 37 on.
- **Between them it is open.** The first board where the formula fails has one of the sides 12, 15, …, 36, 39.

![Left: a 15 by 15 board after three rounds. Dominator has placed three kings in the centres of 3 by 3 blocks in odd rows and odd columns of blocks. Staller has placed three kings. Five hatched blocks in odd rows and columns of blocks are still untouched. Right: a 3 by 3 window around a point where four blocks meet has 4, 2, 2 and 1 squares in these blocks](figure/tiles.svg)

**Status.** Draft. Two separate AI sessions refereed the notes behind the paper, each with its own programs. A third session proved the main lemma again and wrote the paper. A fourth session refereed the text of the paper and asked for corrections. They have been made, and the corrected text has not been read again. Nothing is checked in Lean. No peer review, no human expert.

## An example by hand

Take a board with 3 rows and 6 columns, so two blocks. Dominator puts king 1 in the middle of the left block (row 2, column 2). Staller answers with king 2 in row 1, column 3. It covers only two new squares. The numbers show which king covered a square first:

```
1 1 1 2 . .
1 1 1 2 . .
1 1 1 . . .
```

Dominator puts king 3 in the middle of the right block (row 2, column 5), and the game is over after **3 = 2 · 2 − 1 moves**. Dominator cannot do better: one king is not enough, and Staller can always avoid finishing the game with king 2.

**Why does it change on large boards?** Staller must cover something new with every king, and this progress cannot be hidden. Dominator always takes the block with the fewest covered squares. Give each block without a Dominator king in its middle the weight 2^d, if d of its squares are covered. Then the total weight never falls from one move of Dominator to the next: Dominator removes a block of the smallest weight, and Staller then at least doubles the weight of another block, which was at least as large. At the start the total is the number of blocks. If the simple plan needed all its moves, there would be only one block left before the last move, with at most 8 covered squares, so with weight at most 256. **So with more than 256 blocks the last move is not needed.** This is the case n ≥ 51. A closer look at the first part of the game gives n ≥ 39.

## What is proved

Here $`\gamma`$ is the smallest number of vertices that dominate a graph, and $`\gamma_g`$ is the length of the game if Dominator starts.

| Statement | Proof |
|---|---|
| **King graph, every n.** With $`k=\lceil n/3\rceil`$, $`K=k^2`$ and $`N=\lceil k/2\rceil^2`$ the game has at most $`\lfloor 2K-(5K+9N)/1280\rfloor`$ moves | Section 3 |
| The simple bound $`2\lceil n/3\rceil^2-1`$ is not attained for any n ≥ 37, and not for n = 4, 7, 10, … | Sections 1 and 2 |
| The upper limit of $`\gamma_g/n^2`$ is at most $`\frac29\left(1-\frac{29}{10240}\right)`$ | Section 1 |
| **Any graph.** If the vertices are cut into K parts, each inside the closed neighbourhood of its own centre, then $`\gamma_g\le\lfloor 2K-2\sigma\rfloor`$, where σ is the sum of $`2^{-s}`$ over the sizes s of the parts | Section 2 |
| A graph with $`\gamma_g=2\gamma-1`$ has at least $`\gamma(1+\log_2\gamma)`$ vertices. This is close to best possible | Section 2 |
| Similar statements for boards on a torus and in higher dimensions | Section 4 |

The bound for any graph is **not new in substance**. Up to rounding it follows from the mean values of T. Bakhodirkhodzhaev, see below.

**The main lemma.** In the first part of the game Dominator only takes untouched blocks in odd rows and odd columns of blocks (hatched in the picture). After r rounds let W be the sum of $`2^d-1`$ over the blocks that Dominator has not taken, and let h be the number of blocks in odd rows and columns that Staller has touched and Dominator has not taken. Then

```math
5W\ge 14r+9h .
```

In the picture r = 3, h = 1 and W = 80.

## Exact values

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| length of the game | 1 | 1 | 1 | 5 | 7 | 7 | 12 | 16 | 17 |
| simple plan | 1 | 1 | 1 | 7 | 7 | 7 | 17 | 17 | 17 |

These values are from the thesis, and the program here confirms them. The simple plan is also exact for 3 × 6, 3 × 9, …, 3 × 30, for 6 × 9, 6 × 12 and 6 × 15.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 9 pages. **Start here** |
| [check/count.cpp](check/count.cpp) | Plays the first part of the game with random and strong Stallers, and checks the main lemma and every step of its proof after every round |
| [check/boards.cpp](check/boards.cpp) | Exact values of small boards |
| [check/bound.py](check/bound.py) | The bound for any graph, on random graphs and on stars |
| [check/logs/](check/logs/) | Stored outputs |
| [long/](long/) | Longer runs: the boards 3 × 30 and 6 × 15, and the lemma for k = 12 to 16 |
| [figure/figure.py](figure/figure.py) | Draws the picture for this page and for the paper |

## Check it yourself

```sh
sh check/run.sh                # about half a minute on one core, should end with ALL CHECKS PASS
sh long/run.sh some/directory  # about six minutes and 3.2 GB of memory, writes outputs to compare with long/logs
cd paper && tectonic -X compile paper.tex
```

The checks need a C++17 compiler and Python 3.9 or later, without packages. The variables `CXX` and `PYTHON` select the programs. **The proofs do not depend on any program.** The tests of the lemma are tests and not a proof.

## What is still open

- The 12 × 12 board. The conjecture says 31 moves.
- The smallest n = 3k for which the formula fails.
- A lower bound better than about n²/5, which is in the thesis. It is not known here whether the length divided by n² has a limit.

## Credit and prior work

- **The question, the values up to n = 9 and the lower bound:** J. Op de Beek, *Domination Games on King Graphs*, bachelor's thesis, Delft University of Technology, 2024, [repository.tudelft.nl](https://repository.tudelft.nl/record/uuid:e1d616c0-4627-4def-85ce-27a6157c3335), Conjecture 5.2.1 on page 20. The thesis also says that a discharging proof could work if the conjecture is false. The proof of the main lemma is of this kind.
- **The bound for any graph:** T. Bakhodirkhodzhaev, *Improved Bounds for Domination Games on Sierpinski Graphs*, 16 December 2026, [doi:10.5281/zenodo.25259032](https://doi.org/10.5281/zenodo.25259032). The method of Section 5 there gives $`\gamma_g\le 2\lfloor K-\sigma\rfloor+1`$, which is the same bound or one more. The record states its result for Sierpinski graphs and does not mention king graphs. The step to other graphs is a deduction made here.
- **The weights** are those of P. Erdős and J. L. Selfridge (1973), as used in the Maker–Breaker domination game by E. Duchêne, V. Gledel, A. Parreau and G. Renault, [arXiv:1807.09479](https://arxiv.org/abs/1807.09479).
- **Graphs with the longest possible game:** K. Xu, X. Li, S. Klavžar, *On graphs with largest possible game domination number*, Discrete Mathematics 341 (2018), and W. B. Kinnersley, D. B. West, R. Zamani, SIAM Journal on Discrete Mathematics 27 (2013).
- **The game itself:** B. Brešar, S. Klavžar, D. F. Rall, SIAM Journal on Discrete Mathematics 24 (2010).

**What the searches found.** Searches of the web, DataCite, Zenodo and zbMATH on 23 December 2026 found nothing on this game on king graphs besides the thesis. GitHub issues and pull requests were searched by topic on the same day, and nothing on king graphs was found. Not opened: the book *Domination Games Played on Graphs* (2021) by Brešar, Henning, Klavžar and Rall, the paper of Dorbec, Košmrlj and Renault on unions of graphs (2015), the paper of Erdős and Selfridge (cited from Duchêne and others), and most papers of Bujtás. If you know of earlier work, please open an issue.

**Who has read what.** The first referee session found the failure for n = 3k ≥ 45, and the second one checked it. The bound for any graph in its present form and the main lemma, which gives n = 3k ≥ 39, come from the second session. The session that wrote the paper proved both again. The fourth session read the whole paper, with the step from n = 3k to all n, the complete searches for boards that are not square, and the example in Section 5. Its own programs confirm the example and the values for 3 × 6 to 3 × 21, 6 × 9 and 6 × 12. The values for 3 × 24, 3 × 27, 3 × 30 and 6 × 15 come from one program only. Read by nobody after they were written: the last corrections, among them the proof for the torus in Section 4.

## Use of AI

The proofs, the programs, the refereeing, the prior-work audit and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite the thesis for the question, and Bakhodirkhodzhaev for the bound in Section 2.

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
