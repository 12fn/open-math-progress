# The shortest lost game of 2048 on boards with even sides

## In short

In the game 2048 (by Gabriele Cirulli, 2014) you slide numbered tiles on a board. Equal tiles merge, and after each slide a new tile appears. You lose when the board is full and no slide is possible. **How fast can you lose if you want to?**

Here every new tile is a 2, and you may choose the cell in which it appears. The game starts on an empty board. We count the new tiles.

- **On the usual 4 × 4 board: 26 tiles.** This was known from a computer search by Mathé Zeegers (2016).
- **On a board with m rows and 4 columns: 6m + 2 tiles**, for every m from 3 on.
- **If both sides are even and at least 6: 3mn/2 + 3 tiles.** For 6 × 6 this is 57, for 8 × 8 it is 99, for 10 × 10 it is 153.

In 2019 Luc Edixhoven suggested the upper bound 3mn/2 + 7 for even sides, without a strategy that reaches it, and asked for a sharp lower bound. The paper gives a strategy that needs 4 tiles less, and a proof that nothing shorter is possible.

![Four moments of a game on the 8 by 8 board, after 69, 81, 93 and 99 tiles. The four lowest rows are full from the start. Above them four rows grow to the right by two columns at a time. In the last picture the board is full, with 2 and 4 alternating like a checkerboard, except for one 8 in the first column](figure/scheme.svg)

**Status.** Draft. The notes behind the paper were refereed once, by a separate AI session with its own programs. It found one gap, which is repaired here. Then the text of the paper was refereed by another AI session, again with its own programs. It found a missing subcase in one proof and some unclear sentences, which are corrected. Nothing is checked in Lean. No peer review, no human expert.

## Play it yourself

This is a shortest lost game on the 4 × 4 board. Use pen and paper. In each line, put a new 2 into the given cell (row from the top, column from the left, counted from 1). Then slide all tiles in the given direction. The last column shows the four rows after the slide, and a dot is an empty cell.

| Tile | New 2 in row, column | Slide | Board after the slide |
|---:|:---:|---|---|
| 1 | 4, 4 | left | `.... / .... / .... / 2...` |
| 2 | 4, 4 | left | `.... / .... / .... / 4...` |
| 3 | 3, 4 | down | `.... / .... / .... / 4..2` |
| 4 | 3, 4 | down | `.... / .... / .... / 4..4` |
| 5 | 4, 3 | left | `.... / .... / .... / 424.` |
| 6 | 3, 4 | down | `.... / .... / .... / 4242` |
| 7 | 3, 1 | right | `.... / .... / ...2 / 4242` |
| 8 | 3, 1 | right | `.... / .... / ...4 / 4242` |
| 9 | 2, 1 | down | `.... / .... / 2..4 / 4242` |
| 10 | 2, 1 | down | `.... / .... / 4..4 / 4242` |
| 11 | 3, 2 | right | `.... / .... / .424 / 4242` |
| 12 | 2, 1 | down | `.... / .... / 2424 / 4242` |
| 13 | 2, 3 | left | `.... / 2... / 2424 / 4242` |
| 14 | 2, 3 | left | `.... / 4... / 2424 / 4242` |
| 15 | 2, 3 | left | `.... / 42.. / 2424 / 4242` |
| 16 | 1, 3 | left | `2... / 42.. / 2424 / 4242` |
| 17 | 1, 3 | left | `4... / 42.. / 2424 / 4242` |
| 18 | 1, 3 | left | `42.. / 42.. / 2424 / 4242` |
| 19 | 1, 3 | right | `..44 / ..42 / 2424 / 4242` |
| 20 | 1, 1 | left | `28.. / 42.. / 2424 / 4242` |
| 21 | 1, 3 | right | `.282 / ..42 / 2424 / 4242` |
| 22 | 1, 1 | left | `482. / 42.. / 2424 / 4242` |
| 23 | 1, 4 | right | `.484 / ..42 / 2424 / 4242` |
| 24 | 1, 1 | left | `2484 / 42.. / 2424 / 4242` |
| 25 | 2, 4 | down | `24.4 / 4282 / 2424 / 4242` |
| 26 | 1, 3 | none possible | `2424 / 4282 / 2424 / 4242` |

Why not faster? Count a 2 as one point, a 4 as two points and an 8 as four points. Merging does not change the points, and each new tile brings one point. So **the number of tiles is the number of points on the final board.** On a lost board two neighbours are never equal. The cheapest lost board is a checkerboard of 2s and 4s, with 24 points on 4 × 4. The next one has an 8 in the place of one 4, with 26 points. A checkerboard cannot be reached, and this is the main work in the proof. On larger even boards the second kind cannot be reached either.

## What is proved and what is computed

| Board | Tiles in the shortest lost game | How |
|---|---|---|
| 2 × n | 3n | Zeegers (2016) |
| m × 4, every m ≥ 3 | **6m + 2** | proof; for the lower bound with m = 3 and m = 5 a small exhaustive search |
| m × n, both even and at least 6 | **3mn/2 + 3** | proof by hand |
| 3 × n, n odd | (9n − 1)/2 | Edixhoven (2019) |

Values from exhaustive search:

| 2 × 3 | 2 × 4 | 2 × 5 | 3 × 3 | 3 × 4 | 3 × 5 | 4 × 4 | 3 × 6 | 5 × 5 | 5 × 6 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 9 | 12 | 15 | 13 | 20 | 22 | 26 | 29 | 40 | 48 |

The first eight values were found in two ways, forward from the empty board and backward from the lost boards. On 7 × 6 at least 67 tiles are needed. So boards with an odd side can be harder to lose on.

**The idea of the strategy.** Fill the board from the bottom with full rows in which 2 and 4 alternate, and put one 8 into the corner. Four rows are left. They grow like a staircase, two columns at a time, and each such step costs 12 tiles. At the end there are two short rows at the top, and six more tiles finish the game.

**The idea of the lower bound.** Go back in time from a final board that is too cheap. Before the last series of slides in one direction the board was already almost full, and only a few positions are possible. For each of them one shows that the series of slides before it could not have started.

## Two remarks on the sources

- **Checkerboards.** Edixhoven's thesis proves that most boards cannot be filled with a checkerboard (Theorem 14). When a side is odd, the printed proof misses one possible position before the end. The statement is true in all cases that are used here, and the paper has a new proof for them, except for 3 × 4 and 5 × 4, where it uses a search.
- **The 3 × 4 board.** Zeegers's Figure 14 gives 21 tiles, but the text on page 41 describes the final board of a game with 20 tiles. 20 is right, and the paper shows such a game.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 9 pages. **Start here.** Section 3 has the strategy, Section 4 the lower bound, Section 5 the small boards |
| [check/game.py](check/game.py) | The rules of the game |
| [check/scheme.py](check/scheme.py) | Plays the strategy on many boards and compares it with every line of the tables in the paper (copied into the program). `python3 check/scheme.py 8 10` prints a whole game |
| [check/search.cpp](check/search.cpp) | The exhaustive searches |
| [check/lemmas.py](check/lemmas.py) | Tests of the lemmas for the lower bound on small sizes |
| [check/logs/](check/logs/) | Stored outputs |
| [figure/figure.py](figure/figure.py) | Draws the picture for this page and for the paper |

The programs and the paper write 1, 2, 3 for the tiles 2, 4, 8, and count rows and columns from 0.

## Check it yourself

```sh
sh check/run.sh         # about a minute on one core, should end with ALL CHECKS PASS
sh check/run.sh long    # also the long searches, about ten minutes and 1.2 GB of memory
cd paper && tectonic -X compile paper.tex
```

The checks need Python 3.10 or later without packages, and a C++17 compiler. The variables `PYTHON` and `CXX` select the programs. **The proof for even sides does not depend on any program.** The formula 6m + 2 uses the search for the two boards 3 × 4 and 5 × 4.

## What is still open

- **Odd sides.** We know no general formula if a side is odd. Known are the cases in which the other side is 1, 2 or 4, and 3 × n with odd n.
- **New tiles 4.** If you may choose between 2 and 4 each time, a checkerboard needs only mn tiles (Zeegers). For other rules, for example with at most a given number of 4s, we know nothing.
- **More questions** are in the two theses, for instance on new tiles that always appear in the first empty cell.

## Credit and prior work

- **The question, the values for 2 × n and small boards:** Mathé Zeegers, [*Theoretical properties of 2048*](https://theses.liacs.nl/pdf/Mathe-Zeegers.pdf), master's thesis, Leiden University, 2016.
- **Checkerboards, and the suspected upper bound:** Luc Edixhoven, [*Checkerboard patterns and binary decision diagrams for the game 2048*](https://theses.liacs.nl/pdf/2018-2019-EdixhovenLuc.pdf), master's thesis, Leiden University, 2019.

**What the searches found.** Web searches on 23 December 2026 found only these two theses on this question, and papers on the computational complexity of the game. zbMATH and Crossref could not be searched. Work that is not indexed, or that uses other terms, can be missed. If you know of earlier work, please open an issue.

## Use of AI

The proofs, the programs, the refereeing, the audit and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite the two theses.

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)). This project is not connected with the makers of the game.
