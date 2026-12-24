# A chess piece that always goes exactly k steps

## In short

Imagine a chess piece that must go **exactly k steps** in every move. A step goes to a neighbouring square, to the left, right, up or down, and there must be no shorter way between the two squares. So with k = 3 it may move 3 to the right, or 2 up and 1 to the left, but not 1 to the right. Mathematicians call it the **k-prince**.

Can it visit every square of the board exactly once and come back to its first square with one more move? This is called a **closed tour**.

- If k is **even**, no. The piece always stays on the squares of one colour.
- If k is **too large**, no. From a square in the middle of the board there is no square that far away.
- In all other cases, on every square board with an even number of rows: **yes.** In 2024 L. Mella asked whether this is so. Many cases were known before, for example all boards that are large compared with k, and all n that are divisible by k, where 2n is the number of rows ([list](#credit-and-prior-work)). We prove it for all cases, with a rule that builds the tour.

In the language of mathematics: **the k-prince has a closed tour on the 2n × 2n board if and only if k is odd and k ≤ 2n − 1.**

![Left, a 6 x 6 board with the numbers 1 to 36 in the order of a tour for k = 5. Right, the same tour drawn with lines](figure/tour6.svg)

**Status.** Draft. The proof is by hand and takes about three pages. **It was refereed by another AI session, which found no error in the proof.** The theorem is also **proved in Lean 4** ([lean/](lean/README.md)). No peer review, no human expert. Details are [below](#status).

## An example by hand

The board has 4 × 4 squares and k = 3. The numbers show the order of the squares:

| | | | |
|---|---|---|---|
| 2 | 7 | 10 | 3 |
| 9 | 16 | 13 | 6 |
| 14 | 5 | 8 | 11 |
| 1 | 12 | 15 | 4 |

You can check every move by counting:

| Move | Way | Steps |
|---|---|---|
| 1 → 2 | 3 up | 3 |
| 2 → 3 | 3 right | 3 |
| 3 → 4 | 3 down | 3 |
| 4 → 5 | 2 left, 1 up | 3 |
| 5 → 6 | 2 right, 1 up | 3 |
| 6 → 7 | 2 left, 1 up | 3 |
| … | … | 3 |
| 15 → 16 | 1 left, 2 up | 3 |
| 16 → 1 | 1 left, 2 down | 3 |

A knight cannot do this: a closed knight's tour of the 4 × 4 board does not exist. The 3-prince has more moves, because it may also go straight.

## Print a tour yourself

```sh
python3 tour.py 3 5      # the board of side 2 · 3 = 6, steps of length 5
```

This prints the numbers of the picture above. The first number is n, half the side of the board. The second is k. Python 3 is enough.

## How the proof works

1. **Start with the smallest board that is possible,** of side k + 1. There the piece has the fewest moves. Divide the squares into levels: level 0 is the four corners, and each next level is a ring of diagonals farther in from the corners, together with squares near the centre. Each level is covered by four zigzag paths, one for each corner. They join up to two paths, and between these two one can put the path through all lower levels. So the whole board becomes one long path, and its two ends are exactly one move apart.

   ![Left, the levels on the 8 x 8 board. Right, the four zigzag paths of level 2](figure/levels.svg)

2. **Then add frames,** each one square wide, until the board is large enough. If the piece runs around a frame, always k squares further, it goes in one or more closed loops. Each loop is joined to the tour that we already have: take one move out of each, and connect the four loose ends the other way round.

   ![Left, a frame around a 6 x 6 board, where two dashed moves are replaced by two thick ones. Right, the second kind of exchange, along the side of the board](figure/frame.svg)

The point that needs care is that the moves to be taken out are really there. The paper keeps track of this from frame to frame.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 6 pages. **Start here.** Section 2 has the smallest board, Section 3 the frames |
| [lean/](lean/README.md) | The Lean proof of the theorem |
| [tour.py](tour.py) | Prints a tour for given n and k. It follows the paper step by step |
| [check/run.sh](check/run.sh) | Runs all checks and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/all_tours.py](check/all_tours.py) | Writes the tours of `tour.py` for all boards up to a given side |
| [check/check.py](check/check.py) | Reads these tours and checks them. It shares no code with `tour.py`. It also tests the single steps of the proof, each one with planted errors |
| [figure/figure.py](figure/figure.py) | Draws the pictures |

## Check it yourself

```sh
sh check/run.sh        # a few seconds, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. The script builds the tours for all even sides up to 60 and all odd k below the side, 465 cases, and checks that every square occurs once and that every move has length k. If something is wrong, it stops with the line `CHECKS FAILED` and a non-zero exit code. The same programs were also run once for all sides up to 120 (1830 cases), without a failure. **The proof does not depend on any of this.**

## Credit and prior work

- **The question:** L. Mella, *A solution to the 7-prince's tour problem*, Bull. Inst. Combin. Appl. 101 (2024), 35–38, [arXiv:2307.16868](https://arxiv.org/abs/2307.16868). On page 37: "Open Problem. Does there exist a closed kP's tour over a 2n × 2n chessboard for every odd integer k ≤ 2n − 1?" The paper also has the answer for k = 1, for all boards up to 8 × 8, and for all boards that are large compared with k, namely n ≥ (k − 1)(3k − 2).
- **The prince, and the question for the 8 × 8 board:** G. Chartrand, P. Zhang, *A chessboard problem and irregular domination*, Bull. Inst. Combin. Appl. 98 (2023), 43–59.
- **The source of the result for large boards,** as cited by Mella: N. Kamčev, *Generalised knight's tours*, Electron. J. Combin. 21(1) (2014), P1.31.
- **All n that are divisible by k:** this was known before. N. Beluhov, *A proof of Willcocks's conjecture*, 2017, [arXiv:1708.05810](https://arxiv.org/abs/1708.05810), treats a piece that always moves p steps in one direction and q in the other. If p − q and p + q have no common factor, it has a closed tour on the board of side 2(p + q) (Theorem 1), and on all boards whose two sides are multiples of 2(p + q) (Theorem 3). With p = k − 1 and q = 1 this is a tour of the k-prince on the boards of side 2k, 4k, 6k, … According to Beluhov, the board of side 2k was settled before for this piece, by Dejter in 1988 and independently by Knuth in 1994.
- **The case k = 3, n ≥ 3** is covered by the classical knight.
- **Large boards:** N. Beluhov, *Leaper tours*, Adv. Comb. 2022:4, [arXiv:2104.13017](https://arxiv.org/abs/2104.13017), shows that each such piece with p + q odd and p, q positive without a common factor has a closed tour on all boards with even sides that are large enough. Sides of at least 5q⁵ are enough, where q is the larger of the two numbers (p. 26). For the k-prince this gives no board that Mella's bound does not give.
- **Mella's paper in Lean 4:** Google DeepMind, [formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023), folder `arxiv/2307.16868`. It proves the results of that paper and states the general question as open (`princesTourOpenProblem`).

**What this work adds:** all other cases, that is n ≥ 5 and odd k from 5 to 2n − 1, where n is not divisible by k and n < (k − 1)(3k − 2). For these we know of no earlier answer.

**What we have not read** for this work: the paper of Kamčev, which we cite from Mella's paper, and the works of Dejter and Knuth, which we cite from Beluhov's papers. Of Beluhov's two papers we have read the introductions, the statements, and the parts on larger boards and on the bound, in version 2 on arXiv, but we have not checked the proofs. Of the paper of Chartrand and Zhang we have read only the part on tours (p. 57), and of the Lean version of Mella's paper only the description, the definitions and the open statement.

**What the searches found.** On 23 December 2026 zbMATH, DataCite and the web were searched twice, with few queries. No answer to the general question was found. Other papers on pieces with a single kind of move may settle more special cases. Crossref could not be searched on that day, arXiv was not searched systematically, and we have no list of papers that cite Mella's. We make no claim to be the first. If you know of earlier work, please open an issue.

**What stays open here:** boards that are not square. If both sides are odd, there is no closed tour (except on the board with one square, where the question makes no sense). For the other rectangles we claim nothing.

## Status

- **The notes** behind the paper were read line by line by a second AI session.
- **When the paper was written,** every step was proved again from the beginning. No step failed. One sentence of the notes, about which moves of a frame are still in the tour, was not precise enough. It is replaced by the two properties in Proposition 8.
- **The paper was refereed by another AI session.** It proved every statement again and tested the tours for all even sides up to 40 with programs written from the text alone. It found no error in the proofs. It asked for a correction in the account of prior work, which has been made.
- **Lean:** the theorem is proved in Lean 4 with the three standard axioms, with a slightly different induction ([lean/](lean/README.md)).
- No peer review, no human expert.

## Use of AI

The proofs, the programs, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Mella for the question, and Chartrand and Zhang for the prince.

## Licence

Code, Lean file, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
