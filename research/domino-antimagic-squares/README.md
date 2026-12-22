# Domino antimagic squares with holes: two questions answered with explicit boards

**In plain English.** Lay dominoes on a square board, possibly leaving some cells empty, and add up the pips in every row, every column and both main diagonals. The board is "antimagic" if all these sums are different and run through consecutive whole numbers with no gap. In 2024 Marr, Napier, Nelsen, Nelsen and Vasilevska asked for such boards of size 5 and 7 with only the centre empty, and for boards of size 8 up to 12 that use all 28 dominoes of a standard set. All of them exist, and here they are. We also show one of size 13, and prove that a full set works on no other size.

![Order 8: all 28 dominoes, corners and centre empty, sums 12 to 29](boards/order-8.svg)

*Size 8 with all 28 dominoes. The four corners and the four central cells are empty, exactly as the authors asked. The sums are 12, 13, …, 29. Blue numbers are row and column sums. The red number at the lower right belongs to the diagonal from the upper left, and the red number at the lower left belongs to the other one.*

> **Checking status (22 December 2026):** the boards are checked by two separate programs that read the printed layouts, and anyone can check them with pencil and paper. The exclusion of other sizes is a short hand proof. **Nothing is checked in Lean.** The boards were found by an AI system (OpenAI's GPT-6.3 Astra) and checked by a separate AI referee (Anthropic's Claude) with its own program. The referee found no error and asked for two clarifications, which are made here. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026):** an AI audit gave these verdicts.
> - Sizes 8 to 13 with the full set: **not found elsewhere.** The paper already has the elementary size and pip counts behind the exclusions.
> - Sizes 5 and 7 with only the centre empty: **not found elsewhere.**
> - Smaller cases: **known.** The paper itself shows sizes 2, 4 and 6 without holes and size 3 with a central hole. The size-3 number grid also appears in [a 2015 puzzle answer](https://puzzling.stackexchange.com/questions/23984/an-antimagic-square).
>
> A 2022 conference abstract by another group describes work on domino antimagic squares without giving sizes. We make no claim of priority.

## The source

Alison M. Marr, Christina Napier, Lauren M. Nelsen, Luke L. Nelsen and Violeta Vasilevska, *Domino Antimagic Squares and Rectangles*, Recreational Mathematics Magazine 11(19), 2024, pp. 27–40, [DOI 10.2478/rmm-2024-0010](https://doi.org/10.2478/rmm-2024-0010). From §6.2, p. 39:

> In particular, are there domino antimagic squares of order 5 and 7 with a central hole?

And from §6.3, p. 39:

> Consider an 8×8 array in which the four corners and four central entries are designated as empty, as shown in Figure 12. Is it possible to place the 28 dominoes in this array such that the sums formed by the rows, columns, and main diagonals are distinct and consecutive integers? For what larger squares (of order up to 12) and empty entry designations (preferably symmetric) can the dominoes be placed in this way?

**What stands.** Everything. These are open questions in the paper, not claims. Its results on fully tiled squares and rectangles are not affected.

## Answers

**Rules.** Each domino is used at most once and covers two neighbouring cells. An empty cell counts as 0. A board of size n has 2n + 2 sums.

1. **Sizes 5 and 7 with only the centre empty: yes.**
2. **Size 8 with the corners and centre of Figure 12 empty, all 28 dominoes: yes.**
3. **Sizes 9, 10, 11 and 12, all 28 dominoes: yes,** with empty cells that are symmetric under quarter turns.
4. **Size 13 also works.** This lies outside the range the authors asked about.
5. **If you may choose the empty cells freely, a full set works for sizes 8 to 13 and no others.**

| Size | Dominoes | Empty cells | Sums run from–to | Diagonals |
|---:|---:|---:|---:|---:|
| [5](boards/order-5.svg) | 12 | 1 | 9–20 | 13, 17 |
| [7](boards/order-7.svg) | 24 | 1 | 12–27 | 14, 24 |
| [8](boards/order-8.svg) | 28 | 8 | 12–29 | 15, 18 |
| [9](boards/order-9.svg) | 28 | 25 | 9–28 | 14, 20 |
| [10](boards/order-10.svg) | 28 | 44 | 6–27 | 18, 9 |
| [11](boards/order-11.svg) | 28 | 65 | 4–27 | 17, 19 |
| [12](boards/order-12.svg) | 28 | 88 | 2–27 | 19, 22 |
| [13](boards/order-13.svg) | 28 | 113 | 0–27 | 19, 23 |

**About symmetry.** The authors would prefer symmetric empty cells, and their Figure 12 also has mirror symmetry. Our patterns for sizes 9 to 13 have quarter-turn symmetry but no mirror symmetry. We did not look for ones that have both.

## The boards with a central hole

Size 5, sums 9 to 20:

![Order 5](boards/order-5.svg)

Size 7, sums 12 to 27:

![Order 7](boards/order-7.svg)

All eight boards are printed as text in [LAYOUTS.md](LAYOUTS.md), where each domino has its own letter, and drawn in [boards/](boards/).

## Why a full set works on no other size

- **The authors' counts.** A full set covers 56 cells, so a 7 × 7 board is too small. Its pips add up to 168, so the row sums and column sums together add up to 336.
- **Our step.** On a board of size n the 2n row and column sums are different whole numbers, so together they are at least 0 + 1 + … + (2n − 1) = n(2n − 1). For n = 14 that is already 378, more than 336, and it keeps growing.

At size 13 the minimum is 325. There is so little room that the sums must be exactly 0 to 27, and the two diagonals must add up to 42. In our board they are 19 and 23.

## What is ours and what is not

- **The authors:** the definition, the questions, the counts of 56 cells, 168 pips and the total 336, and the examples of sizes 2, 3, 4 and 6. They also have a special size-7 square that uses an extra column of zeros.
- **New as far as we found:** the eight boards, and the exact range 8 to 13 for a full set.

## Check it yourself

```sh
sh check.sh    # a second, needs only Python 3
```

| Program | What it does |
|---|---|
| [check.py](check.py) | Reads LAYOUTS.md and checks every rule and every printed sum ([check.out](check.out)) |
| [audit/check_layouts.py](audit/check_layouts.py) (written by the referee) | The same with separate code, plus the symmetry of the empty cells and the size bound ([check_layouts.out](audit/check_layouts.out)) |
| [draw.py](draw.py) | Draws the pictures from LAYOUTS.md |

**Referee fixes applied.** The missing mirror symmetry is stated. Size 13 is marked as beyond the question.

## Not checked

- How many solutions there are, and which other patterns of empty cells work.
- The authors' question of when a central hole can be moved elsewhere (§6.2), and domino sets other than double-six.
- The boards were found by a random search, which is not included. It plays no part in the proof.
- The searches for earlier work had gaps: some talks have no public text, and one citation service refused the query. The citation services that answered list no paper citing the source.

## Use of AI

The boards, the proof and `check.py` were made by an AI system (OpenAI's GPT-6.3 Astra). The program in `audit/` was written by the AI referee (Anthropic's Claude). Another Claude agent applied the referee's fixes, drew the pictures and wrote this page, which has not been refereed separately. The work was directed by Finnegan Norris. Please cite Marr, Napier, Nelsen, Nelsen and Vasilevska for the questions.
