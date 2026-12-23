# Rows in Konane: when does a position fall apart into two?

**In short.** Konane is an old Hawaiian board game. Black and white stones stand in a chequered pattern. A stone jumps over a neighbouring stone of the other colour and removes it. Who cannot move loses. On a single row the game is small enough to be calculated exactly: each position has a *value*, which tells how much it is worth to Black.

If two parts of a position cannot influence each other, the value of the whole is the sum of the values of the parts. In 2002 Alice Chan and Alice Tsai studied rows of three blocks of stones. The first two blocks are separated by one empty square, and the third one stands two squares further. They conjectured that, apart from one family of exceptions, the third block is independent of the other two. They added that there might be more exceptions.

**There are more.** The smallest one has only five stones:

```
square   0  1  2  3  4  5  6  7
         W  .  W  B  .  .  W  B
```

This position is worth ⇑ ("double-up") to Black. The two parts separately, `W . W B` and `W B`, are worth only ↑ ("up") together, half as much. So the third block does help Black, although it is two squares away.

And it belongs to an infinite family: **the third block is not independent whenever the first block is a single stone and the other two blocks have even lengths** (at least 2 each).

**Why it happens, by hand.** Suppose Black jumps with the stone on 7 over 6 to square 5. In the pair `W B` alone this would be the end of the matter. Here the black stone on 5 now stands behind the empty square 4, and White's stone on 2 can jump over 3 to 4 and then also over 5. So the blocks do meet. The complete calculation has three black and two white moves:

| who moves | from → to | value of what is left |
|---|---|---|
| Black | 3 → 1 | 0 |
| Black | 3 → −1 (two jumps) | \* |
| Black | 7 → 5 | \*2 |
| White | 2 → 4 | ↑ + \* |
| White | 6 → 8 | ↑ + \* |

Here 0 means that whoever has to move loses, \* means that whoever moves first wins, and \*2 is the Nim heap of size 2. Black's options \* and \*2 turn out to be useless, because White can answer each of them by moving to 0 ("reversible" options). So the value is {0 | ↑ + \*}, and this is ⇑. Each line of the table is worked out in [PROOF.md, Section 2](PROOF.md#2-the-smallest-example).

> **Checking status (23 December 2026):** hand proof, with exact computer tests. The notes behind this page, with the example of five stones, were refereed once, by a separate AI session with its own program. The verdict was "sound with fixes". One black move (7 → 5) was missing in the hand calculation and is added here. The infinite family and its proof come from that session. The proof was checked line by line when this page was written, and one step was put in a simpler form. A second separate AI session then read all of this page, with the proof, and tested it with its own programs. The verdict was "ready with fixes", and the fixes are made here. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no paper that treats this conjecture. **Jos Uiterwijk's paper *Solving narrow Konane boards* (2021) was not seen,** only its abstract. It should be read before anything is said about priority. GitHub was searched by name and topic, code and issues, on the same day, with nothing relevant. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

Alice Chan and Alice Tsai, [*1×n Konane: A Summary of Results*](https://library.slmath.org/books/Book42/files/chan.pdf), in: More Games of No Chance, MSRI Publications 42 (2002), 331–339. On p. 332:

> From the data we have collected on this topic, we propose a new decomposition theorem. Specifically, we conjecture that such games decompose into S(k, m)+S(n) except for the cases S(2j, 2j · , 2k) where j is an odd integer and k is any non-negative integer. We have been able to prove only restricted cases of this conjecture. We have verified it empirically in many other cases, but it is still conceivable that there are some additional exceptions.

Here S(k, m · , n) stands for three blocks with k, m and n stones, with one empty square after the first block and two after the second. The row begins with a white stone, the colours alternate with the squares, and the row is far from the edges of the board. **So the authors expected that there might be further exceptions.** In the conclusion (p. 338) they name it as an open question "to determine precisely which patterns of S(k, m · , n) decompose". This page gives a part of the answer: the list of exceptions has to be longer.

## What is proved

1. S(1, 2·, 2) = ⇑, while S(1, 2) + S(2) = ↑. *(By hand and by program.)*
2. **For all j, k ≥ 1:** S(1, 2j·, 2k) ≥ (j + k) · (↑ + \*). The decomposition S(1, 2j) + S(2k) is smaller than this by at least k · ↑. So it fails for the whole family. *(By hand, [PROOF.md, Section 3](PROOF.md#3-the-infinite-family). The values of S(1, 2j) and S(2k) are due to Scott and Ernst.)*

## What is only computed

For all triples with at most 20 stones, blocks of length 0 included (1,770 triples, exact values):

- S(1, 2j·, 2k) is **equal** to (j + k) · (↑ + \*), in all 36 cases.
- S(1, 2·, 2) is the only exception with at most five stones.
- The exceptions are: this family, the family named by the authors, and four further ones, S(3, 4·, 6), S(3, 4·, 8), S(3, 4·, 10) and S(3, 4·, 12).

**Two other formulas.** On pp. 336 and 337 the paper has the conjectures S(2i, 2j, 2k) = S(2(i−j), 2, 2(k−j)) and S(2i, 2j, 2k) = S(2(i−j), 4, 2(k−j)) for i, k > j (one empty square between all blocks; the first one for odd j, the second one for even j). The tables of the paper itself fit a shifted index: S(2(i−j+1), 2, 2(k−j+1)) and S(2(i−j+2), 4, 2(k−j+2)). For example, Table 7 has the same value −¼\* for S(8, 6, 14) and S(4, 2, 10), but −½ for S(2, 2, 8), and our program agrees. In some cases the printed formula gives the right value as well. This looks like a simple slip in the indices.

## What is not proved

- The complete list of exceptions. In particular we do not know whether S(3, 4·, 2k) fails for all k ≥ 3, and whether there are similar families for longer first blocks.
- The equality S(1, 2j·, 2k) = (j + k) · (↑ + \*) in general.
- Which of the other results of the paper rest on the conjecture. The authors say that their proofs "for the most part" depend on such decompositions. We found no value in their tables to be affected, but we compared only a few.

## What was known, and by whom

- **M. D. Ernst (1995):** S(2k) = k · \*, in *Playing Konane Mathematically*. **K. Scott (1999):** S(1, 2j) = j · ↑ + j · \*, in an unpublished text (UC Berkeley). Both as quoted by Chan and Tsai.
- **Alice Chan and Alice Tsai (2002):** the conjecture, its family of exceptions, and the formulas for many rows of three blocks.
- **Jos Uiterwijk (2021):** solutions of Konane on narrow boards, by the abstract also with the idea of independent fragments.

## Check it yourself

```sh
sh check.sh        # about ten seconds, needs Python 3.9
sh check.sh all    # up to 20 stones: about 15 seconds more, 1 GB of memory
```

Set `PYTHON` to choose an interpreter.

[check.py](check.py) computes exact values (canonical forms). It lists the moves of the example, goes through all triples with at most 18 stones, and tests each lemma of the proof on many positions ([check.out](check.out), and [audit/check-20.out](audit/check-20.out) for 20 stones).

## Not checked

- The papers of Ernst, Scott and Uiterwijk, and the unpublished longer version of Chan and Tsai (UC Berkeley, 2000), were not read.
- The quotation was compared with the text extracted from the PDF of the paper, not with the page image.

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Chan and Tsai for the question.
