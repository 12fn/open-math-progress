# Circle partitions of the 6 × 6 grid

**In short.** Take the 36 points of a 6 × 6 square grid. Draw circles so that every point lies on exactly one of them. How many circles are needed, and in how many ways can it be done?

In 2020 Robert Dawson showed that five circles are not enough. Six are enough: take six circles around the centre of the grid. The paper asks whether this is the only way with six circles.

**It is not. There are exactly 45 ways, or 18 if we count two ways as the same when a rotation or a reflection of the square turns one into the other.** The circles around the centre are one of the 18. The number was found by computer, with two programs that work in different ways. That there is more than one way can be checked by hand.

![Four of the 18 partitions of the 6 × 6 grid into six circles](partitions.svg)

*Four of the 18. Every point carries the number of its circle, and every circle has its own kind of line. Circles may cross each other, but never in a grid point.*

**An example you can check by hand.** Partition B in the picture has six circles with six points each. Write (row, column) for the points, both counted from 0.

| Circle | centre | squared radius | its grid points |
|---|---|---|---|
| 1 | (1/2, 3/2) | 5/2 | (0,0), (1,0), (0,3), (1,3), (2,1), (2,2) |
| 2 | (2, 5/2) | 25/4 | (0,1), (0,4), (2,0), (2,5), (4,1), (4,4) |

The other four are mirror images of these two: circle 3 of circle 1 (left and right exchanged), circles 5, 6 and 4 of circles 1, 3 and 2 (top and bottom exchanged). For example (2,1) lies on circle 1 because (3/2)² + (1/2)² = 5/2.

> **Checking status (23 December 2026):** the examples are exact and can be checked by hand. **The numbers 45 and 18 are computer results,** not proved by hand. The notes behind this page had the number 18 from one program. They were refereed once, by a separate AI session, which wrote a second program with a different search and found the same number, and also the 45. For this page two programs were written anew, again with different lists and different searches, and they agree. The text of this page was then refereed once, by another AI session, which found 45 and 18 again with its own program. Its corrections are included. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier answer, after a short search. GitHub was searched by topic on the same day, with nothing found. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

Robert J. MacG. Dawson, [*Partitioning the 5 × 5 array into restrictions of circles*](https://cdm.ucalgary.ca/article/view/62808), Contributions to Discrete Mathematics 15 (2020), no. 1, 12–21. A *restriction* of a circle is the set of all grid points on it, and $`G_{n,n}`$ is the n × n grid. The paper proves that $`G_{5,5}`$ has exactly one partition into five circles up to symmetry (Theorem 1.1), and the same for the 6 × 5 grid (Corollary 1.2), and that $`G_{6,6}`$ needs six (Corollary 1.3). It ends with two questions (p. 21), here as printed:

> **Question.** The obvious six-circle partition of $`G_{6,6}`$ is optimal. Is it unique?
>
> **Question.** Theorem 1.5 (Landau) shows that, for large n, $`G_{n,n}`$ can be partitioned into restrictions of approximately $`\sqrt2\lambda n^2/\ln n`$ concentric circles. Can this be improved?

Here λ = 0.76422… is the Landau–Ramanujan constant. In the second question a root sign has been lost in print: on p. 14 the paper has the number $`\sqrt2\lambda n^2/\sqrt{\ln n}`$, which is the right one.

## What is shown

1. **The first question has the answer no.** Partitions B, C and D in the picture are three more. This needs no computer.
2. **There are 45 partitions into six circles, 18 up to the 8 symmetries of the square** (computer result). One of the 18 is fully symmetric, twelve have 2 positions and five have 4 positions: 1 + 12 · 2 + 5 · 4 = 45. Single points and pairs of points were allowed as sets too, but none of the 45 uses a set of fewer than four points.
3. **A small remark on the second question.** The paper allows for all sums of two squares up to 2n² as squared radii. For circles around the centre of the grid, only about a quarter of that many values are possible. This lowers the estimate by a factor of 4, to about $`\sqrt2\lambda n^2/(4\sqrt{\ln n})`$. The author calls the count on p. 14 an upper bound, so this is no contradiction.

All 18 are listed in [check.out](check.out), with the centres and the squared radii of their circles. The numbers of points on the six circles are:

| Points on the circles | number of the 18 |
|---|---:|
| 8, 8, 8, 4, 4, 4 | 7 |
| 8, 8, 6, 6, 4, 4 | 9 |
| 8, 8, 6, 5, 5, 4 | 1 |
| 6, 6, 6, 6, 6, 6 | 1 |

The reasons why the searches are complete, and the proof of the remark, are in [PROOF.md](PROOF.md).

## What is not proved

- The numbers 45 and 18 have no proof without a computer.
- Whether large grids can be partitioned into much fewer than $`n^2/\sqrt{\ln n}`$ circles, if the circles need not be concentric. This is the real content of the second question, and it stays open here.

## What was known, and by whom

- **The problem** comes from the notes of Ross Honsberger and appeared in *Crux Mathematicorum*. **Dawson (2020)** proved the uniqueness for 5 × 5 and 6 × 5 with the help of a computer algebra system, showed that 6 × 6 needs six circles, and asked the two questions.
- The concentric partition is the "obvious" one of the paper (Fig. 1e).

## Check it yourself

```sh
sh check.sh        # about 15 seconds, needs Python 3.9
```

Set `PYTHON` to choose an interpreter.

[check.py](check.py) finds all partitions twice, with exact whole numbers and fractions. It confirms the known results for 5 × 5, for 6 × 5 and for 6 × 6 with five circles, and then finds the 45 and the 18. [picture.py](picture.py) draws the picture.

## Use of AI

The notes, the programs, the picture, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Dawson for the question.
