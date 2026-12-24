# Flipping checkerboards in one direction only

**Main result.** One grid of zeros and ones is given, and a second one with the same row sums and column sums. If the landscape between them has no negative height and no pits, then one can get from the first grid to the second by switches in one direction. This holds for every size. It is the "if" half of a conjecture of D. Ellison, B. Jouve and L. Stone (2022), and it is also proved in [Lean 4](lean/README.md). We found no earlier proof of it.

**Known before: the "only if" half is false.** This is due to **Tony Newton**, in three deposits on Zenodo from [24 November](https://doi.org/10.5281/zenodo.24486283), [3 December](https://doi.org/10.5281/zenodo.24802353) and [4 December 2026](https://doi.org/10.5281/zenodo.24805177): the counterexamples, also one with 4 rows and 5 columns, and the two exceptional pairs of the 4 × 4 ring. We found our versions without knowledge of these deposits, and we have read only the abstracts. The last abstract says: "General hole-free sufficiency remains open." The main result answers this. [More on the credits](#credit-and-prior-work).

## In short

Take a grid of zeros and ones. Choose two rows and two columns. If the four places where they cross look like the left picture, you may flip them to the right picture:

| | | | | |
|---|---|---|---|---|
| 0 | 1 | | 1 | 0 |
| 1 | 0 | becomes | 0 | 1 |

This is a **switch**. The other direction is **not** allowed. A switch does not change the number of ones in any row or column. The question is: **when can one get from one grid to another?**

If both directions were allowed, the answer would be easy: always, as long as the row sums and the column sums agree. This is a theorem of H. J. Ryser from 1957. With one direction it is harder. In 2022 D. Ellison, B. Jouve and L. Stone turned the difference of the two grids into a **landscape** of heights. They showed that no height may be negative, and conjectured which landscapes are good for every pair of grids: exactly those whose level sets have no holes. In the picture of a landscape this means that there are **no pits**, so that rain water runs off everywhere.

![Left, a grid of heights with the differences + and - at the corners. Middle, the same heights drawn as a landscape of blocks without pits. Right, a flat ring of blocks with a pit in the middle](figure/landscape.svg)

- **One half of the conjecture is true.** If no height is negative and there are no pits, one can always get from the first grid to the second. An additional condition in the theorem of the three authors is not needed. This is the main result here.
- **The other half is false. This was known (Tony Newton, 2026).** There is a landscape with a pit, for grids with 4 rows and 5 columns, where one can still always get to the target. We give another example of this size with a short proof, and we show that no smaller size has one.

For experts: "no height is negative" is the **Bruhat order** on (0,1)-matrices, and "can be reached by switches" is the **secondary Bruhat order**. So the first half gives a condition under which a pair that is comparable in the first order is also comparable in the second.

**Status.** Draft. The proofs are by hand, about three pages. They were refereed by two other AI sessions, first the notes and then the text of the paper. Neither found an error in the theorems. **The main result is also proved in [Lean 4](lean/README.md), for every size, and so is our 4 × 5 example.** No peer review, no human expert. Details are [below](#status).

## An example by hand

Switch the rows 1, 3 and the columns 1, 3. One switch is enough:

```text
0 0 1  →  1 0 0
0 1 0  →  0 1 0
1 0 0  →  0 0 1
```

There is also a longer way, with three small switches:

```text
0 0 1  →  0 1 0  →  0 1 0  →  1 0 0
0 1 0  →  0 0 1  →  1 0 0  →  0 1 0
1 0 0  →  1 0 0  →  0 0 1  →  0 0 1
```

**The heights.** For each place between the rows and between the columns, count the ones to the upper left of it, in the target and in the start. The height is the first number minus the second. Here all four heights are 1, so we have a flat square of 2 × 2 blocks. A switch takes away one block from every place in a rectangle. The big switch removes the whole square at once, the three small ones remove it in parts. In the end all heights must be 0.

**A pit that blocks the way.** This is Example 3 of the three authors. The target is

```text
1 0 0 0
1 0 1 1
1 1 0 1
0 0 0 1
```

The start is the left grid below. The heights are 1 in a ring of eight places and 0 in the middle, as in the right picture above. It is one of the two pairs that fail for this ring; that there are exactly two among 256 was known (Newton). In the start only one switch is possible, the one with the rows 1, 4 and the columns 1, 4:

```text
0 0 0 1  →  1 0 0 0
1 1 0 1  →  1 1 0 1
1 0 1 1  →  1 0 1 1
1 0 0 0  →  0 0 0 1
```

It removes one block from all nine places, also from the pit, where there is none. From here one would have to switch backwards in the middle, and this is not allowed.

## Find a way yourself

```sh
python3 switches.py 001/010/100 100/010/001
```

The two grids are written row by row. The program prints the switches one after the other. It works for all pairs of grids whose landscape has no pits. Python 3 is enough.

## How the proof works

1. **Look for a region, not for a rectangle.** We want to lower a rectangle by one block. The four corners of the rectangle must have the right values in the grid, and usually we do not know that. So we look for a region of any shape that has the right values at all its corners.
2. **Walk with the higher ground on the left.** Go along the edges between higher and lower places. Where one has to turn, the value in the grid is always the right one. If the walk crosses itself, one of its two loops is still good. At last we have a closed walk without crossings. There are no pits, so the walk goes around high ground, not around a hole.

   ![Left, the rule of the walk at a crossing of grid lines. Right, a landscape with arrows and a closed walk around a grey region](figure/walk.svg)

3. **Cut the region into rectangles.** Cut it from an inner corner straight to the other side. This gives two smaller regions. In one of the two orders all corners have the right values when their turn comes.

   ![A region that is cut along a dashed line, in two ways](figure/chord.svg)

4. **Repeat.** The lowered landscape has no pits again.

**Our counterexample to the other half** (that there is one of this size was known, see Newton below) is a ring with a tab on its left side. One switch, number 1 in the picture, is always possible and opens the ring. The other three follow in an order that depends on two entries of the grid.

![A ring with a tab, cut into four rectangles, with the order of the switches in the four cases](figure/tab.svg)

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 7 pages. **Start here.** Section 3 has the proof of the main result, Section 4 our short proofs of the known counterexample and of the known 4 × 4 exceptions |
| [switches.py](switches.py) | Finds the switches for two given grids. It follows the proof and tests every claim on the way |
| [check/run.sh](check/run.sh) | Runs all checks and compares with the stored output in [check/logs](check/logs) |
| [check/exhaustive.cpp](check/exhaustive.cpp) | Looks at all pairs of small grids, from the definitions only |
| [check/check.py](check/check.py) | Checks the results of `switches.py` with separate code, the counterexample with its 256 starts, and the grids printed in the paper and here |
| [lean/](lean/README.md) | Lean 4 proof of the main result for every size, and of our 4 × 5 example |
| [figure/figure.py](figure/figure.py) | Draws the pictures |

## Check it yourself

```sh
sh check/run.sh        # about half a minute, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later without packages, and a C++ compiler. The variables `PYTHON` and `CXX` select the programs. The script

- goes through all differences and all starts for the sizes 4 × 4, 4 × 5, 4 × 6 and 5 × 5, together more than two billion pairs, the first two sizes in two ways;
- runs the proof as a program on 3480 random pairs up to 14 × 14 and checks every switch;
- tests the 256 starts of the counterexample, and the 256 starts of the 4 × 4 ring, where exactly two fail;
- plants errors in the programs and in the data, and stops if one of them is not noticed.

If something is wrong, it stops with the line `CHECKS FAILED` and a non-zero exit code. **The proofs do not depend on any of this.**

## Credit and prior work

- **The question, the landscape and the conjecture:** D. Ellison, B. Jouve, L. Stone, *Switching checkerboards*, 2022, [arXiv:2212.07706v1](https://arxiv.org/abs/2212.07706v1), Theorem 3 and Conjecture 1 on page 9. The journal version is *Switching checkerboards in (0,1)-matrices*, Linear Algebra Appl. 680 (2024), 274–292, [doi:10.1016/j.laa.2023.10.008](https://doi.org/10.1016/j.laa.2023.10.008). We could not read it. So we always mean Conjecture 1 of arXiv version 1, and we do not know whether the journal version words it differently.
- **The counterexamples and the 4 × 4 ring:** Tony Newton, three deposits on Zenodo, all earlier than this work:
  - *The fixed-margin obstruction in directed checkerboard switching: minimal counterexamples and exact classification*, 24 November 2026, [doi:10.5281/zenodo.24486283](https://doi.org/10.5281/zenodo.24486283);
  - *Margin-dependent reachability in directed checkerboard switching: exact classification and all-margin counterexamples*, 3 December 2026, [doi:10.5281/zenodo.24802353](https://doi.org/10.5281/zenodo.24802353);
  - *Margin-dependent reachability in directed checkerboard switching: exact classification, all-margin counterexamples and structural sufficiency*, 4 December 2026, [doi:10.5281/zenodo.24805177](https://doi.org/10.5281/zenodo.24805177).

  According to the abstracts, Newton has:
  - the refutation of "only if" for fixed row and column sums, by a pair of 4 × 4 permutation matrices;
  - for the 4 × 4 ring exactly 254 of 256 pairs reachable, and all pairs reachable in 223 of its 225 classes of row and column sums. So the two exceptions in our Corollary 4 were known;
  - a 4 × 5 difference with a hole for which every pair is reachable. So the 4 × 5 case of our Theorem 2(a) was known. Newton's matrix is not ours: there the minimum is five switches, and for ours four are always enough;
  - "a constructive three-row theorem". The abstract does not give the statement. We expect that it contains our Corollary 3 for three rows;
  - other partial results on sufficiency, and a computer verification for all hole-free differences "in six board classes through 4 × 7 and 5 × 6", which goes further than our table;
  - the sentence "General hole-free sufficiency remains open." This is our Theorem 1.

  No abstract says that 4 × 5 is the smallest size over all row and column sums, our Theorem 2(b). The word "minimal" stands there for the 4 × 4 pair and its difference. If it means that no smaller matrix and no other 4 × 4 matrix has a hole, then Theorem 2(b) follows from it and from the two pairs that fail.
- **The same paper in Lean 4:** Google DeepMind, [formal-papers-2022](https://github.com/google-deepmind/formal-papers-2022), folder `arxiv/2212.07706`. According to its description it proves Theorem 3 and states the conjecture as open. It also shows that "only if" fails if the row and column sums are fixed first.
- **The Bruhat order on (0,1)-matrices** is due to R. A. Brualdi and S.-G. Hwang (2004), the **secondary Bruhat order** to R. A. Brualdi and L. Deaett (2007), who also showed that the two are different.
- **Classes where the two orders coincide:** R. Fernandes, H. F. da Cruz, D. Salomão, Order 37 (2020), 207–221, and T. Zhang, H. Yu, Order 40 (2023), 691–698, [arXiv:2208.04572](https://arxiv.org/abs/2208.04572).
- **Grids with two columns:** T. M. Botta, A. Foster, R. Rimányi, *Geometric Bruhat order on (0,1)-matrices*, [arXiv:2311.05531](https://arxiv.org/abs/2311.05531). Lemma 6.8 there is the case of two columns of our Corollary 3 (with at most three rows or at most three columns the two orders coincide).
- **Chains in these orders:** M. Ghebleh, [arXiv:2401.15431](https://arxiv.org/abs/2401.15431).

**What we have not read** for this work: the journal version, the papers of Brualdi and Hwang, of Brualdi and Deaett, of Fernandes, da Cruz and Salomão, and of Ryser. We cite them from the other papers. Of Newton's three deposits we have read only the abstracts. Of the arXiv papers of the other groups we have read only parts, and of the Lean version of Google DeepMind only the description. We have not compared our Lean statements with theirs.

**How we searched.** On 23 December 2026 the web, zbMATH and DataCite were searched with few queries. These searches missed Newton's deposits. A web search on 24 December 2026 found them, when the paper was already finished. Crossref could not be searched on 23 December, arXiv was not searched systematically, and we have no list of papers that cite the source. We found no earlier proof of Theorem 1, but there may be one that we missed. If you know of earlier work, please open an issue.

**What stays open here:** which landscapes with pits are good for every start? And which condition decides the question for a single pair of grids? We do not know whether Newton's full texts say more about this.

## Status

- **The notes** behind the paper were refereed by a second AI session. It proved every step again and wrote its own programs. It found no error in the theorems. It asked for corrections, for example the condition that the difference has zero row and column sums. It also gave a shorter proof of Lemma 6 and the two corollaries. All this is included.
- **When the paper was written,** every step was proved again from the beginning. No step failed. Two proofs were added that this referee had not seen: the short proof of the counterexample from Theorem 1, and the proof of Corollary 4 without a computer.
- **The text of the paper,** with these two proofs, was then refereed by a third AI session. It proved every step again, tested the lemmas with its own programs and compared the quotations with the source. It found no error in the proofs. It asked for small corrections, which are included.
- **In Lean 4** ([lean/](lean/README.md)), without `sorry`: Theorem 1 for every size, the 4 × 5 counterexample, that condition (i) is necessary, Corollary 3, Lemma 5, and that the target is not reachable for the two exceptional 4 × 4 pairs. The Lean proof of Theorem 1 has the same idea as the paper, but it uses no curves in the plane. Not in Lean: the larger sizes in Theorem 2(a), Theorem 2(b), and that all other 4 × 4 classes are without exception. The Lean part was made after the two reviews.
- **On 24 December 2026,** after all this, the credits to Tony Newton were added. No statement and no proof was changed.
- No peer review, no human expert.

## Use of AI

The proofs, the programs, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Ellison, Jouve and Stone for the question and the conjecture, and Tony Newton for the counterexamples and the 4 × 4 ring.

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
