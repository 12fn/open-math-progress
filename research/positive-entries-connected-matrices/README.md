# How many entries of a matrix power are positive?

**In short.** Take a square matrix with entries ≥ 0 and count the positive entries of A, A², A³, … J. L. Palacios (1986) conjectured that this number never falls if the matrix is *connected* (defined below). **This is false.** It holds for matrices with up to 4 rows, and it fails for every larger size.

- **Five rows are enough.** One example has 9, 19, 16 and 25 positive entries in A, A², A³ and A⁴. It can be checked by hand.
- **It fails for every order M ≥ 5,** even for symmetric matrices.
- **The largest fall is known.** From one power to the next, a connected matrix of order M ≥ 4 can lose at most (M − 2)(M − 4) positive entries, and this number is attained. For M = 4 it is 0.

> **Status (24 December 2026):** settled, the conjecture is false for every order M ≥ 5 and true for M ≤ 4. Proved by hand ([PROOF.md](PROOF.md)). The three theorems below are also **proved in Lean 4** ([lean/](lean/)), so a computer has checked every step of a proof. One AI session found the example, and a second one recomputed it. A third one found the bound and wrote the proofs, the Lean file and this page. A further AI session (all are Claude models) refereed the page on 24 December 2026. It proved every step again, found no error in the proofs, and confirmed the numbers for the orders 1 to 5 with its own program. It corrected a sentence about the theorem of Q. Xie and added older results. No human expert has checked the page. We found no earlier answer in the places searched, but four related papers could not be read, see [prior work](#prior-work).

![Left: a network of five people. Person 1 is joined to 2, 3, 4 and 5, and person 2 can also keep a message. Right: three squares that show from whom to whom a message can go in exactly 1, 2 and 3 steps: 9, 19 and 16 pairs.](picture.svg)

## The example by hand

Only the places of the positive entries matter. So write + for a positive number.

```
        A              A²             A³
    0 + + + +      + + 0 0 0      + + + + +
    + + 0 0 0      + + + + +      + + + + +
    + 0 0 0 0      0 + + + +      + + 0 0 0
    + 0 0 0 0      0 + + + +      + + 0 0 0
    + 0 0 0 0      0 + + + +      + + 0 0 0
    9 positive     19 positive    16 positive
```

**As a network.** Five people pass on a message, one step every minute. Person 1 can write to 2, 3, 4 and 5. Each of them can write only to 1. Person 2 can also keep the message for a minute. Entry (i, j) of Aⁿ is positive exactly if the message can go from i to j in **exactly** n steps.

- **After two steps,** a message from 3 has gone to 1 and on to anybody except 1. That is four people. The same holds for messages from 4 and 5.
- **After three steps,** it is back at 1, or it is at 2, if 2 has kept it. That is only two people.

So the three persons 3, 4 and 5 lose 3 · 4 − 3 · 2 = 6 pairs. Person 1 gains only 3, and person 2 already reaches everybody. The sum falls from 19 to 16. After four steps everything is possible.

With M people in place of five, the numbers are 2M − 1, then M² − 2M + 4, then 4M − 4. For M = 10 this is 19, 84, 36.

**Why does this happen?** Without the loop at 2, a message that starts at 1 is back at 1 after every second step, and with one of the others in between. One loop breaks this rhythm only slowly, and three people still feel it after three steps.

## What was asked

**José Luis Palacios**, *A conjecture on a class of matrices*, Časopis pro pěstování matematiky 111 (1986), 337–339, [doi:10.21136/CPM.1986.118278](https://doi.org/10.21136/CPM.1986.118278) (free). The paper begins:

> "Let k(A) be the number of positive elements in a non-negative square matrix A. It is conjectured that for the class of connected matrices, k(Aⁿ) is a non-decreasing function of n. If this result is true, it generalizes a result of Šidák's in [3]."

The definition uses the set S = {1, …, M} and, for a set I of rows, the set F(I) of all columns that have a positive entry in a row of I:

> "An M × M matrix is *connected* if (i) it is irreducible, (ii) for any proper nonempty subset I of S, F(I) ∩ F(Iᶜ) ≠ ∅."

*Irreducible* means, in the picture of the network, that a message can get from every person to every other person in some number of steps. The paper explains (ii) with a chessboard: a rook can visit every row and every column and stop only on positive entries. In our example it can: column 1 joins the rows 2 to 5, and column 2 joins the rows 1 and 2. A note added in proof has an example by Chris Parrish with four rows. It shows that condition (i) cannot be left out. Other authors call matrices with the rook property *chainable* (D. J. Hartfiel and C. J. Maxson, 1975, [doi:10.1016/0012-365X(75)90049-7](https://doi.org/10.1016/0012-365X(75)90049-7)), so the connected matrices are the irreducible chainable ones. Yu. A. Al'pin and I. V. Bashkin (2021, translated 2022, [doi:10.1007/s10958-022-05794-z](https://doi.org/10.1007/s10958-022-05794-z)) prove that these are exactly the irreducible matrices with a condition that A. N. Kolmogorov used in 1949 for a limit theorem on Markov chains.

## The answer

**Theorem 1.** For every M ≥ 5 the matrix with positive entries in row 1 (columns 2 to M), row 2 (columns 1 and 2) and the other rows (column 1) is connected and symmetric, and k(A²) − k(A³) = (M − 2)(M − 4) > 0.

**Theorem 2.** For every connected matrix of order M ≥ 4 and every n ≥ 1, k(Aⁿ) − k(Aⁿ⁺¹) ≤ (M − 2)(M − 4).

**Theorem 3.** For M ≤ 4 the conjecture is true.

**The idea of the proof of Theorem 2.** Suppose that four positive entries lie in different rows and different columns. Each of them saves a row: row i of Aⁿ⁺¹ has at least as many positive entries as row j of Aⁿ, if entry (i, j) of A is positive. This leaves M − 4 rows, and each can lose at most M − 2 entries. If there are no such four entries, then a theorem of Kőnig says that three lines (each one a row or a column) contain all positive entries. So the matrix looks almost like a star, and one can write down all its powers. The whole proof is by hand and takes about two pages: [PROOF.md](PROOF.md).

**When is the conjecture true?**

- **A positive diagonal:** trivially true. The message can always wait, so nothing is ever lost. By a theorem of A. Vrba (1973) nothing is lost either if the diagonal has exactly one zero.
- **M positive entries in different rows and different columns:** true, by a second theorem in the same paper of Vrba (see below).
- **Symmetric matrices:** the example is symmetric, so symmetry does not help from one step to the next. But over two steps nothing is lost: a message can go to a neighbour and back. A symmetric example with zero diagonal is a triangle 1, 2, 3 with three more people who know only 1. It has 12, 30, 27, 36 positive entries.

**All matrices of order 5.** Of the 17,453,521 connected patterns, 440 have a fall. 360 of them fall by 1 and 80 by 3. The 80 are the example and one relative of it, up to the names of the states (rows and columns get the same new numbers). All 440 have at least four zeros on the diagonal. In the picture of the network: at most one of the five people can keep the message.

## Open: how long until everything is positive?

Every connected matrix has a power in which all entries are positive. For this the paper refers to the thesis of Palacios (Berkeley, 1982). For all matrices with this property (*primitive* matrices), the first such power is at most M² − 2M + 2. The paper says that for connected matrices it "seems to be much smaller than this bound, and that is another problem to be studied". We have not solved this. A. Guterman, S. Zhilina and E. Shafeev (2026, [arXiv:2611.33355](https://arxiv.org/abs/2611.33355)) give the first full power for the irreducible matrices at the other extreme: their powers get the rook property as late as possible, only at the power M − 1. For M ≥ 3 these are not connected, so their numbers do not belong in our table. These are the values that we computed:

| M | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|
| largest first full power, connected matrices | 2 | 4 | 6 | 10 | ≥ 13 | ≥ 18 | ≥ 20 | ≥ 26 |
| M² − 2M + 2 | 2 | 5 | 10 | 17 | 26 | 37 | 50 | 65 |

The values up to M = 5 come from all matrices. From M = 6 on, they are the best examples of a random search.

## What is known and what is added

- **Zbyněk Šidák** (1964, [doi:10.21136/CPM.1964.117492](https://doi.org/10.21136/CPM.1964.117492)) showed with a matrix of order 9 that the number can fall for primitive matrices: 18, then 16. That matrix is not connected, because its row 2 has no column in common with any other row. The paper also proves that the number never falls for irreducible matrices with at most one zero on the diagonal.
- **Antonín Vrba** (1973, [doi:10.21136/CPM.1973.117797](https://doi.org/10.21136/CPM.1973.117797)) proved two theorems for all square matrices with entries ≥ 0. If the diagonal has at most one zero, then no positive entry is ever lost. If M positive entries lie in different rows and different columns, then the number never falls. The paper of 1986 does not mention them. Our Lemma 2 extends the second theorem to matrices with fewer such entries. It uses the idea of Vrba's proof and a count of the zeros.
- **Qimiao Xie** (2018, [doi:10.1186/s13660-018-1833-5](https://doi.org/10.1186/s13660-018-1833-5)) proved that the number never falls if A has at least M² − 2M + 2 positive entries. For M = 3 this already contains the conjecture, because a connected matrix has at least 2M − 1 = 5 positive entries. With at most 3 positive entries the number never rises or never falls. So it can go down, for example from 1 to 0. The paper also shows that a star can lose entries: with 1 joined to 2 and 3, and no loop, the numbers are 4, 5, 4. This star is not connected in the sense of Palacios. Our example is such a star with more people and one loop. The paper does not mention connected matrices.
- **Slobodan Filipovski** (2021, [doi:10.26493/2590-9770.1280.4da](https://doi.org/10.26493/2590-9770.1280.4da)) gave another proof of Xie's theorem. We know this from the summary.
- **A wider question** is due to Xingzhi Zhan (2005, quoted by Xie): for which patterns of positive entries does the number never fall? We do not answer it. This page shows that "connected" is not enough for M ≥ 5.
- **Not found in the places searched:** the counterexample for connected matrices, the bound (M − 2)(M − 4), and the case M = 4.

This is a small answer to a small question. The example is simple, and somebody may have noticed it before.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- the papers of Palacios, Šidák, Vrba and Xie, read in full;
- zbMATH: papers that cite Palacios (none) or Šidák (Xie, Filipovski, and an article on Šidák's life), and a title search;
- OpenCitations: no paper is listed as citing Palacios, and four as citing Xie;
- DataCite: seven searches with subject words, and one with the names of the authors (the first 40 of 60 hits);
- one extended web search with the title of the source;
- our own list of results, and public lists of recent proofs made with AI.

**Not read:** the full text of the paper of Filipovski, and the three other papers that cite Xie: C. R. Brower and V. Ponomarenko (2020, matrices with four positive entries), M. Rodriguez Galvan, V. Ponomarenko and J. Salvadore Sabio (2021, five positive entries), and Yuan Lu (2025, [doi:10.1088/1742-6596/3119/1/012038](https://doi.org/10.1088/1742-6596/3119/1/012038), matrices with given term rank). The term rank is the number t in our Lemma 2, so the last paper may contain a similar lemma. **The word *chainable*** was searched in zbMATH and DataCite. We searched the full texts of four papers in Russian, 2020 to 2025, by words and read the parts on powers ([doi:10.1007/s10958-021-05364-9](https://doi.org/10.1007/s10958-021-05364-9), [doi:10.1007/s10958-022-05794-z](https://doi.org/10.1007/s10958-022-05794-z), [doi:10.1007/s10958-023-06443-9](https://doi.org/10.1007/s10958-023-06443-9), [doi:10.1007/s10958-026-08483-3](https://doi.org/10.1007/s10958-026-08483-3) are the translations) and of two preprints of 2026 ([arXiv:2611.33355](https://arxiv.org/abs/2611.33355), [arXiv:2611.10951](https://arxiv.org/abs/2611.10951)). None of the six mentions Palacios, counts the positive entries of powers, or gives a bound for the first full power that is special to connected matrices. The paper of Hartfiel and Maxson (1975) was not read. **Not searched:** GitHub, Crossref and arXiv (except these two preprints).

## Checking

```sh
sh check.sh                                        # about two seconds, needs Python 3.9
g++ -O2 -o order5 order5.cpp && ./order5 5         # all matrices of order 5, a few seconds
```

[check.py](check.py) uses whole numbers only. It checks the example for M = 3 to 12, also with ordinary matrix products, and all matrices of order 2, 3 and 4. It tests the Lemmas 2 and 3 and the bound on 9,000 random connected matrices of order 4 to 9, and Lemma 4 on 272 matrices of the form that it is about. It also checks the examples of the older papers and the numbers on this page ([check.out](check.out)). At the end, five false statements must be recognised as false ("planted errors" in the output). [order5.cpp](order5.cpp) goes through all matrices of order 5.

The folder [lean/](lean/) has the Theorems 1, 2 and 3 in **Lean 4** with Mathlib, with the definition of the paper, for real matrices. It has no gaps (`sorry`) and uses the three standard axioms only. The numbers for order 5, the table and the symmetric example with zero diagonal are not in Lean. [picture.py](picture.py) draws the picture.

## Use of AI

The example, the proofs, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). One AI session found the example, and a second one recomputed it. A third one read the older papers, found the bound with its proof, wrote the Lean file and this page. A fourth one refereed it. No human expert has checked it. The work was directed by Finnegan Norris. Please cite Palacios for the question.
