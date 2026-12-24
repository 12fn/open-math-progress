# How fast can one state be left in a system that calms down slowly?

**Credit first.** R. Drnovšek asked in 2021 for the smallest possible ratio k_n of two numbers that belong to a nonnegative n × n matrix with a zero on the diagonal. **That k_n tends to 0 as n grows was proved by A. Gregosiewicz**, arXiv [2612.21502](https://arxiv.org/abs/2612.21502)v2 (22 December 2026), Section 11.4. This page is about fixed n. Gregosiewicz writes that the argument there "does not determine the infimum for a fixed dimension".

**In short.** A system jumps at random between n states. Disturbances of its long-run balance die out, each at its own rate. Suppose that no disturbance dies out faster than at rate s. Can one state still be left much faster than s? Yes, but not arbitrarily fast. We show:

- The rate at which a state is left is at most (1 + √n)/2 times s. For the matrices this says **k_n ≥ 2/(1 + √n)**. The proof takes half a page.
- **k_4 = 2/3 and k_5 = 5/8.** The matrices that reach these values are Drnovšek's.
- Drnovšek's matrices give k_n ≤ n/(2(n − 1)). This is the exact value for n = 2, 3, 4, 5. **It is not the exact value for any n ≥ 7**, by exact computation for n = 7, 8 and 11. For n = 6 the question is open.

![Left: four states. State 1 is left at rate 6, the others at rate 2, all decay rates are 4. Right: bounds for k_n for n from 2 to 20. The lower bound meets the known example up to n = 5. Certificates for n = 7, 8, 11 lie below the known example.](picture.svg)

> **Status (24 December 2026):** proved by hand ([PROOF.md](PROOF.md)). The bound and the values k_2 to k_5 are also checked in [Lean 4](lean/README.md). The results for n = 7, 8 and 11 are exact computations ([check.py](check.py)). One AI session found the results, a second one checked every step and wrote this page. A third session refereed the page, with its own programs. No human expert has checked it. We found no earlier source for the statements marked "added here", see [prior work](#prior-work).

## An example by hand

Four states, with these jump rates (jumps per minute, say):

1 → 2 at rate 6, 2 → 3 at rate 2, 3 → 1 at rate 1, 3 → 4 at rate 1, 4 → 2 at rate 2.

The states are left at the rates 6, 2, 2, 2. The matrix of this system has the eigenvalues 0, −4, −4, −4. So every disturbance dies out like e^{−4t}, up to a power of t. But state 1 is left at rate 6.

**Why not faster?** Two sums must fit. Let the rates of leaving be q_1, …, q_4 and the decay rates x_1, …, x_4, where one x_i is 0.

- The sums are equal: 6 + 2 + 2 + 2 = 12 = 4 + 4 + 4.
- The sum of the squares of the x_i is at least the sum of the squares of the q_i: 4² + 4² + 4² = 48 and 6² + 2² + 2² + 2² = 48.

One large q_1 makes the second sum of squares large. The x_i are at most 4, and three of them can be different from 0. So 48 is the limit, and it is reached here. The [proof](PROOF.md#2-the-lower-bound) also covers other sums and complex eigenvalues. With four states, 6/4 is the largest possible ratio. This is k_4 = 4/6 = 2/3.

## The statements

For a square matrix A let r(A) be the spectral radius, the largest modulus of an eigenvalue. Let s(A) be the spread, the largest distance between two eigenvalues. For n ≥ 2 let

k_n = inf { s(A)/r(A) : A is a nonnegative n × n matrix with a zero on the diagonal and r(A) > 0 }.

1. **k_n ≥ 1/D_n ≥ 2/(1 + √n)**, where D_n is the largest of the numbers (m + √(m(n − 1)(n − m)))/n for m = 1, …, n − 1.
2. **k_n = n/(2(n − 1)) for n = 2, 3, 4, 5**, that is 1, 3/4, 2/3, 5/8.
3. For n ≥ 6, k_n is strictly larger than 1/D_n.
4. k_7 < 0.5715, k_8 < 0.5455, k_11 < 0.4987. So k_n < n/(2(n − 1)) for all n ≥ 7.

| n | lower bound of 2021 | lower bound here | upper bound | from |
|---|---|---|---|---|
| 4 | 0.5615 | **2/3** | **2/3** | Drnovšek's matrix |
| 5 | 0.3874 | **5/8** | **5/8** | Drnovšek's matrix |
| 6 | 0.3660 | 0.5811 | 0.6 | Drnovšek's matrix |
| 7 | 0.3483 | 0.5491 | 0.5715 | certificate |
| 8 | 0.3333 | 0.5246 | 0.5455 | certificate |
| 11 | 0.2989 | 0.4634 | 0.4987 | certificate |

The lower bounds are rounded down.

**From matrices to systems with jumps.** Let Q be the matrix of the jump rates, with the negative rate of leaving state i in place (i, i). If q is the largest rate of leaving, then A = Q + qI is nonnegative and has a zero on the diagonal. Its spectral radius is q. The proof uses the spread s(A) only as a bound for the numbers r(A) − Re λ, and these are the decay rates. So the same bound holds with the largest decay rate in place of s(A).

## A constant of Kingman

J. F. C. Kingman studied a closely related question in 2006. Let Q be an N × N matrix of jump rates (states may also be left for good), and let all eigenvalues have real part at least −1. How large can the norm of Q be? The norm is the largest sum of the absolute values in a row. Let κ_N be the supremum (Kingman writes k_N). Kingman proved κ_N ≤ 2√N and wrote about a consequence of this bound: "This is certainly not best possible."

The argument above gives **κ_N ≤ 1 + √N**, and the exact values **2, 8/3, 3, 16/5 for N = 2, 3, 4, 5**. The value 8/3 is reached by an example that is already in Kingman's preprint. (There it is used only for 4/3 ≤ κ_3, in (5.15). State 1 is left at rate 4 and the largest decay rate is 3, but the norm is 8.)

By an inequality of Kingman, ‖e^{−Q}‖ ≤ M then implies ‖Q‖ ≤ (1 + √N) ln M. For fixed M and large N another bound is better: Gregosiewicz proves ‖Q‖ ≤ M − 1 for all N.

**A warning.** We read Kingman's preprint, and it has the bound 2√N only. We do not know whether someone has improved it since.

## What was asked

- **R. Drnovšek**, *Lower bounds for the spread of a nonnegative matrix*, Math. Inequal. Appl. 24 (2021), 793–799, [doi 10.7153/mia-2021-24-55](https://doi.org/10.7153/mia-2021-24-55). On page 799, where C_n(0) is the set of matrices described above: "It would be interesting to know the following infimum k_n := inf { s(A)/r(A) : A ∈ C_n(0) }. By Theorem 2.6, we have k_n ≥ 2/(2 + √(2n))."
- **J. F. C. Kingman**, *Spectra of positive matrices and the Markov group conjecture*, preprint [NI06031](https://api.newton.ac.uk/website/v0/events/preprints/NI06031), Isaac Newton Institute, Cambridge, 2006. Theorem 3 has the bound 2√N, in (3.9). The sentence quoted above is about (5.13), where the bound 2√N is applied to the diagonal entries of a matrix. There the argument here gives (1 + √N)/2 in place of 2√N, see [PROOF.md](PROOF.md#4-kingmans-constants).

## What is known and what is added

- **Known, Drnovšek (2013 and 2021):** k_2 = 1, k_3 = 3/4, k_4 ≥ 4/(3 + √17) = 0.5615…, k_n ≥ 2/(2 + √(2n)), and k_n ≤ n/(2(n − 1)). The last number is the exact minimum if only matrices with two different eigenvalues are allowed. The tool, an inequality between the trace and the trace of the square, is also used there. It goes back to R. Loewy and D. London, and to C. R. Johnson.
- **Known, Gregosiewicz (2026):** k_n tends to 0, and Kingman's constants tend to infinity.
- **Added here:** the four statements above (statement 2 only for n = 4 and n = 5), and the sharper bound and the four exact values for Kingman's constants.

The proof of the lower bound is short, and an expert may find it easy.

**Open:** the value of k_6, which lies between 0.5811 and 0.6, and how fast k_n tends to 0. In a numerical search we found nothing below 0.6 for n = 6. This is no proof.

## Prior work

**The search (24 December 2026).** We found no earlier source for the statements marked "added here" in these places:
- OpenCitations: one paper that cites Drnovšek 2021, A. Frakis and S. Soltani, *Further bounds for the spread of a matrix*, Boll. Unione Mat. Ital. 17 (online 2023), [doi 10.1007/s40574-023-00367-7](https://doi.org/10.1007/s40574-023-00367-7). By its abstract it is about normal, general and partitioned matrices. We did not read the full text. Five papers cite Drnovšek 2013. By their titles they are about other questions (ranks, tropical matrices, sign matrices);
- six extended web searches in two sessions, for the question, for papers that cite Drnovšek, and for papers that cite Kingman. They found the paper of Gregosiewicz;
- DataCite, titles and abstracts: only Drnovšek's paper of 2013;
- public lists of results of AI-assisted projects.

**Not done:** Crossref, zbMATH and GitHub were not searched. OpenCitations does not yet list the paper of Gregosiewicz, so its lists are not complete. Drnovšek's paper of 2013 (Linear Algebra Appl. 439, 2381–2387, arXiv 1307.0964) was not read in full. We rely on the summary in the paper of 2021.

**Also relevant:** D. Kmita and C. Lizama, arXiv 2612.11188 (2026), and J. Glück, arXiv 2004.05995, on the Markov group conjecture. We know them only from the paper of Gregosiewicz and from search results.

## Checking

One AI session found the results. A second session proved every statement again by hand, computed the eigenvalues of the three large matrices with a different program and 60 digits, read Kingman's preprint, and wrote the Lean file and this page. A third session refereed the page. It proved the statements again, also the constants of Kingman, checked the three certificates with its own exact program, and compared the Lean statements with the page and the paper of 2021. Its corrections are included. There has been no peer review.

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

[check.py](check.py) checks the examples and the certificates for n = 7, 8, 11 with exact fractions ([check.out](check.out)). The matrices are in [matrices.json](matrices.json). It also tests the lower bound for random matrices with floating point numbers. Planted errors must be caught. [picture.py](picture.py) draws the picture. The [Lean file](lean/README.md) has its own check.

## Use of AI

The proofs, the Lean file, the programs, the picture, the search and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Drnovšek for the question and the matrices, and Gregosiewicz for the limit of k_n.
