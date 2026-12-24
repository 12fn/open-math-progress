# The inverse of a band matrix: how large can a row sum be?

**In short.** A is a positive definite matrix with few non-zero entries in each row, for example a tridiagonal one. S. Demko (1986) bounded the largest row sum of |A⁻¹| by a constant times ‖A‖₂^(1/4) ‖A⁻¹‖₂^(5/4), and conjectured, according to a review of the paper, that the exponent 5/4 can be lowered to 1. **It cannot be lowered at all.** Tridiagonal matrices already show this. The inequality itself is not in doubt.

- **Five rows by hand.** For the matrix below, A⁻¹ has the largest eigenvalue 1 and a row with the sum 23/17.
- **No constant exists.** For tridiagonal n × n matrices the largest row sum of |A⁻¹| can be as close as we like to (1 + √n)/2 times ‖A⁻¹‖₂. This is also the limit for all positive definite n × n matrices. So a bound that uses only n and ‖A⁻¹‖₂ gains nothing from the band structure. A bound that also uses ‖A‖₂ does gain from it: this is Demko's inequality.
- **5/4 is the right exponent.** There are tridiagonal matrices with ‖A‖₂ = 1 and ‖A⁻¹‖_∞ > ‖A⁻¹‖₂^(5/4) / 5, with ‖A⁻¹‖₂ as large as we like.

![Top: nine bars of heights 1, 1, 1, 1, 4, 1, 1, 1, 1; peak times sum divided by the sum of squares is 4 times 12 / 24 = 2. Bottom: for tridiagonal matrices the ratio of the two norms grows like half the fourth root of the condition number, and it is always below 2.52 times the fourth root.](picture.svg)

> **Status (24 December 2026):** settled in the reading explained [below](#what-was-asked): the conjecture is false. Proved by hand ([PROOF.md](PROOF.md)). The main statements are also **proved in Lean 4** ([lean/](lean/)), so a computer has checked every step of a proof. One AI session found the example, and another AI session found the sharp statements, wrote the proofs, the Lean file and this page. A further AI session (also a Claude model) refereed the page on 24 December 2026. It derived every step again, found no error in the proofs, confirmed the numbers with its own exact program, and derived in Lean that the conjecture fails with the condition of the review word for word, even with any function of k and ‖A‖₂ as the constant (this last file is not in the folder). It corrected some wording about the inequality and the older work. No human expert has checked the page. We know the paper of 1986 only from its review, and the inequality also from two later papers that quote it. So the exact words of the conjecture may differ. We found no earlier answer in the places searched, see [prior work](#prior-work).

## The two norms, and an example by hand

A is a symmetric matrix with positive eigenvalues.

- ‖A‖₂ is the largest eigenvalue of A. So ‖A⁻¹‖₂ is 1 divided by the smallest eigenvalue of A.
- ‖A⁻¹‖_∞ is the largest row sum of A⁻¹, taken with absolute values. If A x = b is solved and every entry of b has an error of at most 1, then ‖A⁻¹‖_∞ is the largest possible error of an entry of x.

For symmetric matrices ‖A⁻¹‖_∞ is never smaller than ‖A⁻¹‖₂. How much larger can it be? Take

```
      2  -1   0   0   0
     -1   6  -2   0   0
A =   0  -2   3  -2   0
      0   0  -2   6  -1
      0   0   0  -1   2
```

**The eigenvalues.** For x = (x₁, …, x₅) we have

⟨Ax, x⟩ = |x|² + (x₁ − x₂)² + (2x₂ − x₃)² + (x₃ − 2x₄)² + (x₄ − x₅)².

So no eigenvalue is smaller than 1. The four squares are zero for v = (1, 1, 2, 1, 1), and Av = v. So the smallest eigenvalue is 1, and ‖A⁻¹‖₂ = 1.

**The row sum.** Multiply A by (15, 13, 23, 13, 15). The result is (17, 17, 17, 17, 17). For example, the third row gives −26 + 69 − 26 = 17. So A⁻¹ takes (1, 1, 1, 1, 1) to (15, 13, 23, 13, 15)/17. The third row of A⁻¹ has the sum 23/17, about 1.35, and ‖A⁻¹‖_∞ ≥ 23/17.

**Why it can become large.** Keep the squares and replace |x|² by e |x|² with a very small e. Then A⁻¹ is almost (1/e) times the projection to the line through v, that is, the map that sends every point to the nearest point of this line. The row of the peak in this projection has the sum

peak × sum / sum of squares.

For v = (1, 1, 2, 1, 1) this is 2 · 6/8 = 1.5. For a peak 4 among eight ones it is 4 · 12/24 = 2. For a peak 101 among 9,999 ones it is 50.5. The plain is long, so it has a large sum. The peak is high, so its row gets all of this sum. And the sum of squares stays moderate. A tridiagonal matrix is able to have such a vector, because one changed link in a chain is enough to make the peak.

## What was asked

**S. Demko**, *Spectral bounds for ‖A⁻¹‖_∞*, Journal of Approximation Theory 48 (1986), 207–212, [doi:10.1016/0021-9045(86)90005-5](https://doi.org/10.1016/0021-9045(86)90005-5). We could not read the paper. The review in zbMATH (document 4002725) says, in our notation, that A is a positive definite Hermitian matrix, and:

> "if A^m has no more than km non-zero entries in each row then we obtain ‖A⁻¹‖_∞ ≤ 33 √k ‖A‖₂^(1/4) ‖A⁻¹‖₂^(5/4). The author conjectures that the index 5/4 could be lowered to 1, perhaps with associated changes in the remaining quantities."

**How we read it.** Multiply A by a number t > 0. Then the left side is divided by t. So in a bound C ‖A‖₂^a ‖A⁻¹‖₂^b the exponents must satisfy b = a + 1. For b = 1 this leaves

‖A⁻¹‖_∞ ≤ C(k) ‖A⁻¹‖₂.

The "remaining quantities" are the power of ‖A‖₂, which has to disappear, and the constant, which may depend on k in any way. This is false. In all our examples A is tridiagonal, so A^m has at most 2m + 1 ≤ 3m non-zero entries in a row for every m ≥ 1, and k = 3 is fixed.

One could allow even more, namely any function of k and ‖A‖₂ in place of the constant. This does not help either, because the examples can have ‖A‖₂ = 1. The *condition number* ‖A‖₂ ‖A⁻¹‖₂ is the largest eigenvalue of A divided by the smallest one. By Theorem 2 below, a factor that grows slowly with it, for example its logarithm, is not enough either. A dependence on the size n does help: with the factor (1 + √n)/2 the exponent 1 is right for all positive definite matrices. But then the condition on the non-zero entries plays no role, and Demko's inequality has no n in it.

The review does not say whether the matrices are finite. A. G. Baskakov (1997) quotes the inequality for infinite matrices. For them the answer is the same: continue the diagonal of a finite example with the number ‖A‖₂. This changes none of the norms.

## The answer

**Theorem 1.** Let n ≥ 1. For every positive definite n × n matrix, ‖A⁻¹‖_∞ ≤ (1 + √n)/2 · ‖A⁻¹‖₂. No smaller number is enough for all tridiagonal ones.

**Theorem 2.** For all real numbers C and b < 5/4 there is a tridiagonal positive definite matrix A with ‖A‖₂ = 1 and ‖A⁻¹‖_∞ > C ‖A⁻¹‖₂^b.

**Theorem 3.** Demko's inequality holds with the constant 2 in place of 33, if the condition on the non-zero entries is stated with distances: at most km indices can be reached from any index i in at most m steps along non-zero entries, for every m ≥ 1. This asks for a little more than the condition in the review, so Theorem 3 does not contain Demko's theorem. For matrices whose non-zero entries lie within b places of the diagonal both conditions hold with k = 3b.

The matrix for Theorems 1 and 2 belongs to the form

(s x₀ − x₁)² + (x₁ − x₂)² + … + (x_(n−2) − x_(n−1))² + e |x|²,

with s = 1/(1 + √n). A short calculation with one explicit vector gives

‖A⁻¹‖_∞ / ‖A⁻¹‖₂ ≥ (1 + √n)/2 divided by 1 + e n(n − 1)/2.

| n | limit (1 + √n)/2 | value for e = 2/(n(n − 1)) |
|---|---|---|
| 4 | 1.5 | 1.321 |
| 9 | 2 | 1.698 |
| 25 | 3 | 2.463 |
| 100 | 5.5 | 4.388 |
| 400 | 10.5 | 8.244 |

For e → 0 the first column of values is reached in the limit. For e = 2/(n(n − 1)) the condition number ‖A‖₂ ‖A⁻¹‖₂ is at most 2n². So the ratio ‖A⁻¹‖_∞ / ‖A⁻¹‖₂ is at least a fixed multiple of the fourth root of the condition number, and this gives Theorem 2.

**The constant.** For tridiagonal matrices the ratio is at most 2.52 times the fourth root of the condition number. There are also examples with condition numbers as large as we like and with a factor above 0.499; every number below 1/2 is possible here. We do not know the best constant for large condition numbers.

**Small integers or a diagonal of ones do not help.** There is also no constant C with ‖A⁻¹‖_∞ ≤ C ‖A⁻¹‖₂ for the matrices A = M + eI, where e > 0 and M is tridiagonal with integer entries between −2 and 5. And there is none for the tridiagonal matrices with all diagonal entries equal to 1 ([PROOF.md](PROOF.md), Section 7).

## What is known and what is added

- **Demko's inequality** with the exponents 1/4 and 5/4 is the main theorem of the paper of 1986. Nothing here speaks against it. The examples show that its exponents are already the best ones.
- **The number (1 + √n)/2** is old. A. Sobczyk had it in 1941 for projections (*Projections in Minkowski and Banach spaces*, Duke Math. J. 8 (1941), 78–106, [doi:10.1215/S0012-7094-41-00804-9](https://doi.org/10.1215/S0012-7094-41-00804-9); we know this from the review). Take ℝⁿ with the maximum norm, and for each subspace the smallest norm of a projection onto it. For n = 4, 16, 64, … the largest of these numbers is (1 + √n)/2. The review also shows the tool, the matrix 2P − I for a projection P. The upper bound in Theorem 1 uses the same tool for A⁻¹ in place of P.
- **Decay of the entries.** S. Demko, W. F. Moss and P. W. Smith (*Decay rates for inverses of band matrices*, Math. Comp. 43 (1984), 491–499, [doi:10.1090/S0025-5718-1984-0758197-9](https://doi.org/10.1090/S0025-5718-1984-0758197-9)) showed that the entries of A⁻¹ become exponentially small away from the diagonal. The rate depends on the condition number, and so do the row sums here.
- **Classes where a constant is enough.** By the review, the paper of 1986 has equality of the two norms for a class of infinite Toeplitz matrices. For the Gram matrices of B-splines a bound that does not depend on the knots is a famous theorem of A. Yu. Shadrin (Acta Math. 187 (2001), 59–137, [doi:10.1007/BF02392832](https://doi.org/10.1007/BF02392832)), conjectured by C. de Boor. Nothing here touches these results.
- **Theorem 3** is added to make the page complete. Its proof takes one page. The idea is standard for such decay estimates: multiply each entry of a vector by its distance from a fixed place, and compare the results of doing this before and after A is applied (the difference is called a *commutator*).
- **Not found elsewhere:** the answer to the conjecture.
- **Not answered:** the best constant in Demko's inequality.

This is a small answer to a side question. The example is simple once one looks for it.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- OpenCitations: the 15 papers listed as citing the paper of 1986, by title. Most are on statistics with splines. The nearest are on inverses of operators. A. G. Baskakov quotes Demko's inequality in two papers (Izv. Math. 61 (1997), 1113–1135, [doi:10.1070/im1997v061n06ABEH000164](https://doi.org/10.1070/im1997v061n06ABEH000164), and J. Math. Sci. 137 (2006), 4885–5036, [doi:10.1007/s10958-006-0286-4](https://doi.org/10.1007/s10958-006-0286-4)), for infinite matrices whose non-zero entries lie near the diagonal. Both papers add the bound ‖A⁻¹‖_p ≤ 16 ‖A‖_s ‖A⁻¹‖_s² for tridiagonal matrices and all p and s. We read only these passages, in the Russian originals. They do not mention the conjecture and do not ask whether the exponents are the best ones. E. Yu. Guseva (2021) only lists the paper among works on decay. Of the paper by E. Yu. Guseva and V. G. Kurbatov (2023) we read only the abstract;
- zbMATH: the 11 papers listed there as citing it, by title; the 176 papers found there that cite the work on decay of S. Demko, W. F. Moss and P. W. Smith (1984) or of S. Demko (1977), by title, with the reviews of the near ones (for about half of the 176 no review text is available there); the later papers of S. Demko, by title; and title searches on inverses of band and tridiagonal matrices, on their norms, their bounds and their decay, with the reviews of the near hits;
- DataCite: searches on inverses of band and tridiagonal matrices, by title;
- one extended web search with the title of the paper and the words of the conjecture. It gave nine links, all on decay and none on the conjecture as far as the list shows; we did not open them;
- our own list of results, and public lists of recent proofs made with AI.

**Not searched:** GitHub, Crossref, and the text of the paper itself. A remark inside a paper on another subject can have been missed.

## Checking

```sh
sh check.sh          # about three seconds, needs Python 3.9
```

[check.py](check.py) works with exact fractions. It checks the example with five rows, the matrices of the table, the explicit vector of the proof, and a closed formula for the row sum. It tests both upper bounds on 400 random tridiagonal matrices. The lines about the constant 1/2 and about the diagonal of ones use decimal numbers. At the end, four false statements must be recognised as false ("planted errors" in [check.out](check.out)). [picture.py](picture.py) draws the picture. The folder [lean/](lean/) has Theorems 1, 2 and 3 for real matrices in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only. The constants 2.52 and 1/2 and the last section of the proof are not in Lean.

## Use of AI

The example, the proofs, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite S. Demko for the inequality and the question.
