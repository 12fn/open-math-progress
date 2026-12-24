# The median and the mode of the Poisson distribution of order k

## In short

Customers arrive at a shop in groups. There are groups of 1, of 2, and so on up to k people. For every size the number of groups is random (a Poisson number), independent of the others, and has the same average λ. How many customers come in total?

The *average* is easy: λ·k(k+1)/2. But which number is the **most likely** one (the mode), and which one is in the **middle** (the median), so that at most half of the days are below it and at most half above it? In 2023 S. R. Mane found two simple formulas by computation and stated them as conjectures. **We prove both, with the help of a computer.** If the average is a whole number n, then

- **the median is n minus the whole part of (k+4)/8,** as soon as every size has at least one group on average,
- **the most likely number is n minus the whole part of (3k+5)/8,** as soon as every size has at least two groups on average. It is the only one.

![Left: bar chart for groups of 1 to 4 customers with two groups of each size on average. The highest bar is at 18, the median at 19, the average at 20. Right: mean minus mode and mean minus median against k. They are staircases along the lines 3k/8 and k/8](figure/groups.svg)

**Try it in a spreadsheet.** Take groups of 1 to 4, two of each size on average, so 20 customers on average. The formulas say: median 20 − 1 = 19, mode 20 − 2 = 18.

- Put 0, 0, 0, 1 into A1 to A4. Put `=2*(A4+2*A3+3*A2+4*A1)/(ROW()-4)` into A5 and copy it down to A104. Row 4 + j is now the chance of j customers, up to a common factor.
- Mode: `=MATCH(MAX(A1:A104),A1:A104,0)-4` gives 18.
- Median: `=SUM(A1:A22)/SUM(A1:A104)` (at most 18 customers) gives 0.451 and `=SUM(A1:A23)/SUM(A1:A104)` (at most 19) gives 0.503. So the middle is 19.

| customers | 17 | 18 | 19 | 20 | 21 |
|---|---:|---:|---:|---:|---:|
| chance in percent | 5.122 | **5.194** | 5.178 | 5.078 | 4.905 |

- **What "proved" means here.** The proof is *computer-assisted*. A hand-written argument reduces the claim to inequalities, which are verified in interval arithmetic for all large cases at once, and to a list of 659,803 pairs (k, n), which are computed with a proved bound for the rounding errors. Two separately written programs do each part. It is **not formally verified**.
- **What is routine and what is not.** For one fixed k and very large n the formulas follow from a textbook method (Edgeworth expansion). The work is in an error bound that holds for all k at the same time, down to the stated start of the range.
- **A related conjecture is false.** For k = 2 and λ = 4/3 a conjectured lower bound for the mode fails. See below, it can be checked by hand.
- **Status.** Two AI referees worked with programs of their own. The first checked the notes behind the paper, the second the text of the paper and the programs. They asked for corrections, which are made. The second found a small gap in one step of the computer-assisted part, which is closed. Nothing is checked in Lean, nothing is peer reviewed, and no human expert has read it.

## What is proved

Let $`X=N_1+2N_2+\dots+kN_k`$ with independent Poisson variables of mean λ, let $`\kappa=k(k+1)/2`$, and let $`k\ge2`$. The mean of X is κλ.

1. **The two formulas** (Conjectures 3.1 and 4.1 of [arXiv:2309.05190](https://arxiv.org/abs/2309.05190)). If κλ = n is an integer, then

```math
\text{median}=n-\Bigl\lfloor\frac{k+4}8\Bigr\rfloor\ \ (n\ge\kappa),\qquad \text{mode}=n-\Bigl\lfloor\frac{3k+5}8\Bigr\rfloor\ \ (n\ge2\kappa),
```

In the range for the mode there is only one.

2. **Between two integer means** the mode moves exactly once, by one step (Conjecture 4.4 there). So for real λ ≥ 2 there are never three modes, and two modes are always neighbours.
3. **The next term.** The mean at which the median or the mode moves is known, for each fixed k, up to an error of order $`1/n^2`$, with exact constants in place of the fitted ones.
4. **Below the stated range.** For large k the median formula holds down to every λ above 11/80, and the mode formula down to every λ above 15/16. Below these numbers they fail for infinitely many k.
5. **The false bound.** Conjecture 5.2, part 1, of [arXiv:2310.00827](https://arxiv.org/abs/2310.00827) says that a unique mode, if it is not zero, is larger than ⌊κλ⌋ − k. For k = 2 and λ = 4/3 the chances of 0, 1, 2, 3, 4 are in the ratio

```math
1:\tfrac43:\tfrac{20}9:\tfrac{176}{81}:\tfrac{536}{243}=1:1.333:\mathbf{2.222}:2.173:2.206 .
```

All later ones are smaller. So the mode is 2, and ⌊κλ⌋ − k = 4 − 2 = 2 is not smaller. The example itself is from the same paper (page 12), where it shows that the bound with ≥ can be an equality. For λ ≥ 2 the strict bound is true.

Table 2 of the paper lists all conjectures of the two papers and what follows for each.

## Why it is true, and why the number 8

The distribution is close to a bell curve with a longer tail on the right. For such a curve the median lies about $`\kappa_3/(6\sigma^2)`$ below the mean and the mode about three times as far, where $`\kappa_3`$ is the third cumulant and $`\sigma^2`$ the variance. With K = 2k + 1 these two distances are

```math
\frac1{16}\Bigl(K-\frac1K\Bigr)\qquad\text{and}\qquad\frac3{16}\Bigl(K-\frac1K\Bigr).
```

Both values must be integers, so the distance is rounded: *subtract the integer nearest to K/16, or to 3K/16.* That is what the two formulas say. The conjecture paper notes that the reason for the number 8 "is unknown". It comes from κ = (K² − 1)/8.

Rounding is safe only if the value is not too close to a half-integer. Since K is odd, K/16 and 3K/16 are always at least 1/16 away from one. So it is enough that all other errors together stay below about 1/16. The paper writes the sign of "chance of m+1 minus chance of m" as the sign of an integral, and bounds everything beyond the main term explicitly, for all k at once.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 10 pages. **Start here.** Section 3 has the error bound, Section 4 the rounding argument, Section 6 the step between integer means |
| [check/bounds.py](check/bounds.py), [check/certify.py](check/certify.py) | Analytic part, first program: interval arithmetic |
| [check/second/analytic.py](check/second/analytic.py) | Analytic part, second program, by the first AI referee |
| [check/finite.cpp](check/finite.cpp) | Finite part, first program, and the thresholds below the stated range |
| [check/second/finite.cpp](check/second/finite.cpp) | Finite part, second program, by the first AI referee |
| [check/constants.py](check/constants.py) | The exact constants, with computer algebra |
| [check/exact.py](check/exact.py) | The examples of this page, and tests of all results in fractions and long integers |
| [check/remainder.py](check/remainder.py) | A test of the error bound by numerical integration |
| [check/logs/](check/logs/) | Stored outputs |
| [figure/figure.py](figure/figure.py) | Draws the picture above and the figure of the paper |

## Check it yourself

```sh
sh check/run.sh         # about 45 seconds on one core, should end with ALL CHECKS PASS (sample of the finite part)
sh check/run.sh full    # the whole finite part with both programs: about 9 minutes
cd paper && tectonic -X compile paper.tex
```

This needs g++ with C++17, and Python 3.9 or later with sympy, mpmath and numpy. The variable `PYTHON` selects the Python program. The rounding bound needs a `long double` with a 64-bit mantissa, as on x86 processors. **Do not compile with `-ffast-math`.** The programs refuse to compile in both cases.

**What the short check covers.** The whole analytic part with both programs, the whole finite part for the median, and for the mode the cases k = 2 to 60 and k = 199. Only the full check covers the mode for all k up to 199.

**What the programs do not show.** They verify inequalities. That these imply the theorems is proved in the paper. The compiler, the processor and the interval arithmetic of mpmath are trusted. Everything ran on one machine.

## Credit and prior work

- **The formulas and the conjectures:** S. R. Mane, "Asymptotic results for the Poisson distribution of order k", [arXiv:2309.05190](https://arxiv.org/abs/2309.05190), and "Analytical proofs for the properties of the probability mass function of the Poisson distribution of order k", [arXiv:2310.00827](https://arxiv.org/abs/2310.00827).
- **Known cases of the mode:** C. Georghiou, A. N. Philippou and A. Saghafi, "On the modes of the Poisson distribution of order k", Fibonacci Quarterly 51 (2013), 44–48, [arXiv:1204.3186](https://arxiv.org/abs/1204.3186), for integers λ and k ≤ 5, with bounds for all k. For small λ also Philippou (2014) and Kwon and Philippou (2023).
- **The nearest method:** J. P. Buhler, A. C. Gamst, R. L. Graham and A. W. Hales, "Explicit error bounds for lattice Edgeworth expansions", [arXiv:1710.08845](https://arxiv.org/abs/1710.08845). They compare the mean and the median of sums of one bounded variable with explicit errors.

**What was not read.** Several related papers were known to us only through quotations: Philippou 2014, Kwon and Philippou 2023, Hirano, Hipp and Mattner, and, on the Poisson median, Choi, Alm, and Adell and Jodrá. Gaunt and Merkle was read only in part.

**What the searches found.** AI sessions searched arXiv, DataCite, zbMATH, Crossref, Zenodo and the web on 23 December 2026 and found no proof of the two formulas. Issues and pull requests on GitHub were searched for the two arXiv numbers on the same day: nothing found. Work that is not indexed can be missed. If you know of earlier work, please open an issue.

## What is still open

- From which n on do the distances in point 3 decrease? Conjectures 3.6 and 4.5 name a start. We only prove that there is one.
- The bound "mode ≥ ⌊κλ⌋ − k" for λ < 2.
- An explicit k from which point 4 holds. For k ≤ 90 the mode formula is true for all n ≥ κ, with exactly four exceptions: (k, n) = (2, 4), (3, 8), (4, 11), (6, 21).

## Use of AI

The proofs, the programs, the refereeing, the prior-work audit and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite S. R. Mane for the formulas and the conjectures.

## Licence

Code, figures and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
