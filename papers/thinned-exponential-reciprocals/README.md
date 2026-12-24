# Take terms out of 1 − x + x²/2 − x³/6 + …, and divide 1 by the rest

## In short

The series

1 − x + x²/2 − x³/6 + x⁴/24 − …   (the number under xⁿ is n! = 1 · 2 · … · n, and the signs alternate)

goes on forever. It has a nice property: if you divide 1 by it, you get 1 + x + x²/2 + x³/6 + x⁴/24 + …, the same series with **only plus signs**.

Now take out some of the terms, as many as you like, but keep the term −x. Divide 1 by what is left. Do we still get only plus signs? It depends on the **first gap**, the smallest exponent that is missing:

- If the first gap is **odd**, no. There is always a minus sign, directly after the gap. This was known.
- If the first gap is **even**, **yes, always**, no matter which other terms are missing. J. Engbers, D. Galvin and C. Smyth conjectured this in 2023. We prove it.

We also get a bit more: every coefficient is at least as large as the one of 1 + x + x²/2 + x³/6 + …

In the language of mathematics: **let A be a set of odd and B a set of even positive integers, with 1 in A, such that the smallest positive integer outside A ∪ B exists and is even. Then every coefficient of 1/(1 − Σ_A xᵃ/a! + Σ_B xᵇ/b!) is at least the coefficient of eˣ.**

**Status.** Draft. **The proof is computer-assisted.** For first gaps from 600 on it is by hand. For each of the gaps 2, 4, …, 598 a program checks a finite list of inequalities between integers, and a short lemma says why this covers all coefficients. The proof and then the text of the paper were refereed by two other AI sessions. They found no gap in the proof. Not in Lean, no peer review, no human expert. Details are [below](#status).

## An example by hand

Take out x² and all odd powers except x itself. The first gap is 2:

1 − x + x⁴/24 + x⁶/720 + …

Write the reciprocal as c₀ + c₁x + c₂x²/2! + c₃x³/3! + … Multiply the two series. The product must be 1, and this gives one number after the other:

| n | Rule | cₙ |
|---|---|---|
| 0 | | 1 |
| 1 | 1 · 1 | 1 |
| 2 | 2 · 1 | 2 |
| 3 | 3 · 2 | 6 |
| 4 | 4 · 6 − 1 · 1 | 23 |
| 5 | 5 · 23 − 5 · 1 | 110 |
| 6 | 6 · 110 − 15 · 2 − 1 · 1 | 629 |
| 7 | 7 · 629 − 35 · 6 − 7 · 1 | 4186 |

There is a minus sign in the rule from n = 4 on, but the results stay positive. The theorem says that this never changes. (The numbers 1, 5, 15, 35 count the ways to choose 4 things out of n, and 1, 7 the ways to choose 6.)

With the first gap 3 it is different. For 1 − x + x²/2 + x⁴/24 + x⁶/720 + … the same calculation gives 1, 1, 1, 0, **−7**.

## How the proof works

1. **One series for each gap.** For a given even gap N it is enough to look at one series: only the even power x^N is missing, and all odd powers after it. This step is due to Engbers, Galvin and Smyth.
2. **A sum of terms that take turns.** The reciprocal is a sum of terms 0, 1, 2, 3, … Term 0 is the series with only plus signs. The other terms become negative at some point. But before this happens, the next term has already become much larger:

   ![Four curves. Each one rises to the top, stays there for a while and falls. Where it falls, the next one has reached the top. The dotted, negative parts are far below the top.](figure/terms.svg)

   *Terms 1 to 4 for the gap N = 40, as a share of the whole coefficient, for the exponents n = 40 to 250. Dotted parts are negative. The scale is logarithmic: 10⁻¹⁰ is one part in ten billion.*
3. **One factor instead of infinitely many comparisons.** We take the first three terms together and divide by 1 − q, where q is a suitable series with positive coefficients. The factor 1/(1 − q) contains at once all the large positive terms that come later. Then only a few ranges of exponents have to be compared.
4. **Small gaps.** For small N the margins are too small for estimates by hand. There a program does the same with explicit numbers. It checks the coefficients up to a certain degree, and one last inequality that covers all higher degrees.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 9 pages. **Start here.** Section 2 has the idea, Table 1 the plan of the proof, Section 7 the lemma for the computer part |
| [check/run.sh](check/run.sh) | Runs all checks below and compares with the stored output in [check/logs](check/logs) |
| [check/certify.py](check/certify.py), [check/cert.cpp](check/cert.cpp) | **The main program, a part of the proof:** the certificates for N = 2, 4, …, 640, with integers only |
| [check/constants.py](check/constants.py) | Recomputes every constant of the hand part with rigorous intervals, and writes the rows of Tables 2 and 3 |
| [check/small.py](check/small.py), [check/claims.cpp](check/claims.cpp) | Direct tests, most of them from the definition of the series. One of them checks the formula on which the certificates rest |
| [check/second.sh](check/second.sh), [check/second.cpp](check/second.cpp) | A second, older program for the certificates, with separate code and other parameters |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh        # a little more than a minute, should end with ALL CHECKS PASS
sh check/second.sh     # optional, about 50 seconds, should end with SECOND CHECK PASSES
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later without packages, and a C++ compiler for a 64-bit machine. The variables `PYTHON` and `CXX` select the programs. If something is wrong, the scripts stop with a line `CHECKS FAILED` and a non-zero exit code. The second program needs `g++` on an x86 machine, because it uses the 80-bit numbers of these processors.

**What the certificates cannot notice:** if the program started from a wrong series, it could prove a true statement about that other series. So the numbers it starts from are compared with exact values from the definition (test 2 in `small.py`). The programs also contain planted errors, which have to be refused. The tests can also miss a number that is rounded in the wrong direction, because the effect is very small. For this one has to read the few lines that round.

## Credit and prior work

- **The question, the conjecture, and the proof that an odd first gap fails:** J. Engbers, D. Galvin, C. Smyth, *Reciprocals of thinned exponential series*, Australas. J. Combin. 89 (2024), 61–96, [arXiv:2303.14057](https://arxiv.org/abs/2303.14057), Conjecture 1.7 and Theorem 1.6. The conjecture ends with the words: "If the smallest positive number in {1, 2, 3, . . .} \ (A ∪ B) is 2m, then all coefficients cₙ are non-negative." The authors also give the reduction to one series for each gap (Lemma 5.1 and Corollary 5.2), the proof for the gaps 2 and 4 (Theorems 5.3 and 5.4), combinatorial proofs for many other cases (Theorem 1.4), and a computation for all even gaps up to 500 and n up to 2500. They also explain why three other methods do not reach the whole conjecture.
- **Before that:** I. M. Gessel, *Reciprocals of exponential polynomials and permutation enumeration*, Australas. J. Combin. 74 (2019), 364–370, [arXiv:1807.09290](https://arxiv.org/abs/1807.09290), for series that stop after an odd power.
- **The paper of the authors in Lean 4:** Google DeepMind, [formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023), folder `arxiv/2303.14057`. Its description lists Conjecture 1.7 as open, with proofs for the gaps 2 and 4.
- **A related result:** Y. Feng, W. Gao, M. Li, M. Shao, *Positivity of odd diagonal Padé reciprocal coefficients*, [arXiv:2612.16407](https://arxiv.org/abs/2612.16407). It is about other series. According to its abstract it also expands the reciprocal in powers of an error term, and then uses contour integrals.

**What we have not read:** of the paper of Engbers, Galvin and Smyth we have read version 2 on arXiv, of 24 May 2023, but not the details of the combinatorial proofs in its Sections 2 to 4. The numbers of results refer to this version. We have not compared it with the version in the journal. Of the papers of Gessel and of Feng, Gao, Li and Shao we have read only the abstracts, and of the Lean version only the description.

**What the searches found.** On 23 December 2026 DataCite, zbMATH, Zenodo and the web were searched with few queries. No proof of the conjecture was found. Crossref could not be searched on that day, arXiv was not searched systematically, and we have no list of papers that cite the paper of the authors. We make no claim to be the first. If you know of earlier work, please open an issue.

**What stays open here:** Engbers, Galvin and Smyth explain in many cases what the coefficients count, but not for the conjecture. Our proof does not explain it either. Since all cₙ are at least 1, one can now ask what cₙ − 1 counts. A proof without a computer for the gaps below 600 is also missing.

## Status

- **The notes** behind the paper were refereed by another AI session. It proved every step of the hand part again, and it wrote its own program for the certificates before it had seen the first one. It found no error. It noticed that the proof gives the stronger bound with eˣ for all gaps, and it asked for small additions to the text, which have been made.
- **When the paper was written,** every step was checked again. No step failed.
- **The text of the paper and the programs** were then refereed by a third AI session. It checked every step again and confirmed the certificates for 70 of the 320 gaps with its own program. It found no gap in the proof. It asked for corrections to the text, which have been made.
- Not proved in Lean. No peer review, no human expert.

## Use of AI

The proofs, the programs, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Engbers, Galvin and Smyth for the conjecture.

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
