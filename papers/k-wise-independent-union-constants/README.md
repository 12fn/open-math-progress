# At least one of many events: what if only every four of them are independent?

## In short

Many things may happen, each with some probability. How likely is it that **at least one** of them happens? If they are independent, this is easy to compute. Often we know less: only that any k of them are independent. This is called *k-wise independent*. Then the chance of "at least one" can be smaller. How much smaller?

- **Any four independent:** it is always more than **0.92521…** times the value for independent events, and no larger number has this property. The exact number is **c₄ = 4/(5(1 − e⁻²))**. It is also the number for any five.
- **Any two, or any three:** the number is 2/(3(1 − e⁻²)) = 0.77101…. The inequality with 1/1.299 = 0.7698 and the example that gives this number are due to I. Caragiannis, N. Gravin, P. Lu and Z. Wang (2021).
- **Any k:** the question is the same as a question about one random number. This gives ten certified decimals for all k up to 19.
- **Large k:** the loss 1 − c_k falls like φ^(−k), up to powers of k. Here φ = 1.618… is the golden ratio.

![The smallest possible quotient of the two probabilities as a function of the average number S of events, for k = 2, 4 and 6. The lowest points are 0.7710 for k = 2 and 0.9252 for k = 4, both at S = 2, and 0.9735 for k = 6 near S = 3.12](figure/ratio.svg)

The picture shows the worst case for very many events with small probabilities, if S of them happen on average. The lowest point of each curve is c_k.

**Status.** Draft. The proofs are by hand. The results for k = 4 and 5 are also proved in [Lean](lean/README.md). **Two other AI sessions refereed the notes behind the paper and then the paper itself. No human expert has checked it.** Details are [below](#status).

## An example with five coins

Five people each toss a fair coin. Four of the coins are ordinary. The fifth one is rigged: it shows heads exactly if the number of heads among the other four is odd. So the total number of heads is always even.

- Look at any four of the five people. Their coins behave like four independent coins. Nothing seems wrong.
- But the chance that nobody has heads is 1/16, not 1/32.
- So somebody has heads with probability 15/16 instead of 31/32. The quotient is 30/31 = 0.968.

With more events the quotient can be smaller, but never below 0.92521. The worst case has very many events, two of them on average: with probability 1/5 none happens, with probability 2/3 exactly two, and with probability 2/15 five at once. The paper has an exact example for every number n ≥ 6 of events, in which even any *five* events are independent:

| n | 6 | 10 | 20 | 100 | 1000 | 10000 | limit |
|---|---|---|---|---|---|---|---|
| quotient | 0.98413 | 0.96902 | 0.94945 | 0.93034 | 0.92573 | 0.92527 | 0.92521… |

## The results

The events have probabilities p₁, …, pₙ, not all 0, and any k of them are independent. c_k is the largest number with P(at least one) ≥ c_k · (1 − (1 − p₁)⋯(1 − pₙ)) for all such families.

1. **Reduction (Theorem 1).** For k ≥ 2, c_k is the minimum over S > 0 of (1 − A_k(S))/(1 − e^(−S)). Here A_k(S) is the largest possible probability of Z = 0 for a random number Z in {0, 1, 2, …} that has the same first k moments as a Poisson variable with mean S. This is exact, also for different pᵢ.
2. **k ≤ 5 (Theorem 2).** c₂ = c₃ = 2/(3(1 − e⁻²)) and c₄ = c₅ = 4/(5(1 − e⁻²)). The inequality is strict for every finite family.
3. **Pairs (Theorem 3).** For k = 2m, A_k(S) is a minimum over m pairs of consecutive integers. This structure is classical. An odd k gives nothing more than k − 1: c₂ₘ₊₁ = c₂ₘ.
4. **Large k (Theorem 4).** 1 − c_k lies between φ^(−k)·k^(−C) and φ^(−k)·k^C for a constant C.

| k | c_k = c_(k+1) | how it is certified |
|---|---|---|
| 2 | 0.7710117618… | exact value, proof by hand, Lean on [another page](https://github.com/12fn/open-math-progress/tree/main/research/pairwise-independent-union-constant) |
| 4 | 0.9252141141… | exact value, proof by hand and in Lean |
| 6 | 0.9735080899… | by program, all ten decimals |
| 8 | 0.9899648256… | by program |
| 10 | 0.9964380603… | by program |
| 12 | 0.9987068357… | by program |
| 14 | 0.9995181818… | by program |
| 16 | 0.9998162498… | by program |
| 18 | 0.9999317236… | by program |

"By program" means: the check program proves these decimals with exact fractions, and with rigorous rounding for e^(−S). It covers all S > 0.

## How the proof works

1. **From n events to one number.** If an event happens, replace it by a random number 1, 2, 3, … with a suitable law. If it does not happen, take 0. The laws are chosen such that each of the n numbers is a Poisson variable. Any k of them are independent. So their sum Z has the same first k moments as a Poisson variable, and Z = 0 exactly if no event happens.
2. **Test polynomials.** A polynomial of degree 4 that is 1 at 0 and never negative at 1, 2, 3, … gives an upper bound for the probability of Z = 0. For k = 4 three simple polynomials are enough, one for S ≤ 2, one for S up to 2.7, and one for larger S.
3. **The golden ratio.** For large k the best polynomials have their zeros at pairs of integers, with a density that can be computed. The worst S is about k/√5. The value there is arcosh(√5/2) = ln φ.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 9 pages. **Start here.** Section 2 has the reduction, Section 3 the constants for k ≤ 5, Section 4 the pairs and the table, Section 5 the golden ratio, Section 6 the earlier work |
| [lean/](lean/README.md) | Lean 4 proof for k = 4 and 5, and of one half of the reduction for all k |
| [check/run.sh](check/run.sh) | Runs all checks and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/check.py](check/check.py) | Examples, exact linear programmes, the numbers in the proofs, the table, tests for large k. With planted errors |
| [check/interval.py](check/interval.py) | Interval arithmetic with rigorous rounding |
| [kwise.py](kwise.py) | The problem for one random number in exact fractions |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh        # about ten seconds, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. If something is wrong, the script stops with the line `CHECKS FAILED` and a non-zero exit code. **The proofs do not depend on it, apart from the lines "by program" in the table.** How to check the Lean proof is described in [lean/README.md](lean/README.md).

## Credit and earlier work

- **k = 2, the inequality with 1/1.299 and the example:** I. Caragiannis, N. Gravin, P. Lu, Z. Wang, *Relaxing the Independence Assumption in Sequential Posted Pricing, Prophet Inequality, and Random Bipartite Matching*, WINE 2021, [doi:10.1007/978-3-030-94676-0_8](https://doi.org/10.1007/978-3-030-94676-0_8).
- **The question about the best constant for pairs:** A. Kontorovich, *Decoupling Maximal Inequalities*, 2023, [arXiv:2302.14150](https://arxiv.org/abs/2302.14150). The paper thanks D. Berend, A. Goldenshluger and Y. Peres for raising it.
- **The structure by pairs of consecutive integers:** A. Prékopa, 1988, and E. Boros and A. Prékopa, 1989, for arbitrary given moments. We have not read these two papers. We cite them after the next two.
- **Equal probabilities, odd k:** R. Peled, A. Yadin, A. Yehudayoff, [arXiv:0801.0059](https://arxiv.org/abs/0801.0059), and I. Benjamini, O. Gurel-Gurevich, R. Peled, [arXiv:1201.3261](https://arxiv.org/abs/1201.3261). The second paper also has the upper bound that becomes our Lemma 6 in the limit, and a formula that becomes A₂(S).
- **Equal probabilities, exact formulas:** D. Berend, P. A. Ernst, A. Kontorovich, R. Kumar, [arXiv:2407.18688](https://arxiv.org/abs/2407.18688). The limits of their formulas contain A₄(S) for all S up to 2, with A₄(2) = 1/5.
- **Different probabilities, average at most 1:** A. Gupta, J. Hu, G. Kehne, R. Levin, [arXiv:2406.15876](https://arxiv.org/abs/2406.15876), Lemma A.5.
- **Equal probabilities, all k:** S. Chen, *The all-ones probability under limited independence*, 19 December 2026, [doi:10.5281/zenodo.25415670](https://doi.org/10.5281/zenodo.25415670). The paper finds the largest probability that no event happens up to a universal factor, and the exponential rate of the excess over independence for a fixed probability. **The rate function in our Theorem 4 is a limit of this rate, so for equal probabilities it is not new.** What is different here: unions are compared with independent events, the probabilities may be different, the estimate is uniform in S, and the maximum over S gives the golden ratio.
- **The opposite direction for pairs:** the largest possible probability of the union of pairwise independent events with given probabilities was found by A. K. Ramachandra and K. Natarajan, *Tight probability bounds with pairwise independence*, SIAM J. Discrete Math. 37 (2023), 516–555, [arXiv:2006.00516](https://arxiv.org/abs/2006.00516). We read only the abstract.
- **Related, December 2026:** A. Sinha, a Lean project for equal probabilities, [doi:10.5281/zenodo.25436811](https://doi.org/10.5281/zenodo.25436811). T. Rudd, a bound for the difference of the two probabilities, for more general variables, with a constant that is not specified, [doi:10.5281/zenodo.25442404](https://doi.org/10.5281/zenodo.25442404).

**What this work adds,** as far as we found: the exact reduction for different probabilities, the value of c₄ = c₅, the certified numbers for k ≥ 6, and the golden ratio for unions. We found no earlier proof of the constant for k = 4 and 5.

**What was read.** Of the papers above we read the statements that we cite and their context. We did not check the proofs of S. Chen. Of the work of T. Rudd we read the introduction and the main statements, of the project of A. Sinha the description and the list of theorems. Section 6 of the paper lists further recent work that we know only by abstract.

**The search** on 23 and 24 December 2026 was limited: a few queries in DataCite, zbMATH and on the web, and public lists of other projects. If you know of earlier work, please open an issue.

**Open here:** a closed form for c₆, the power of k in Theorem 4, and the best constant for each fixed n.

## Status

- **The notes** with the four theorems were refereed by a second AI session. It proved every step again and tested the results with its own programs. It found no gap in the theorems, corrected one side remark, and asked for more credit to earlier work.
- **The paper** was written by a third AI session. It proved every step again. It changed parts of the proofs of Theorems 2 and 4. It added the explicit example for all n ≥ 6, the certified table, the Lean file, and two references. **A fourth AI session refereed the paper, the Lean statements and the table,** with its own programs. It found no gap. Its corrections are included: edge cases, credit, one side remark and two lines of the check program.
- **In Lean 4,** without `sorry`: the bound of the reduction for all k, the strict inequality for k = 4, the example, and that c₄ is the largest constant for k = 4 and 5. Not in Lean: that the reduction is exact, Theorem 3, the table and Theorem 4.
- No peer review, no human expert.

## Use of AI

The proofs, the programs, the search for earlier work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Caragiannis, Gravin, Lu and Wang for the inequality and the example for k = 2, and Kontorovich for the question.

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
