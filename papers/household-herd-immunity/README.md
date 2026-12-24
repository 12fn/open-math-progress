# Herd immunity in a model with households: the order of three levels

## In short

People live in households. An infection spreads quickly inside a household and slowly in the rest of the population. **Herd immunity** is reached when so many persons are immune that a new outbreak dies out. How many are needed depends on who is immune:

- **after vaccination** of persons chosen at random (level h_C),
- **after an epidemic** (level h̃_D),
- **after an epidemic with more infection inside the households**, because people replaced contacts outside by contacts at home while it lasted (level h̃\*_D).

In the simplest model, without households, all three levels are the same. In 2023 **F. Ball, L. Critcher, P. Neal and D. Sirl** studied a mathematical model with households. They conjectured that **the epidemic needs more immune persons than vaccination** for every common household size, and proved it for the sizes 2 and 3. In a thesis of 2025 **L. Critcher** conjectured that **the third level is higher still**, and proved it for size 2.

**The paper proves both conjectures: h̃\*_D > h̃_D > h_C for every household size from two on, and for every law of the infectious period with finite mean.** (The infectious period is the time for which a person can infect others. It is random, and its law says how likely each length is.)

![Three curves over the household sizes 1 to 12. They start together at 67 percent. The two levels after an epidemic stay between 58 and 65 percent, the one with more infection inside is a little higher. The level by vaccination falls to 40 percent](figure/levels.svg)

The infectious period is exponential with mean 1, the rate of infection inside the household is 1/2 per pair, and at the start one infected household infects three others.

**What is not claimed**

- The levels h̃_D and h̃\*_D are the *approximate* levels of the authors, as in their conjectures: the first epidemic runs to its end, with fewer contacts outside. For the *exact* level h_D the epidemic is stopped at the right moment. The paper has only a partial result on it, in a limit model with infinitely many households. **For households of three or more persons the place of the exact level is open in general.**
- For households of unequal size both orders can be reversed.
- F. Ball and L. Critcher have announced a manuscript on herd immunity after an epidemic, with households and activity levels. We have not found it. It could contain some of the results here.
- This is no advice on vaccination or on any other policy, and no medical advice. It is a theorem about a mathematical model.

**Earlier work comes first:** Karan Anand published certificates and programs for computer proofs of the first conjecture for household sizes up to seven in November 2026, see [below](#earlier-work).

**Status.** Draft, version 2, 10 pages with references. The proofs are by hand; the analytic parts of both main theorems are also checked in Lean. They were found by AI agents, and other AI sessions refereed the notes behind them and this text. **No human expert has checked it.** Details are [below](#status).

## A small example by hand

Every household has two persons. An infected person infects the other one with probability 1/2.

An epidemic goes through the population and stops. Suppose that a person escapes infection *from outside* with probability 1/2. Then we can count what is left in 1600 typical households:

- both escape infection from outside: 1/4, that is 400 households with **2** susceptible persons,
- exactly one is infected from outside (1/2) and does not infect the other one (1/2): 1/4, that is 400 households with **1**,
- all others: 800 households with **0**.

Together 1200 of 3200 persons are still susceptible, and 62.5 % are immune. Now compare with two other ways to make 62.5 % immune:

- vaccinate 62.5 % of the persons, chosen at random;
- an epidemic during which people stay at home more: an infected person infects the other one with probability 15/16, and a person escapes infection from outside with probability 3/5. (Both escape: 9/25, that is 576 households. Exactly one is infected and does not infect the other one: 2 · 3/5 · 2/5 · 1/16, that is 48 households.)

| Susceptible persons in the household | 2 | 1 | 0 | persons together | danger that is left |
|---|---|---|---|---|---|
| after vaccination | 225 | 750 | 625 | 1200 | 225 · 3 + 750 = **1425** |
| after the epidemic | 400 | 400 | 800 | 1200 | 400 · 3 + 400 = **1600** |
| after the epidemic with more infection inside | 576 | 48 | 976 | 1200 | 576 · 3 + 48 = **1776** |

The number of susceptible persons is the same. But an epidemic leaves more of them **in pairs**, and pairs are worse. When life is back to normal, a new case in a pair causes 1.5 cases on average (itself, and the other one with probability 1/2). A new case in a single person causes 1. A household with two susceptible persons is also hit twice as often. So a pair counts 2 · 1.5 = 3, and a single susceptible person counts 1. This is the last column.

Now suppose that an infected person makes 2 contacts outside the household on average. Each contact reaches one of the 3200 persons at random. After the epidemic one case then leads to 2 · 1600/3200 = 1 case in other households. This is exactly the border between growing and dying out, so 62.5 % is the level after an epidemic. After vaccination the number is 0.89, below the border: vaccination at random needs only 2 − √2 ≈ 58.6 %. In the last line it is 1.11, above the border: here 62.5 % is not enough. If contacts outside are replaced by the same number of contacts at home, and the infectious period is constant, the level is about 65.3 %.

For two persons this is easy. For larger households the number of susceptible persons has a complicated law, and one has to show that the order is always the same.

## Earlier work

**The first question and its first cases:** F. Ball, L. Critcher, P. Neal, D. Sirl, *The impact of household structure on disease-induced herd immunity*, J. Math. Biol. 87 (2023), 83, [doi:10.1007/s00285-023-02010-7](https://doi.org/10.1007/s00285-023-02010-7). Conjecture 4.12:

> "For any common household size n > 1, and for any λ_G and λ_L such that R_* > 1, we have h̃_D > h_C."

The authors prove it for n = 2 and n = 3 (Theorem 4.11), for every n if the infection inside the household is weak enough (Corollary 4.10), and in the limit of very strong infection inside the household (Theorem 4.1). They also show that unequal household sizes can reverse the order (Corollary 4.9).

**The second question and its first case:** L. Critcher, *Disease-induced herd immunity and household epidemic models*, PhD thesis, [University of Nottingham, 2025](https://repository.nottingham.ac.uk/handle/123456789/52562). The level h̃\*_D is from Section 6.2 there. Theorem 6.1 is the case n = 2. Conjecture 6.2:

> "Consider the households epidemic model with common household size n > 1, with λ_L ∈ (0, ∞) and R_* > 1. Then h̃\*_D > h̃_D."

The thesis also has an example of unequal household sizes with the reverse order (Figure 6.4). We read the thesis only in part.

**Karan Anand**, *Certificates and verification programs for herd immunity in the households model*, Zenodo, 12 November 2026, [doi:10.5281/zenodo.24176799](https://doi.org/10.5281/zenodo.24176799). We read the documentation in the files. We did not run the programs, and we did not find the article that they belong to. According to the files:

- The article proves for general n that an epidemic leaves the susceptible persons "more variable across households" than vaccination does, in the so-called convex order (Theorem 1). The first conjecture for size n then follows if s μ_s is convex in s (μ_s is the mean size of an outbreak among s susceptible persons of a household).
- This is proved with computer help for sizes up to seven and **every** law of the infectious period (Theorem 2), and for constant, exponential and Erlang periods (two to five stages) up to the sizes 150, 80 and 40 (Theorem 3).
- A slope identity (Lemma 14) is the formula on which Lemma 9 of the paper here rests.

So in these cases the first conjecture was proved before, by another method. The files do not claim it for general n.

**The convexity of s μ_s** is attributed in these files to F. Ball, D. Mollison and G. Scalia-Tomba (1997), as a conjecture. For n ≤ 4 it follows from formulas that are printed in Section 5.2.1 of the 1997 paper, as quoted in the files of Karan Anand; we could not open the 1997 paper. The two main theorems here do not need the convexity. The partial result on the exact level does.

**The tools are known.** The equations for the number of survivors are from C. Addy, I. Longini and M. Haber (1991), as quoted by the four authors. Susceptibility sets (who could have infected me?) are used by F. Ball and O. Lyne (2001), by F. Ball and P. Neal (2002), and by F. Ball, T. Britton and P. Neal (2025, [arXiv:2505.17890](https://arxiv.org/abs/2505.17890)). The paper lists more, says what we have not read, and proves what it uses.

**Searches.** We found no earlier proof of the first conjecture for general n, and none of the second one for n ≥ 3, in the places searched on 24 December 2026: DataCite, zbMATH, OpenCitations, extended web searches, the preprint arXiv:2505.17890, and public lists of proofs made with AI. GitHub was not searched. If you know of earlier work, please open an issue.

## The results

A household has n persons. An infected person is infectious for a random time T, infects each other member of the household at rate λ_L, and makes contacts outside at rate λ_G. If R_* = λ_G E[T] μ_n > 1, a large epidemic is possible. In all statements T is any random time with finite mean (not always 0).

1. **Theorem 1.** For every n ≥ 2 and all rates with R_* > 1: h̃_D > h_C.
2. **Theorem 2.** For every n ≥ 2 and all rates with R_* > 1: h̃\*_D > h̃_D. This holds for every increase of the local rate during the first epidemic, not only for the one in the thesis. We do not prove that the factor α\* in the definition of h̃\*_D is unique; the theorem holds for every solution.
3. **Theorem 3** is behind both: two inequalities for one household, with an explicit gap.
4. **Unequal sizes (Theorem 10).** The first order holds again if the vaccination covers each size class to the same extent as the epidemic.
5. **The exact level (Theorem 11), only in a limit model.** h_D > h_C for n ≤ 4, and for every n if an infected person has direct contact with at most one other member of the household on average. For n = 2 also h_D < h̃_D. For every n both inequalities hold if an infected person makes more than one contact outside on average and the local rate is small enough. That finite populations converge to this limit model is a conjecture of the four authors.

## How the proof works

1. **Look backwards.** For a person v, take the set of all persons who could have infected v, directly or through others. The chance that this set has k members has a simple form.
2. **Same weights.** This writes the danger that is left, and also the mean number of susceptible persons, as sums over k with the same positive weights, for all three ways to become immune. For the third one, the infectious periods get another law that depends on k.
3. **One change of sign.** Compare two of them. The differences of the coefficients are negative for small k and positive for large k. They change sides only once. For vaccination this is so because a certain function is convex, for the third way because the k-th roots of the quotients increase.
4. **Compare.** The mean numbers of susceptible persons are equal. In the danger that is left the term k has the additional factor k, so large k count more. This gives the order.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper. **Start here.** Section 1 has the statements and earlier work, Sections 2 to 4 the proofs for one household, Section 5 the levels, Section 6 the exact level |
| [lean/README.md](lean/README.md) | The Lean proof: what it says, what it does not say, and how to check it |
| [check/run.sh](check/run.sh) | Runs all tests and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/check.py](check/check.py) | The tests, with planted errors |
| [check/model.py](check/model.py) | The model, computed from its definition |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh        # less than a minute, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. The script lists all possible courses of infection in small households with exact fractions, and compares them with the formulas of the paper, also for a first epidemic with more infection inside. It tests the theorems for many laws of the infectious period. Wrong formulas and wrong statements are planted and have to be noticed. If something is wrong, it stops with the line `CHECKS FAILED` and a non-zero exit code. **These are tests, not a proof. The proofs by hand do not use the computer.** The theorem on the exact level is not tested by the script, only the convexity that it uses and one example. The Lean proof has its own check, see [lean/README.md](lean/README.md).

## Status

- **Version 1** (24 December 2026) had Theorem 1 only, and the inequality behind it without the explicit gap. **Version 2** adds the gap, Theorem 2, the theorem on unequal sizes and the section on the exact level.
- **The notes behind both main theorems** were refereed by other AI sessions. In both cases the referee had found the same proof before it read the notes. The referee of version 2 also checked the other additions, with programs of its own, and corrected some statements on the exact level.
- **When the paper was written,** every step was proved again.
- The text of version 1 was refereed by one more AI session, and **the text of version 2 by another one** on 24 December 2026. It proved every statement again, tested them with programs of its own and found no error. Its corrections of the wording are included, and it wrote the proof for small local rates in the section on the exact level (the notes have a longer one that was refereed before). It compared the definitions and statements in the Lean file with the paper. No referee has read the Lean proofs.
- All sessions used Claude models, so their readings are not fully independent.
- **In Lean** ([lean/README.md](lean/README.md)): Theorems 1 and 2 as statements about the formulas of the 2023 paper, both inequalities for one household with the explicit gaps, and that the two main formulas describe an epidemic in one household, if the contacts are counted for one infected person after the other. **Not in Lean:** that this order of counting does not matter, the meaning of the threshold parameters, the limit of many households, that the factor α\* exists, the gap between the levels, unequal sizes, and the exact level.
- No peer review, no human expert.

## Use of AI

Claude models (Anthropic) found the proofs and wrote the text and the programs. They also did the search for earlier work.

## Cite

See [CITATION.cff](CITATION.cff). Please also cite F. Ball, L. Critcher, P. Neal and D. Sirl for the first question, the model and the first cases, the thesis of L. Critcher for the second question and its first case, and K. Anand for the first question for sizes up to seven.

This work is at <https://github.com/12fn/open-math-progress/tree/main/papers/household-herd-immunity>.

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
