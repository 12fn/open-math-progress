# Herd immunity in a model with households: an epidemic needs more immune people than vaccination at random

## In short

People live in households. An infection spreads quickly inside a household and slowly in the rest of the population. **Herd immunity** is reached when so many persons are immune that a new outbreak dies out. This can happen in two ways:

- **by vaccination:** persons chosen at random are vaccinated,
- **after an epidemic:** many persons were infected and are immune now.

Which way needs more immune persons? In the simplest model, without households, both need the same number. In 2023 **F. Ball, L. Critcher, P. Neal and D. Sirl** studied a mathematical model with households. For the level after an epidemic they use an approximation. With it, they proved for households of two and of three persons that **the epidemic needs more**, and conjectured it for every common household size.

**The paper proves this conjecture for every household size from two on, and for every law of the infectious period with finite mean.**

![Two curves over the household sizes 1 to 12. They start together at 67 percent. The level after an epidemic stays between 58 and 65 percent, the level by vaccination falls to 40 percent](figure/levels.svg)

The infectious period is exponential with mean 1, the rate of infection inside the household is 1/2 per pair, and at the start one infected household infects three others.

**What is not claimed.** The theorem is about the *approximate* level of the four authors, as their conjecture is: the first epidemic runs to its end, with fewer contacts outside. Nothing is claimed about the exact level, where the epidemic is stopped at the right moment. The authors suspect that the exact level is below the approximate one, so the theorem does not say whether it is also above the level by vaccination. Nothing is claimed about households of unequal size, where the order can be reversed. And this is no advice on vaccination: it is a theorem about a mathematical model.

**Earlier work comes first:** Karan Anand published certificates and programs for computer proofs for household sizes up to seven in November 2026, see [below](#earlier-work).

**Status.** Draft, 6 pages. The proof is by hand, and its analytic part is also checked in Lean. It was found and written by AI agents. Two other AI sessions refereed it, one the notes behind it and one the text. **No human expert has checked it.** Details are [below](#status).

## A small example by hand

Every household has two persons. An infected person infects the other one with probability 1/2.

An epidemic goes through the population and stops. Suppose that a person escapes infection *from outside* with probability 1/2. Then we can count what is left in 64 typical households:

- both escape infection from outside: 1/4, that is 16 households with **2** susceptible persons,
- exactly one is infected from outside (1/2) and does not infect the other one (1/2): 1/4, that is 16 households with **1**,
- all others: 32 households with **0**.

Together 48 of 128 persons are still susceptible, and 62.5 % are immune. Now vaccinate 62.5 % of the persons at random instead:

| Susceptible persons in the household | 2 | 1 | 0 | persons together |
|---|---|---|---|---|
| after the epidemic | 16 | 16 | 32 | 48 |
| after vaccination | 9 | 30 | 25 | 48 |

The number of susceptible persons is the same. But the epidemic leaves more of them **in pairs**, and pairs are worse. A new case in a pair causes 1.5 cases on average (itself, and the other one with probability 1/2). A new case in a single person causes 1. A household with two susceptible persons is also hit twice as often. So we compare

- after the epidemic: 16 · 2 · 1.5 + 16 · 1 = **64**,
- after vaccination: 9 · 2 · 1.5 + 30 · 1 = **57**.

The danger that is left is larger after the epidemic. A contact from outside reaches one of the 128 persons at random. So it causes 64/128 = 0.5 new cases on average after the epidemic, and only 57/128 ≈ 0.45 after vaccination.

Now suppose that an infected person makes 2 contacts outside the household on average. After the epidemic, one case then leads to 2 · 0.5 = 1 case in other households. This is exactly the border between growing and dying out, so 62.5 % is the level after an epidemic. After vaccination of 62.5 % the number is about 0.9, which is below the border. Vaccination at random needs only 2 − √2 ≈ 58.6 %.

For two persons this is easy. For larger households the number of susceptible persons has a complicated law, and one has to show that the order is always the same.

## Earlier work

**Karan Anand**, *Certificates and verification programs for herd immunity in the households model*, Zenodo, 12 November 2026, [doi:10.5281/zenodo.24176799](https://doi.org/10.5281/zenodo.24176799). The description says:

> Certificates, verification programs, manifests and logs for the computer-assisted proofs of the article "Disease-induced versus vaccine-induced herd immunity in the households model: a convex-order reduction and computer-assisted proofs for households of up to seven". Three independent programs check the certificates of Theorem 2 (households of up to seven, every infectious-period distribution), and three independent programs compute and compare the coefficient lists of Theorem 3 (constant, exponential and Erlang infectious periods), all in exact arithmetic. Run sh verify.sh to check. Program code: MIT License. Certificates, manifests, logs and documentation: CC BY 4.0.

We read the documentation in the files. We did not run the programs, and we did not find the article. According to the files:

- The article proves for general n that an epidemic leaves the susceptible persons "more variable across households" than vaccination does, in the so-called convex order (Theorem 1). The conjecture for size n then follows if s μ_s is convex in s.
- This is proved with computer help for sizes up to seven and **every** law of the infectious period (Theorem 2), and for constant, exponential and Erlang periods (two to five stages) up to the sizes 150, 80 and 40 (Theorem 3).
- A slope identity (Lemma 14) is the formula on which Lemma 6 of the paper here rests.

So in these cases the result was obtained before, by another method. The files do not claim it for general n. The convexity for all n is called a conjecture from 1997 there (F. Ball, D. Mollison, G. Scalia-Tomba). The paper here does not prove it and does not need it.

**The question and the first cases:** F. Ball, L. Critcher, P. Neal, D. Sirl, *The impact of household structure on disease-induced herd immunity*, J. Math. Biol. 87 (2023), 83, [doi:10.1007/s00285-023-02010-7](https://doi.org/10.1007/s00285-023-02010-7). Conjecture 4.12:

> "For any common household size n > 1, and for any λ_G and λ_L such that R_* > 1, we have h̃_D > h_C."

The authors prove it for n = 2 and n = 3 (Theorem 4.11), for every n if the infection inside the household is weak enough (Corollary 4.10), and in the limit of very strong infection inside the household (Theorem 4.1). They also show that unequal household sizes can reverse the order (Corollary 4.9).

**The tools are known.** The four authors quote the equations for the number of survivors from C. Addy, I. Longini and M. Haber (1991), a formula for the size of an outbreak from F. Ball (1986), and one for the size of the first epidemic from F. Ball, D. Mollison and G. Scalia-Tomba (1997). Susceptibility sets (who could have infected me?) are used by F. Ball and O. Lyne (2001) and by F. Ball and P. Neal (2002). The polynomials behind the formulas are those of C. Lefèvre and P. Picard (1990). **We have not read these six papers.** F. Ball, T. Britton and P. Neal (2025, [arXiv:2505.17890](https://arxiv.org/abs/2505.17890)) use susceptibility sets and a similar convexity condition for another question on household models. The paper here proves everything that it uses.

**Searches.** We found no earlier proof for general n in the places searched on 24 December 2026: DataCite by names and by subject, zbMATH, OpenCitations, extended web searches, the preprint arXiv:2505.17890, and public lists of proofs made with AI. The site Left to Solve listed the question as open, with no contribution on that day. The [thesis of L. Critcher](https://repository.nottingham.ac.uk/handle/123456789/52562) (Nottingham, 2025) has the same conjecture (2.16), with the sizes two and three proved; we read it only in part. A paper by F. Ball and L. Critcher ([2026](https://doi.org/10.1007/s00285-026-02359-5)) does not treat the conjecture, but announces a manuscript in preparation on herd immunity after an epidemic, with households and activity levels. GitHub was not searched. If you know of earlier work, please open an issue.

## The result

A household has n persons. An infected person is infectious for a random time T, infects each other member of the household at rate λ_L, and makes contacts outside at rate λ_G. Let μ_s be the mean size of an outbreak that one case starts among s susceptible persons of a household, and R_* = λ_G E[T] μ_n. If R_* > 1, a large epidemic is possible.

1. **Theorem 1.** For every n ≥ 2, every law of T with finite mean (not always 0), and all λ_L, λ_G > 0 with R_* > 1: h̃_D > h_C.
2. **Theorem 2.** Let n ≥ 2, and let every person of the household escape infection from outside independently with the same probability, which is not 0 or 1. Let S be the number of persons who are never infected, and B a binomial number (n trials) with the same mean. Then E[S μ_S] > E[B μ_B].

The first follows from the second, because the danger that is left is λ_G E[T] / n times these numbers.

## How the proof works

1. **Look backwards.** For a person v, take the set of all persons who could have infected v, directly or through others. The chance that this set has k members has a simple form.
2. **Same weights.** This writes both E[S μ_S] and E[B μ_B], and also both means, as sums over k with the same positive weights.
3. **One change of sign.** The coefficients for the epidemic are smaller than those for vaccination for small k, and larger for large k. They change sides only once, because a certain function is convex.
4. **Compare.** The two means are equal. In E[S μ_S] and E[B μ_B] the term k has the additional factor k, so large k count more. Hence the epidemic gives the larger number.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 6 pages. **Start here.** Section 1 has the statements and earlier work, Sections 2 and 3 the proof for one household, Section 4 the levels |
| [lean/README.md](lean/README.md) | The Lean proof: what it says, what it does not say, and how to check it |
| [check/run.sh](check/run.sh) | Runs all tests and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/check.py](check/check.py) | The tests, with planted errors |
| [check/model.py](check/model.py) | The model, computed from its definition |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh        # a few seconds, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. The script lists all possible courses of infection in small households with exact fractions, and compares them with the formulas of the paper. It tests the theorem for many laws and for sizes up to 20. Wrong formulas and wrong statements are planted and have to be noticed. If something is wrong, it stops with the line `CHECKS FAILED` and a non-zero exit code. **These are tests, not a proof. The proof by hand does not use the computer.** The Lean proof has its own check, see [lean/README.md](lean/README.md).

## Status

- **The notes behind the paper** were refereed by a second AI session. It started from the paper of the four authors alone and found the same proof before it read the notes.
- **When the paper was written,** every step was proved again. No step failed. One proof was replaced by a simpler one.
- **The text of the paper** was refereed by a third AI session. It proved every statement again, compared the formulas and both levels with programs of its own, and planted 12 errors in the programs and their stored files, which were all noticed. It found no wrong mathematical statement. Its corrections, mostly on conditions and earlier work, are included.
- All sessions used Claude models, so their readings are not fully independent.
- **The analytic part is in Lean** ([lean/README.md](lean/README.md)): from the formulas of the 2023 paper for the epidemic to the theorem, for every n ≥ 2 and every law of the infectious period with finite mean. **Not in Lean:** that these formulas describe the epidemic. For the two main formulas the paper gives a proof by hand, for the rest it follows the 2023 paper. The third AI session compared the definitions in Lean with the formulas.
- No peer review, no human expert.

## Use of AI

Claude models (Anthropic) found the proof and wrote the text and the programs. They also did the search for earlier work.

## Cite

See [CITATION.cff](CITATION.cff). Please also cite F. Ball, L. Critcher, P. Neal and D. Sirl for the question, the model and the first cases, and K. Anand for the sizes up to seven.

This work is at <https://github.com/12fn/open-math-progress/tree/main/papers/household-herd-immunity>.

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
