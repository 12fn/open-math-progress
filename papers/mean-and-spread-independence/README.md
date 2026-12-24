# When does the average say nothing about the spread?

## In short

Take a few independent measurements with a common law, for example waiting times. Compute their **average** M and a **measure of spread** Z, such as the largest minus the smallest value. Usually the average tells you something about the spread. When does it tell you nothing at all?

- **Positive numbers:** if M and the *relative* spread Z/M are independent, the law is a **gamma law**.
- **Any real numbers:** if M and Z are independent, the law is a **normal law**.

The converse statements are classical. The paper proves both statements for a wide class of spreads and for **every** law that is not a single point. No density, smoothness or moment is assumed.

**Much of this was known or claimed before us:**

- **G. D. Lin and J. M. Stoyanov** (gamma) and **C.-Y. Hu and G. D. Lin** (normal) proved it for laws with a positive continuous density. They asked whether the smoothness is needed, and made conjectures for the range and for Gini's mean difference.
- **Zixuan He**, in two Zenodo deposits of 14 December 2026, claims proofs of all these conjectures and more. The [list below](#credit-and-prior-work) has the details. We have read only the abstracts. We could not get the full texts.

**What is added here:** every spread of the class, also if the law of the average is *purely singular* (spread over a set of length zero, but without point masses). The abstract of the first deposit names this case as outside its general theorem. There is also one proof for both laws.

![Two clouds of points, average against relative spread. On the left, for exponential waiting times, the heights are spread evenly in every vertical strip. On the right, for the uniform law, a large average leaves room only for a small relative spread](figure/scatter.svg)

Each point is a pair of independent numbers. Left, exponential waiting times: the average says nothing about the relative spread. Right, uniform numbers between 0 and 1: if the average is near 1, both numbers are near 1, and the spread is small. Grey marks the possible points.

**Status.** Draft, 10 pages. The proof is by hand. It was found and written by AI agents. **Two further AI sessions have refereed it, one the notes and one the text of the paper. No human expert has checked it, and it is not in Lean.** Details are [below](#status).

## A small example

Two waiting times of 1 and 3 minutes have the average 2 and the difference 2, so the relative spread is 1. Waits of 10 and 30 minutes have the average 20, and the relative spread is again 1.

For exponential waiting times the relative spread of two waits is uniform between 0 and 2, **whatever the average is**. So in half of all cases the longer wait is at most three times the shorter one, for short averages and for long ones.

For numbers that are uniform between 0 and 1 this fails. If the average is 0.9, both numbers are at least 0.8, and the relative spread is at most 2/9.

## The result

Let X₁, …, X_n (n ≥ 2) be independent with a common law F that is not a single point. Let M be their mean and R their range. The spread is Z = U(ordered deviations from M), where U is a Borel function, homogeneous of degree one, and **c·R ≤ Z ≤ C·R** for two constants 0 < c ≤ C.

1. **Gamma.** If F lives on (0, ∞), and M and Z/M are independent, then F is a gamma law.
2. **Normal.** If F lives on the real line, and M and Z are independent, then F is a normal law.
3. **Less is enough.** Independence is needed only for small values of the (relative) spread.

Examples of Z are the range, Gini's mean difference, the standard deviation, and lopsided spreads such as R + 5·(second smallest − smallest).

## Why it is not easy, and how the proof works

If the law has a density f, one looks at samples whose values are all close together. This gives an equation for f, and one solves it. Without a density there is no f to start with. A singular law can put its mass on small intervals in a very irregular way.

1. **No point masses.** One point mass would force infinitely many, all larger than a fixed number.
2. **Compare at one small scale.** All values are in a short interval I with probability F(I)ⁿ. Up to constants this is P(small spread) · P(M in I). So F(I) has a typical size.
3. **Shifted copies.** The mean is an average of the values. So the law F, shifted and shrunk, has a density with respect to F itself, for almost all shifts.
4. **Such a law on the line has an ordinary density.** The density then turns out to be continuous and positive.
5. **Solve the equation.** A maximum principle leaves only the gamma laws or only the normal laws. The theorem of D. V. Anosov, which the earlier papers use, is not needed.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 10 pages. **Start here.** Section 1 has the statements, the example and the earlier work, Sections 3 to 7 the proof |
| [check/run.sh](check/run.sh) | Runs all tests and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/check.py](check/check.py) | The tests, with planted errors |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh        # a few seconds, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. The script tests, from the definitions, the example, the independence for gamma and normal laws (by simulation), some inequalities, and the final equations. Wrong laws and wrong formulas are planted and have to be noticed. If something is wrong, it stops with the line `CHECKS FAILED` and a non-zero exit code.

**These are sanity tests, not a proof.** The steps on singular laws (Lemmas 3 to 5 and Proposition 6) are the heart of the proof, and **a computation cannot test them**. They have to be read.

## Credit and prior work

- **Gamma, positive continuous density:** G. D. Lin, J. M. Stoyanov, *New characterizations of the gamma distribution via independence of two statistics by using Anosov's theorem*, Theory Probab. Appl. 69 (2025), 592–604, [arXiv:2207.11473](https://arxiv.org/abs/2207.11473). The question and two conjectures are on page 12 of the arXiv version.
- **Normal, positive continuous density:** C.-Y. Hu, G. D. Lin, Ann. Inst. Statist. Math. 74 (2022), 473–488, [arXiv:2112.06152](https://arxiv.org/abs/2112.06152). Two conjectures are on page 486 of the journal version. Before them T.-Y. Hwang and C.-Y. Hu (2000) treated a closely related class of statistics, as reported by Hu and Lin. We have not read that paper.
- **Claimed before us, gamma:** Zixuan He, *Regularity recovered from independence of relative spread*, 14 December 2026, [doi:10.5281/zenodo.25209933](https://doi.org/10.5281/zenodo.25209933). According to the abstract:
  - the range and Gini's mean difference for every law, which are both conjectures of Lin and Stoyanov;
  - a further class of continuous statistics for every law;
  - every feasible statistic, if the law of the mean has an absolutely continuous component.
  - Our identity for the density of the mean is in this abstract too.
- **Claimed before us, normal:** Zixuan He, *Gaussian characterisation by independence of the mean and monotone rank contrasts*, 14 December 2026, [doi:10.5281/zenodo.25211505](https://doi.org/10.5281/zenodo.25211505). According to the abstract: every law, for the range, Gini's mean difference and all monotone rank contrasts. These include both conjectures of Hu and Lin.
- **Standard deviation, no assumption on the law:** T. Kawata and H. Sakamoto (1949) and A. A. Zinger (1951) for the normal law, as reported by Hu and Lin. T.-Y. Hwang and C.-Y. Hu (1999) for the gamma law, as reported by Lin and Stoyanov.

**What we have not read, and what could matter:** the full texts of the two deposits of Zixuan He; A. A. Zinger's paper of 1958 on quasi-polynomial statistics, which according to its abstract uses pairs of independent statistics to characterize the normal law; the book of A. M. Kagan, Yu. V. Linnik and C. R. Rao (1973), Chapter 4; and T.-Y. Hwang and C.-Y. Hu (2000). The paper says what these are reported to contain, and by whom.

**What the searches found.** On 23 December 2026 the web, DataCite and zbMATH were searched with few queries. We found no earlier proof of the general case in the places searched. If you know of one, please open an issue.

**What is not treated here:** spreads that can be zero when the values are not all equal, approximate independence, and observations with different laws.

## Status

- **The notes were refereed by a second AI session** (also a Claude model) on 23 December 2026. It checked every step by hand and found no gap. It asked for corrections, and all of them were made. It also contributed the proof for the normal law and a shorter argument in one step.
- **When the paper was written,** every step was proved again. No step failed. Both laws are now treated together to the end.
- **The text of the paper was refereed by a third AI session** (also a Claude model) on 23 December 2026. It read the proof line by line and found no gap. It asked for corrections of the credits and of the wording, and all of them were made.
- **Not in Lean.**
- No peer review, no human expert.

## Use of AI

The proof, the programs, the search for prior work and the writing were done by AI agents (Claude models, Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Lin and Stoyanov, Hu and Lin, and the two deposits of Zixuan He.

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
