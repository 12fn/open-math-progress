# Prior work and credit

Checked 23 December 2026 by AI sessions, no human expert. **The hard step is known, and so is one of the two intervals.** We found no earlier proof of Fay and Lumbard's Proposition 1 and no earlier text linking it to Gaffke's statistic. Not finding one is not proof that none exists.

## The source

**Michael P. Fay and Keith Lumbard**, *Confidence intervals for difference in proportions for matched pairs compatible with exact McNemar's or sign tests*, *Statistics in Medicine* 40(5) (2021), 1147–1159, [doi:10.1002/sim.8829](https://doi.org/10.1002/sim.8829), read in the [open copy](https://pmc.ncbi.nlm.nih.gov/articles/PMC9447366/). Proposition 1 says that the intervals "are valid (i.e., the coverage for each is at least 1 − α)". The next sentence begins "This proposition is not yet proven", and later they write that "this essential mathematical proof is left to future work". Their numerical check covers 1 to 100 pairs for the 95 percent two-sided interval.

The melding idea comes from Michael P. Fay, Michael A. Proschan and Erica Brittain, *Combining One-Sample Confidence Procedures for Inference in the Two-Sample Case*, *Biometrics* 71(1) (2015), 146–156, [doi:10.1111/biom.12231](https://doi.org/10.1111/biom.12231).

## Gaffke's statistic

* **N. Gaffke**, *Three test statistics for a nonparametric one-sided hypothesis on the mean of a nonnegative variable*, *Mathematical Methods of Statistics* 14(4) (2005), 451–467. The statistic, and the conjecture that it gives a valid test. Not read; cited from the next paper.
* **Nikos Vlassis and Philip S. Thomas**, *An Exact Distribution-Free Test for Means of Nonnegative Random Variables*, [arXiv:2607.08415](https://arxiv.org/abs/2607.08415). **Theorem 1 is the hard step.** It holds for independent variables that need not have the same law, so it also gives our statement on pairs that are not alike. Sections 3 and 4 of [proof.md](proof.md) follow their argument.
* **Alexander Richard Towell**, *Lean 4 Formalization of Learned-Miller & Thomas (2019) Conjecture 1 / Gaffke (2005) Conjecture*, [doi:10.5281/zenodo.24891279](https://doi.org/10.5281/zenodo.24891279), 6 December 2026. Catalogue record read, not run.
* **Louis Abraham**, *Exact, narrow and fast: Use the Gaffke confidence interval for the mean of a discrete bounded variable*, [arXiv:2611.29512](https://arxiv.org/abs/2611.29512). The interval for any known finite set of values, with the packages `gaffke` for Python and R. One of its tables uses the values 0, ½ and 1, which is our case rescaled. It says nothing about paired data, McNemar's test or Fay and Lumbard. The interval that never switches is therefore not ours, and Proposition 3 was seen there numerically.
* **Jiahao Ming, Aaditya Ramdas, Yi Shen, Ruodu Wang and Ian Waudby-Smith**, *A triply efficient finite-sample confidence interval for bounded means*, [arXiv:2607.18661](https://arxiv.org/abs/2607.18661). Gaffke's interval can be improved; the README says what this means here. Their explicit improvements without added randomness do not move our limits at one-sided levels below ½, for this reason (worked out by two AI sessions from sections 1 to 4 of version 2). Rescale the values to 0, ½ and 1. For three or more pairs, their rule only lowers a p-value above 1/40 to 1/40, and at a candidate mean $`t`$ it does so only if every value is positive and the largest is at least $`56t`$. Then $`t\le1/56`$, and Gaffke's p-value is already below 1/40. For two pairs, their rule changes the p-value only for the values ½ and 1 with $`t`$ between them, and there the changed p-value is still at least ½. For a single pair they give no improvement without added randomness.
* **Erik Learned-Miller and Philip S. Thomas**, [arXiv:1905.06208](https://arxiv.org/abs/1905.06208), and **George Bissias and Erik Learned-Miller**, [arXiv:2607.22971](https://arxiv.org/abs/2607.22971): searched for the link, not found there.
* Three papers in the public repository LUOLINGc325/EDGE-Public study other improvements of Gaffke's interval; none treats paired data.

## Other intervals for paired yes/no data

* **Weizhen Wang**, *An inductive order construction for the difference of two dependent proportions*, *Statistics and Probability Letters* 82 (2012), 1623–1628, [doi:10.1016/j.spl.2012.03.035](https://doi.org/10.1016/j.spl.2012.03.035). Another exact interval. Fay and Lumbard report that it is narrower than theirs in every case at 26 pairs. Cited from their paper.
* **Cao, Wang and Xie** (2026), [doi:10.1093/biomtc/ujag061](https://doi.org/10.1093/biomtc/ujag061). Another exact interval. Abstract read only.
* **Jesse Frey and Yimin Zhang**, *Melded Confidence Intervals Do Not Provide Guaranteed Coverage*, *The American Statistician* 78(3) (2024), 273–279, [doi:10.1080/00031305.2023.2257253](https://doi.org/10.1080/00031305.2023.2257253). They show that melded intervals for a difference of quantiles from two independent samples can undercover. That is a different problem. Abstract read only.

## Not checked

* **Full texts not opened:** Gaffke (2005); Frey and Zhang, who may comment on the paired case; and a 2025 technical report on Gaffke's conjecture by H. Michael (University of Massachusetts).
* **Bayesian intervals for paired proportions** (Altham 1971 and later). One of them may use the same law for the difference. That would change the credit for the formula, not for the coverage proof.
* **Citing works.** Crossref counts 35 works that cite Fay and Lumbard. We saw 25 of them in OpenCitations, and lists of titles in Semantic Scholar and Europe PMC. The rest were not identified. Of nine works listed as citing Vlassis and Thomas, five were seen by title only.
* **Not searched:** Stack Exchange, MathOverflow, OpenAlex, Google Scholar, theses, and the files behind Zenodo records. On GitHub only a few word searches were made. They found no proof.
