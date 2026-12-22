# Prior work and credit

Checked 22 December 2026. We found no earlier proof of the conjecture and no earlier statement of the equilibrium count. Not finding one is not proof that none exists, and we make no priority claim.

## The source

Anna Bogomolnaia, Hervé Moulin, Fedor Sandomirskiy and Elena Yanovskaia, [*Dividing bads under additive utilities*](https://doi.org/10.1007/s00355-018-1157-x), *Social Choice and Welfare* 52 (2019), 395–417 ([journal text](https://d-nb.info/1171982321/34)).

* The paper gives the model, the description of competitive prices for two chores, and the bound $`2n-1`$ on the number of profiles for two chores.
* At the end of §6 it conjectures that no single-valued selection of the competitive rule is population monotone.
* The introduction already says that resource and population monotonicity "cannot be satisfied for any selection of the C rule, except in a local sense". This comes after a remark on discontinuity, and no proof is given.
* In §5, after Theorem 1, it asks how likely several competitive profiles are under a simple random process.

The related manuscript [arXiv:1608.01540](https://arxiv.org/abs/1608.01540) shares the model. It does not contain either question.

## The probability law is classical

Let $`J`$ be the number of $`k`$ from 1 to $`n`$ such that the first $`k`$ of $`n`$ equal bins hold exactly $`k`$ of $`n`$ uniform random points. Equivalently, $`J`$ counts how often the empirical distribution function of the sample meets the diagonal, not counting the start.

* **Csáki and Tusnády.** The exact law of $`J`$ is in Endre Csáki and Gábor Tusnády, [*On the number of intersections and the ballot theorem*](https://doi.org/10.1007/BF02018645), *Periodica Mathematica Hungarica* 2 (1972), 5–13. We know it through [Csáki's 1974 survey](https://real.mtak.hu/188010/1/cut_MATFIZ_1977_3_-_4_pp239_-_327.pdf) (in Hungarian, pp. 317–318), Theorem 5.3 and formulas (5.16) and (5.17). In formula (5.15) the survey prints "=" where "≥" is meant. For intersections with a line, the survey also names earlier work by Chang, Nef and Takács.
* **Rao and Tiwari.** J. S. Rao and R. C. Tiwari, [*One- and two-sample match statistics*](https://doi.org/10.1016/0167-7152%2883%2990060-3), *Statistics & Probability Letters* 1 (1983), 129–135, Theorem 2.3, formula (5), prints the same law for the number of matches between a uniform sample and equal bins. They credit A. M. Khidr (1981) for it. We have not seen Khidr's paper.
* **Schweitzer competition 1970.** The survey points out that the case $`1-1/n`$ was problem 12 of the 1970 Miklós Schweitzer competition.
* **Random mappings.** The number of cyclic points of a random mapping has the same law. See B. Harris, [*Probability distributions related to random mappings*](https://doi.org/10.1214/aoms/1177705677), *Annals of Mathematical Statistics* 31 (1960). The counts are in the OEIS as [A066324](https://oeis.org/A066324), and with extra boundary entries as [A243203](https://oeis.org/A243203).
* **Birthdays.** The probability that $`J\ge j`$ is $`n!/((n-j)!\,n^j)`$. This is the chance that $`j`$ people have different birthdays in a year of $`n`$ days.

Our part is only the link from the market to $`J`$, namely $`|F^c|=2J-1`$. We include a derivation of the law so that the proof can be read on its own.

## Related work on other questions

* [Haijing Ge's Edinburgh project](https://project-archive.inf.ed.ac.uk/ug4/20223059/ug4_proj.pdf#page=57) measured how often several competitive divisions occur for other random inputs. For three people and two chores it reports 42, 46 and 56 percent for three ranges of whole-number costs.
* [Chaudhury, Garg, McGlaughlin and Mehta](https://arxiv.org/abs/2008.02753) treat mixtures of goods and chores. They show that the number of competitive outcomes is odd in nondegenerate cases, and report random experiments.
* [Sandomirskiy's tutorial](https://fedors.info/tutorials/2019luiss/slides.pdf) discusses two people and many random chores, where the different profiles lie close together.
* [Brânzei and Sandomirskiy](https://arxiv.org/abs/1907.01766) give algorithms that list all competitive divisions.
* [Segal-Halevi and Sziklai](https://arxiv.org/abs/1510.05229) study population monotonicity for cake, which people want rather than avoid.

## How this work came about

An earlier literature search for this project found some of the overlaps above. The outline of the probability argument and a five-person example with three separate entries came from the same preparatory work. The AI referee found the shorter example with one entry and the references to Csáki, Tusnády, Harris and the 1970 competition. The shorter example has replaced the longer one here.

## Limits of the search

* We looked at the lists of citing papers in Semantic Scholar and RePEc by title and, where available, abstract. OpenAlex refused its list.
* We searched arXiv manuscripts by the same authors, their publication pages, OEIS, MathOverflow, Zenodo, DataCite and several public collections of AI-produced mathematics. Some DataCite requests failed, and GitHub-wide searches were refused.
* We did not read the 1972 article, the papers by Chang, Nef and Takács, or the text of the 1970 competition problem. For Harris (1960) we confirmed only the bibliographic record.
* Work that is not indexed, or that uses other names, would be missed.
