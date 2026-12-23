# Prior work and credit

Checked 22 and 23 December 2026. We found no earlier paper with the criterion (C) for on/off schedules, or with its closed form for a finite cap. **But we could not read the full text of the closest papers, so the criterion may be known in another form.** We make no priority claim. "Abstract only" below means that we did not read more than the abstract.

## The source

Cameron Meaney, Mohammad Kohandel and Arian Novruzi, *Temporal optimization of radiation therapy to heterogeneous tumour populations and cancer stem cells*, *Journal of Mathematical Biology* 85(5), 51 (2022), [doi:10.1007/s00285-022-01819-y](https://doi.org/10.1007/s00285-022-01819-y), [preprint](https://doi.org/10.1101/2022.01.26.477741). The model, Theorem 2.7 and the conjecture in Remark 2.8 are theirs.

## The form for all caps is known in substance

For equal $`\beta`$ our condition holds for all caps exactly when $`(\alpha_1-\alpha_2)^2\le8\beta`$. This follows in one line from the linear-quadratic-resensitization formula:

* L. R. Hlatky, P. Hahnfeldt and R. K. Sachs, *Influence of time-dependent stochastic heterogeneity on the radiation response of a cell population*, *Mathematical Biosciences* 122(2) (1994), 201–220, [doi:10.1016/0025-5564(94)90058-2](https://doi.org/10.1016/0025-5564%2894%2990058-2). Abstract only.
* David J. Brenner, Lynn R. Hlatky, Philip J. Hahnfeldt, Eric J. Hall and Rainer K. Sachs, *A convenient extension of the linear-quadratic model to include redistribution and reoxygenation*, *International Journal of Radiation Oncology, Biology, Physics* 32(2) (1995), 379–390, [doi:10.1016/0360-3016(95)00544-9](https://doi.org/10.1016/0360-3016%2895%2900544-9). We did not read the full text.

If $`\alpha`$ varies with variance $`\sigma^2`$, survival after an amount $`D`$ is $`\exp(-\alpha D-(\beta-\sigma^2/2)D^2)`$. We read this formula in the open review of [Badri and Leder (2016)](https://doi.org/10.1186/s13062-016-0142-5), eq. (3), not in the originals. The quadratic coefficient is nonnegative exactly when $`\sigma^2\le2\beta`$. For two types the largest variance over all mixtures is $`(\alpha_1-\alpha_2)^2/4`$. That is our condition, with the same constant.

The formula is exact for a normal distribution and approximate otherwise. We did not see in these sources a proof that the condition is exact for two types at every amount, or that it decides the best schedule in this model.

## Close neighbours

* **V. Y. Kuperman**, *Effect of intratumor heterogeneity on BED for hypofractionated dose regimens*, *Medical Physics* 46(10) (2019), 4690–4698, [doi:10.1002/mp.13689](https://doi.org/10.1002/mp.13689). Abstract only. It derives "the necessary and sufficient condition which ensures that, compared to standard fractionation, hypofractionation increases" the effect on the tumour, for mixed sensitivity. The abstract describes a different question: the number of fractions varies at a fixed effect on normal tissue. It mentions no cap on the total amount and no exchange between types.
* **V. Y. Kuperman**, *Effect of heterogeneous radiosensitivity on the optimal fractionation in radiotherapy*, *Physica Medica* 67 (2019), 185–191, [doi:10.1016/j.ejmp.2019.10.022](https://doi.org/10.1016/j.ejmp.2019.10.022). Abstract only. An optimal number of fractions exists, and fewer fractions can help or hurt, depending on the variances.
* **V. Y. Kuperman and L. M. Lubich**, *Effect of reoxygenation on hypofractionated radiotherapy of prostate cancer*, *Medical Physics* 47(10) (2020), 5383–5391, [doi:10.1002/mp.14343](https://doi.org/10.1002/mp.14343). Abstract only. Nearly the same model of two types that turn into each other, with solutions for slow and fast exchange. Fast exchange is the limit used in our proof. The abstract states no criterion for the best schedule. There are follow-ups from [2021](https://doi.org/10.1088/1361-6560/abfc8e) and, with Gregory S. Spradlin, [2022](https://doi.org/10.1016/j.ejmp.2021.12.003).

## Splitting can win: known

* **Philip Hahnfeldt and Lynn Hlatky**, *Cell Resensitization during Protracted Dosing of Heterogeneous Cell Populations*, *Radiation Research* 150(6) (1998), 681, [doi:10.2307/3579891](https://doi.org/10.2307/3579891), and an [earlier paper](https://doi.org/10.2307/3579167) of 1996. Abstracts only. Under broad assumptions, and leaving repair aside, spreading an amount over time removes more cells of a mixed population than giving it at once. So the effect behind Theorem 2 was known. What we add is the statement for this model, for every $`N>m\ge1`$.
* **Yong Yang and Lei Xing**, *Optimization of radiotherapy dose-time fractionation with consideration of tumor specific biology*, *Medical Physics* 32(12) (2005), 3666–3677, [doi:10.1118/1.2126167](https://doi.org/10.1118/1.2126167). They optimized schedules in a model of this kind. Badri and Leder report that the best amounts were not all equal.
* **Einar Bjarki Gunnarsson, Benedikt Vilji Magnússon and Jasmine Foo**, *Optimal dosing of anti-cancer treatment under drug-induced plasticity* (2024), [arXiv:2412.16391](https://arxiv.org/abs/2412.16391). Two cell states with switching caused by the drug. The best plan ranges from a constant low dose to pulses at the maximum. The model is different (long-run growth), but the alternative is the same.

## Related optimization

* Few large or many small amounts, for one type of tumour cell: [Mizuta and coauthors (2012)](https://doi.org/10.1016/j.ijrobp.2012.01.004), [Unkelbach and coauthors (2013)](https://doi.org/10.1088/0031-9155/58/1/159), [Bortfeld and coauthors (2015)](https://doi.org/10.1287/ijoc.2015.0659).
* With an upper bound on each amount: Bruni, Conte, Papa and Sinisgalli, [2015](https://doi.org/10.1007/s00285-014-0805-8) and [2019](https://doi.org/10.1093/imammb/dqx020).

For these we checked the records and, in part, the abstracts.

## Tools

The proofs use standard tools: the correlation inequality of [Fortuin, Kasteleyn and Ginibre (1971)](https://doi.org/10.1007/BF01651330), pipage rounding ([Ageev and Sviridenko 2004](https://doi.org/10.1023/B:JOCO.0000038913.96607.c2)), the Riesz and Hardy–Littlewood rearrangement inequality, and the variance bound in [Hoeffding (1963)](https://doi.org/10.1080/01621459.1963.10500830).

## What we add, as far as we found

| Part | Known before | Added here |
|---|---|---|
| Criterion (C) | A necessary and sufficient condition for a neighbouring question (Kuperman 2019) | An equivalence for on/off schedules in this model, for all numbers of windows, exchange rates, starts and weights together |
| Equal $`\beta`$ | $`(\alpha_1-\alpha_2)^2\le8\beta`$, in substance | The exact threshold for a finite cap |
| Theorem 2 | Splitting can win in mixed populations | Coefficients in this model for every $`N>m\ge1`$, with ratio 3 |
| Theorem 3 | Interior optimal amounts in related problems | A unique critical minimizer in this model for every $`N`$, $`m`$ and common ratio |

## Limits of the search

We searched Crossref, DataCite and Europe PMC, looked at works citing the source and at works citing the papers of Kuperman and of Hlatky and Hahnfeldt by title, and looked for the topic on a few public lists of claimed solutions. A search of code on GitHub by topic and by the authors' names (23 December 2026) found nothing on this. **Not searched:** Stack Exchange and the general web. Some indexes limited the number of queries. No separate search was made for the [one-variable form](one-variable-form.md).
