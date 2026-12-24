# Prior work and credit

Checked 23 December 2026 by an AI audit, with one more search on 24 December. We found no earlier proof of the bound of three switches, of the exact condition, or of the simple tests. Not finding one is not proof that none exists, and we make no priority claim. **Many of the papers below were read only as abstracts; each entry says so.**

## The source

The model, and the proof that the best rule fishes at zero or full rate, are due to **Mark Opmeer**, *Optimal harvesting of a continuously age-structured population with density dependence*, *PLOS One* 20(9) (2025), e0333087, [doi:10.1371/journal.pone.0333087](https://doi.org/10.1371/journal.pone.0333087), who found one switch numerically for plaice. Read in full, except the program files.

* The paper describes its analysis as partial. The number of switches, a condition for one minimum size, and a proof of convergence for high fishing rates are not in it. They are open points of an analysis, not printed conjectures.
* On large highest rates it says that "it seems" that the switching length converges.
* A remark that one "typically finds that there exists one switch between minimal and maximal control" is about related problems, in its reference 16 (Hritonenko, Leite and Yatsenko). It is not a claim about its own model.

## Harvesting without an upper limit on the rate

That a best harvest without an upper limit on fishing can be taken at no more than two ages is a classical kind of result:

* **Lea F. Murphy and Steven J. Smith**, *Maximum sustainable yield of a nonlinear population model with continuous age structure*, *Mathematical Biosciences* 104 (1991), 259–270, [doi:10.1016/0025-5564(91)90064-P](https://doi.org/10.1016/0025-5564%2891%2990064-P). Abstract only.
* **Roger Arditi and Bernard Dacorogna**, *Maximum sustainable yield of populations with continuous age-structure*, *Mathematical Biosciences* 110 (1992), 253–270, [doi:10.1016/0025-5564(92)90040-4](https://doi.org/10.1016/0025-5564%2892%2990040-4). They also pointed out that a single age limit can be much less profitable than the best policy. Abstract only.
* **Bernard Dacorogna, François Weissbaum and Roger Arditi**, *Maximum sustainable yield with continuous age structure and density-dependent recruitment*, *Mathematical Biosciences* 120 (1994), 99–126, [doi:10.1016/0025-5564(94)90039-6](https://doi.org/10.1016/0025-5564%2894%2990039-6). Its abstract says that the problem is a special case of a general abstract maximization problem. **This could overlap with our results for general growth laws.** Abstract only.
* **Giorgio Busoni and Serena Matucci**, *A problem of optimal harvesting policy in two-stage age-dependent populations*, *Mathematical Biosciences* 143 (1997), 1–33, [doi:10.1016/S0025-5564(97)00011-4](https://doi.org/10.1016/S0025-5564%2897%2900011-4), showed, for a linear model with juveniles and adults and one more linear constraint, that the best policy harvests at most three ages. Three harvest ages are not the same as three switches, but this is the nearest count we found. Abstract only.
* **Natali Hritonenko and Yuri Yatsenko**, *The structure of optimal time- and age-dependent harvesting in the Lotka–McKendrik population model*, *Mathematical Biosciences* 208 (2007), 48–62, [doi:10.1016/j.mbs.2006.09.008](https://doi.org/10.1016/j.mbs.2006.09.008): one harvest age under natural conditions. Abstract only.

We have not read the full texts of the papers from 1991 to 1997, and we would be glad to hear of any overlap with the general growth laws treated here.

## Threshold rules with a limited rate

* **Louis Shuo Wang**, *Vital-Rate Feedback and Threshold Harvesting in Size-Structured Populations*, [arXiv:2606.25288](https://arxiv.org/abs/2606.25288) (2026), and **Louis Shuo Wang and Jiguang Yu**, *Optimal Harvesting of Size-Structured Populations with Environmental Feedback and Fixed Recruitment Flux*, [arXiv:2607.03790](https://arxiv.org/abs/2607.03790) (2026), study when one threshold is best, and when harvest windows appear, in size-structured models where recruitment does not respond to fishing. Long parts of both were read, not every page.
* **Jiguang Yu, Louis Shuo Wang and Ye Liang**, *Size-Selective Threshold Harvesting Under Nonlocal Crowding and Exogenous Recruitment*, *International Journal of Differential Equations* (2026), 2523535, [doi:10.1155/ijde/2523535](https://doi.org/10.1155/ijde/2523535), [arXiv:2603.27368](https://arxiv.org/abs/2603.27368), derive a threshold rule under a single-crossing assumption. The introduction and the statements of the theorems were read, the rest only searched by keyword.
* **Natali Hritonenko and Yuri Yatsenko**, *Maintenance of age-structured populations: optimal control, state constraints, and bang–bang regime*, *Journal of Biological Systems* 17 (2009), 793–816, [doi:10.1142/S0218339009003034](https://doi.org/10.1142/S0218339009003034), found a rule with three jumps between the extreme rates in a different problem, the upkeep of a herd without natural reproduction. Abstract only.

## Slots and sizes by computation

* **Robert N. M. Ahrens, Micheal S. Allen, Carl Walters and Robert Arlinghaus**, *Saving large fish through harvest slots outperforms the classical minimum-length limit when the aim is to achieve multiple harvest and catch-related fisheries objectives*, preprint (2019), [doi:10.1101/738708](https://doi.org/10.1101/738708), compare minimum lengths and harvest slots by computation, including density-dependent growth. Abstract only.
* **Rob van Gemert and Ken H. Andersen**, *Implications of late-in-life density-dependent growth for fishery size-at-entry leading to maximum sustainable yield*, *ICES Journal of Marine Science* 75 (2018), 1296–1305, [doi:10.1093/icesjms/fsx236](https://doi.org/10.1093/icesjms/fsx236), found by computation that plaice should be fished from a large size on. Our result for the plaice values agrees with this. Abstract only.
* **Jasper C. Croll, Tobias van Kooten and André M. de Roos**, *The consequences of density-dependent individual growth for sustainable harvesting and management of fish stocks*, *Fish and Fisheries* 24 (2023), 427–438, [doi:10.1111/faf.12736](https://doi.org/10.1111/faf.12736), report two regimes with a sudden shift between them as density dependence in growth gets stronger. This is about how a stock responds, not about two locally best rules. Abstract only.

## What is known and what is added

| Part | Known before | Added here, as far as we found |
|---|---|---|
| Rate zero or full | Proved by Opmeer for this model | Nothing |
| Existence of a best rule, switching function | Standard methods | Nothing |
| Number of switches | At most three harvest ages in a linear model without a limit on the rate (1997) | At most three switches with a limited rate, births that respond and a food equation; a certified example with three |
| One minimum size | Sufficient if the switching function crosses zero once (standard) | An exact condition at a given food level; a simple sufficient test; the constant 324/175 |
| Every single size loses | Known to happen (1992) | A simple condition for it |
| No limit on the rate | At most two harvest ages, as a type of result (1991, 1992, 1994) | Convergence of the best minimum size, if the best harvest without a limit is unique and at one size |
| General growth laws | Unclear to us; the 1994 paper could overlap | The bound of three and the conditions for weight gain = intake minus upkeep; no bound without shape conditions |
| Size of the gain | One age limit can be much less profitable (1992) | A lower bound of order M/K for slow growth |
| Maturity size, two peaks over food | Nothing found | Two certified examples |

## What was not opened or not searched

* **Not opened:** the full texts of all papers marked "Abstract only". For several older works (Beddington and Taylor 1973, Rorres and Fair 1975, Reed 1980, Getz 1980, Botsford 1981, Gurtin and Murphy 1981, Murphy and Smith 1990) not even an abstract was available to us. The books of Barbu and Iannelli and of Aniţa were not checked.
* **Citing works:** OpenAlex lists four works that cite Opmeer (24 December 2026). Two are the papers on threshold harvesting discussed above. The other two are a software paper on optimal control and a paper on invasive predators, which we know by title only.
* **Not searched:** zbMATH, MathOverflow, and the open web by a general search engine. Citing papers from Semantic Scholar could not be obtained.
* **DataCite, 24 December 2026:** a search in titles and abstracts of records since June 2025, by the name of Opmeer and by subject words, found no other work on this question.
* **GitHub:** one code search on 24 December 2026, by the DOI of the source (pone.0333087): 6 files, all citing the paper in the documentation of a numerical package. No search by topic.
