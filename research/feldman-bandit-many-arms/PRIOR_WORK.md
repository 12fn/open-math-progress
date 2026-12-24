# Prior work and credit

This is a short version of searches made by AI agents in December 2026. No human expert has checked it. **We found no earlier proof for three or more arms beyond the cases below. We could not read Rodman's paper in full, so we make no claim of novelty for the expected number of wins with several good arms.** We do not claim priority.

## The source

The conjecture is in M. Nouiehed and S. M. Ross, *A conjecture on the Feldman bandit problem*, [Journal of Applied Probability 55(1) (2018), 318–324](https://doi.org/10.1017/jpr.2018.19). We read only the abstract. One arm wins with chance $`\alpha`$, all others with chance $`\beta`$, and a good arm is one with the larger chance. So the conjecture has two halves: one good arm among bad ones, and one bad arm among good ones. The page proves both.

## Credit

* Nouiehed and Ross (J. Appl. Probab. 55 (2018) 318–324, [doi:10.1017/jpr.2018.19](https://doi.org/10.1017/jpr.2018.19)) made the conjecture for any number of arms. They proved it for $`k=1`$ and $`k=n`$, and for $`k=n-1`$ with two arms. *Read: abstract only.*
* Chen, Lin and Zhang (J. Appl. Probab. 61 (2024) 121–136, [doi:10.1017/jpr.2023.24](https://doi.org/10.1017/jpr.2023.24), [arXiv:2206.00821](https://arxiv.org/abs/2206.00821)) proved it for two arms, for general pay-off laws and utilities. The condition used here is theirs, and they showed that it is necessary. *Read: arXiv version 1, except the middle of the proof. The journal version was not read.*
* For the expected number of wins the rule was already known to be optimal: Feldman (Ann. Math. Statist. 33 (1962) 847–856, [doi:10.1214/aoms/1177704454](https://doi.org/10.1214/aoms/1177704454)) for two arms, extended to many arms by Rodman (Ann. Probab. 6 (1978) 491–498, [doi:10.1214/aop/1176995533](https://doi.org/10.1214/aop/1176995533)). *Feldman was not read and is described from Chen, Lin and Zhang. Read of Rodman: abstract only.*
* For independent arms, each with one of the same two reward laws, Banks and Sundaram (J. Appl. Probab. 29 (1992) 625–632, [doi:10.1017/s0021900200043448](https://doi.org/10.1017/s0021900200043448)) proved that myopic play is optimal for expected discounted reward over an infinite horizon. *Read: abstract only.*
* When a bad arm never wins, the problem is the classical search for one hidden object, solved by Blackwell; see Assaf and Zamir (Ann. Statist. 13 (1985) 1213–1221, [doi:10.1214/aos/1176349665](https://doi.org/10.1214/aos/1176349665)). *Read: abstract of Assaf and Zamir only. Blackwell was not read. The link to our problem is our remark.*
* Myopic play is also optimal in some channel-sensing problems where the state of the chosen channel is seen: Ahmad, Liu, Javidi, Zhao and Krishnamachari (IEEE Trans. Inform. Theory 55 (2009) 4040–4050, [doi:10.1109/tit.2009.2025561](https://doi.org/10.1109/tit.2009.2025561)); Mansourifard, Javidi and Krishnamachari (IEEE CDC 2012, 877–882, [doi:10.1109/cdc.2012.6425858](https://doi.org/10.1109/cdc.2012.6425858)). *Read: abstract of the first, most of the second.*
* For a different goal, reaching one fortune before another, Berry and Fristedt (Adv. Appl. Probab. 12 (1980) 958–971, [doi:10.2307/1426751](https://doi.org/10.2307/1426751)) showed that myopic play can fail with two dependent arms. They also proved that it is optimal there if one arm never wins or if the two win chances sum to 1. *Read: abstract only.*

"Myopic play" means: always play the arm that is best for the next play alone. In our model that is the arm most likely to be good.

## Result by result

| Result here | What was known |
|---|---|
| At least $`k`$ wins in $`n`$ plays, one good arm or one bad arm | **Known** for two arms, and for $`k=1`$ and $`k=n`$ with any number of arms. For three or more arms and $`2\le k\le n-1`$ we found no earlier proof. |
| General pay-off laws and utilities, one special arm | **Known** for two arms, with the same condition. For three or more arms we found no earlier proof. |
| The condition (C) cannot be dropped | **Known** for two arms, with the same argument. |
| Several good arms, chance of at least $`k`$ wins or general utility | Nothing earlier found. **No claim** for the expected number of wins (Rodman) or for independent arms with discounted expected reward (Banks and Sundaram). |
| Discounting, random number of plays | A corollary, partly known (Banks and Sundaram). |
| Failure for a prior on pairs, 80/81 against 1 | This example was not found. Other failures of myopic play are known (Berry and Fristedt, and others). |
| Failure with three arms; failure if the player may stop; the addition on priors | **No separate search was made.** |

## Not opened and not searched

* **The main risk:** the full papers of Nouiehed and Ross, Rodman, and Banks and Sundaram; Robert Keener, *Multi-armed bandits with simple arms*, [Advances in Applied Mathematics 7 (1986), 199–204](https://doi.org/10.1016/0196-8858%2886%2990031-x); and chapter 4 of the book of Berry and Fristedt, *Bandit Problems* (1985). They may contain more than we credit here, above all for several good arms.
* **Also not opened:** Feldman; Blackwell; Denardo, Park and Rothblum on risk-sensitive bandits (2007); Castanon, *Optimal search strategies in dynamic hypothesis testing* (1995); Assaf and Zamir (1987); Benzing, Kalin and Theodorescu on the Bernoulli three-armed bandit (1986); Ginebra and Clayton (1997).
* **Searched:** Crossref, DataCite, OpenCitations, Europe PMC, and works citing the two papers on the conjecture. OpenCitations lists one work that cites Nouiehed and Ross (the paper of Chen, Lin and Zhang) and none that cites the latter.
* **Not searched:** Semantic Scholar, OpenAlex, zbMATH, SSRN, Google Scholar, Project Euclid and the publishers' own sites, MathOverflow and Mathematics Stack Exchange, and most works that cite Rodman, Keener, Castanon or Ahmad and others.
* **GitHub:** one code search on 24 December 2026, by the DOI of the source (jpr.2018.19): no file. No search by topic.
