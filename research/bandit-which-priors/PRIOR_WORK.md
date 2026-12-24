# Prior work and credit

This is a short version of searches made by AI agents in December 2026. No human expert has checked it. **We found no earlier proof of the results marked as ours. We could not read Rodman (1978), Keener (1986) or Yoshida (1993), which may contain the case of expected total pay-off with optional stopping, so we make no claim of novelty for that case.** We do not claim priority.

## The source

The question comes from our [earlier page](../feldman-bandit-many-arms/), which asks which priors on the set of good arms make "play the arm most likely to be good" the best rule. That page proves a conjecture in M. Nouiehed and S. M. Ross, *A conjecture on the Feldman bandit problem*, [Journal of Applied Probability 55(1) (2018), 318–324](https://doi.org/10.1017/jpr.2018.19). We read only the abstract. The conjecture is true. The condition (C) on the pay-off laws is due to Chen, Lin and Zhang ([J. Appl. Probab. 61 (2024), 121–136](https://doi.org/10.1017/jpr.2023.24), [arXiv:2206.00821](https://arxiv.org/abs/2206.00821)). The rule itself goes back to D. Feldman (Ann. Math. Statist. 33 (1962) 847–856, [doi:10.1214/aoms/1177704454](https://doi.org/10.1214/aoms/1177704454)) for two arms, and to L. Rodman (Ann. Probab. 6 (1978) 491–498, [doi:10.1214/aop/1176995533](https://doi.org/10.1214/aop/1176995533)) for many arms, both for the expected number of wins. Feldman was not read; of Rodman we read the abstract only. For this goal we make no claim of novelty in result 1 either. The earlier page has its own [list of credits](../feldman-bandit-many-arms/PRIOR_WORK.md), and they apply here too.

## Credit

1. The condition that the minimum is attained at least twice is, for $`-\log W`$, the three-element exchange condition known from gross substitutes valuations and discrete convex analysis: Reijnierse, van Gellekom and Potters (Economic Theory 20 (2002) 767–776, [doi:10.1007/s00199-001-0248-5](https://doi.org/10.1007/s00199-001-0248-5)); see Murota's survey, [arXiv 2212.03598](https://arxiv.org/abs/2212.03598), condition (3.6). *Read: the relevant section of Murota. Reijnierse et al. was not read and is cited from Murota.*
2. For two arms and priors on two points, Kelley (Ann. Statist. 2 (1974) 1056–1062, [doi:10.1214/aos/1176342827](https://doi.org/10.1214/aos/1176342827)) gave necessary and sufficient conditions for the myopic rule. *Read: abstract only.*
3. That myopic play can fail when several arms are used per round was shown for channel sensing by Wang and Chen ([arXiv 1103.1784](https://arxiv.org/abs/1103.1784)), where a round pays if at least one sensed channel is good. Their two examples have two rounds with three of six channels in each. They also proved it optimal for two rounds with two channels in each when p11 >= p01. *Read: the relevant sections of the full text.*
4. For independent channels and expected reward, Ahmad and Liu (Allerton 2009, 1361–1368, [doi:10.1109/allerton.2009.5394517](https://doi.org/10.1109/allerton.2009.5394517), [arXiv 0910.1954](https://arxiv.org/abs/0910.1954)) proved the greedy rule optimal for any number of channels per round when p11 >= p01. *Read: abstract and parts of the text.*
5. The cases k = 1 and k = n follow from Muirhead's inequality. Nouiehed and Ross (J. Appl. Probab. 55 (2018) 318–324, [doi:10.1017/jpr.2018.19](https://doi.org/10.1017/jpr.2018.19)) proved them for one arm different from the rest. *Read: Nouiehed and Ross, abstract only. Muirhead (Proc. Edinburgh Math. Soc. 21 (1902) 144–162, [doi:10.1017/s001309150003460x](https://doi.org/10.1017/s001309150003460x)) was not read; the step that is needed is proved on our page.*
6. For independent arms and an infinite horizon with discounting, Banks and Sundaram (J. Appl. Probab. 29 (1992) 625–632, [doi:10.1017/s0021900200043448](https://doi.org/10.1017/s0021900200043448)) proved that myopic play is optimal. *Read: abstract only.*
7. For independent arms with linear or exponential utility, Denardo, Park and Rothblum (Math. Oper. Res. 32 (2007) 374–394, [doi:10.1287/moor.1060.0240](https://doi.org/10.1287/moor.1060.0240)) proved that it is optimal to play an arm not dominated by the others. *Read: abstract only.*
8. The threshold for a single arm and a fixed number of plays is classical; see Bradt, Johnson and Karlin (Ann. Math. Statist. 27 (1956) 1060–1074, [doi:10.1214/aoms/1177728073](https://doi.org/10.1214/aoms/1177728073)) and Niño-Mora ([arXiv 2207.14189](https://arxiv.org/abs/2207.14189)). *Read: Niño-Mora, abstract only. Bradt et al. was not read.*
9. A related question, when to abandon one project for another, is treated by McCardle, Tsetlin and Winkler (Oper. Res. 66 (2018) 799–813, [doi:10.1287/opre.2017.1701](https://doi.org/10.1287/opre.2017.1701)). *Read: abstract only.*

"Myopic play" and "the greedy rule" mean: always play what is best for the next play alone. In our model that is the arm most likely to be good. In items 3 and 4, p11 and p01 are the chances that a channel is good next time, if it is good or bad now.

## Result by result

The numbers are those of the [README](README.md#the-results).

| Result here | What was known |
|---|---|
| 1. Three arms: the rule is best if and only if (M) | The condition is **known** as an object (credit 1). For its role in the bandit problem we found nothing earlier. |
| 2. The condition (P) is not necessary | Nothing earlier found. |
| 3. Three arms with zero weights | Nothing earlier found. |
| 4. Four or more arms: a necessary condition | Same credit as result 1. Nothing earlier found for bandits. |
| 5. Several plays per round: failure with four rounds | That such rules can fail is **known** (credit 3). This example was not found. |
| 5. Two rounds of any sizes; three rounds of two of three arms | Close neighbours (credits 3 and 4), with other goals or independent arms. Nothing earlier found. |
| 6. Exchangeable arms, "at least one win" and "all plays win" | **A short corollary** of Muirhead's inequality (credit 5). |
| 6. Three plays; failure at four plays | Nothing earlier found. |
| 7. Stopping allowed, independent arms, linear or exponential utility | **Uncertain, no claim** (credits 6 to 8, and the sentence at the top). For one arm the threshold is known. |
| 7. Failures for other utilities and for one good arm | These examples were not found. That risk aversion can spoil simple rules is known (J. E. Smith and C. Ulu, *Risk aversion, information acquisition, and technology adoption*, [Operations Research 65 (2017), 1011–1028](https://doi.org/10.1287/opre.2017.1601), abstract only). |

*Why Wang and Chen do not contradict result 5.* One of their examples has two rounds, and the myopic rule fails there. We prove that two rounds never fail. The goals differ. There a round pays 1 if at least one of the sensed channels is good, so the pay-off is not a function of the total number of wins. Ours is. The models differ too: their channels change between rounds, and our arms do not.

## Not opened and not searched

* **The main risk for result 7, and for result 1 with the expected total pay-off:** L. Rodman, *On the many-armed bandit problem*, [Annals of Probability 6 (1978), 491–498](https://doi.org/10.1214/aop/1176995533); R. Keener, *Multi-armed bandits with simple arms*, [Advances in Applied Mathematics 7 (1986), 199–204](https://doi.org/10.1016/0196-8858%2886%2990031-x); Y. Yoshida, *Optimal stopping problems for multiarmed bandit processes with arms' independence*, [Computers and Mathematics with Applications 26(12) (1993), 47–60](https://doi.org/10.1016/0898-1221%2893%2990058-4); and the full paper of Denardo, Park and Rothblum.
* **The main risk for results 1 and 4:** the book of Presman and Sonin on sequential control with incomplete information, and the book of Berry and Fristedt, *Bandit Problems* (1985). The literature on exchange conditions and discrete convex analysis was not searched for the question whether (HTP) is sufficient.
* **Also not opened, or abstract only:** Samaranayake on dependent win/lose arms (1992); Benzing, Hinderer and Kolonko (1984); Benzing, Kalin and Theodorescu on three arms (1986); O'Flaherty (1989); Pandelis and Teneketzis on several plays at a time (1999).
* **Searched:** Crossref, DataCite, OpenCitations and Europe PMC, by topic and by works that cite the main sources. OpenCitations lists one work that cites Nouiehed and Ross (the paper of Chen, Lin and Zhang) and none that cites the latter.
* **Not searched:** general web search, Semantic Scholar, OpenAlex, zbMATH, Stack Exchange, publishers' own sites, and most works that cite Banks and Sundaram, Ahmad and Liu, Wang and Chen, Kelley, or Reijnierse and others.
* **GitHub:** five code searches on 24 December 2026. "exchangeable arms" with myopic, and "two-type bandit": no file. bandit with "gross substitutes" and myopic (26 files), "Nouiehed" with "Feldman" (97 files, 50 of them listed), and "batched bandit" with myopic and counterexample (22 files): by their names, lists of conference papers, bibliographies and other texts not about this question. We opened none of them. Not a complete search.
