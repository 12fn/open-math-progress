# Prior work: the endemic equilibrium with waning immunity and vaccination

Search date: 23 December 2026. Done by separate AI sessions (Claude, Anthropic).

**Question of the search.** Has Conjecture 4.3 of El Khalifi and Britton (2023) been proved, for some k > 2 with vaccination?

**Result.** No proof was found. The case without vaccination and the case k = 2 are due to the authors. Uniqueness is known in neighbouring models.

| Source | Result |
|---|---|
| M. El Khalifi, T. Britton, J. R. Soc. Interface 20 (2023) 20230042, Section 4 and the supplement | Proposition 4.1 (no vaccination, every k), Proposition 4.2 (vaccination, k = 2), Conjecture 4.3 (vaccination, k > 2) |
| The preprint, arXiv 2211.09062 | there both cases, with and without vaccination, are one conjecture (4.1) |
| M. El Khalifi, T. Britton, arXiv 2311.00592 = J. Theor. Biol. 587 (2024) 111815 | a wider model: the speed of waning differs between two types of persons. It also has k steps and vaccination rates for each step (Sections 3 and 4). The uniqueness statements there (Propositions 1 and 3) are for models without vaccination. The conjecture is not treated |
| S. Kang, *Threshold and multiplicity of endemic equilibria under recurrent vaccination with random waning immunity*, Zenodo 10.5281/zenodo.24676856 (30 November 2026), latest version 10.5281/zenodo.25528477 (22 December 2026), read in the latest version | the model of Foutel-Rodier, Charpentier and Guérin, without births and deaths. No endemic equilibrium at or below the threshold, for every law of waning and vaccination times (Theorem 1). Uniqueness for fixed intervals (Theorem 2, with a reservation stated there) and for a constant vaccination rate (Theorem 3). A law with exactly three equilibria (Proposition 4). Theorem 3 covers the model with k steps only if all vaccination rates are equal and μ = 0. The paper does not mention El Khalifi and Britton |
| F. Foutel-Rodier, A. Charpentier, H. Guérin, arXiv 2306.13633 | uniqueness if the waning curve is the same for everybody, or one leap at a random time (Proposition 4). They mention the paper of El Khalifi and Britton, not the conjecture |
| H. Guérin, A. B. Zotsa-Ngoufack, arXiv 2505.00601 (2026 in SIAM J. Appl. Math. 86, as cited by Kang) | random susceptibility curves with memory of the last infection, also with vaccination, without births and deaths. Uniqueness under a condition on the curves (Theorem 3.6), which can fail when a vaccination lowers the susceptibility. An example with two endemic equilibria. They mention the paper of El Khalifi and Britton, not the conjecture |
| H. R. Thieme, J. Yang (2002), H. Inaba (2001), W. O. Kermack, A. G. McKendrick (1932) | uniqueness for continuous waning without vaccination, as cited by El Khalifi and Britton and by Kang. Not read |
| R. Forien and co-authors | uniqueness without vaccination for random curves, as cited by Kang. Not read |
| T. C. Reluga, J. Medlock, A. S. Perelson, *Backward bifurcations and multiple equilibria in epidemic models with structured immunity*, J. Theor. Biol. 252 (2008) 155–165 | cited by El Khalifi and Britton for similar models with immunity states. Read in the open version at PubMed Central (PMC2426912): the model, Theorems 1 to 3 and the examples, not the appendix. No births, deaths or vaccination. Uniqueness of the endemic equilibrium for β > 1 under a condition on the table of immunity levels after an infection; the table for "fully immune after every infection" satisfies it (checked by hand). So it covers the present model without vaccination and without births and deaths, and not Conjecture 4.3 |
| Le, King and Magpantay, *The impact of infection-derived immunity on disease dynamics*, J. Math. Biol. 83 (2021) 61 | compares models of imperfect immunity, older than the conjecture. Known from search results only |
| DataCite, arXiv, web searches | nothing on the conjecture |
| GitHub code and issues, by arXiv number and authors | nothing found |
| Some public lists of results by other AI-assisted projects, copies of December 2026 | only the paper of Kang |

**Known methods.** Chebyshev's sum inequality is standard. Kang and Foutel-Rodier, Charpentier and Guérin use the same kind of inequality for integrals.

**Not possible.** Crossref and zbMATH could not be searched on that day. No list of papers that cite the source was available. MathSciNet was not used.

An earlier proof may exist in one of these places. If you know one, it should be named on the page.
