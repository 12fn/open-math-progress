# Prior work and credit

Checked 24 December 2026 by a separate AI session that did not write the proofs. **Our searches found no earlier proof of the cases on this page, except that $`n=1`$ is possibly known.** Not finding one is not proof that none exists, and we make no priority claim. Below we say for each work how much of it was read.

## The source

**Ka Yin Leung and Odo Diekmann**, *Dangerous connections: on binding site models of infectious disease dynamics*, *Journal of Mathematical Biology* 74(3) (2017), 619–671, [doi:10.1007/s00285-016-1037-x](https://doi.org/10.1007/s00285-016-1037-x), [arXiv:1601.05249](https://arxiv.org/abs/1601.05249). (Section 4.4 and Appendix 2 read closely, the rest searched.)

* The model, the fixed point problem (4.35), the formula for $`R_0`$ and the conjecture are theirs. The conjecture is in Section 4.4. It speaks about $`R_0<1`$ and $`R_0>1`$. The case $`R_0=1`$ is an addition here.
* In Appendix 2 they prove that the first component of the map is monotone and sublinear. For the second component they call their attempt unsuccessful. They report that numerical work suggested the same properties for it. We give rates where these properties fail. The result was stated as a conjecture, so nothing in their paper is wrong because of this.

## The network model

* **K. Y. Leung, M. Kretzschmar and O. Diekmann**, *Dynamic concurrent partnership networks incorporating demography*, *Theoretical Population Biology* 82(3) (2012), 229–239, [doi:10.1016/j.tpb.2012.07.001](https://doi.org/10.1016/j.tpb.2012.07.001). It introduced the network. (Abstract only.)
* **K. Y. Leung, M. Kretzschmar and O. Diekmann**, *SI infection on a dynamic partnership network: characterization of $`R_0`$*, *Journal of Mathematical Biology* 71(1) (2015), 1–56, [doi:10.1007/s00285-014-0808-5](https://doi.org/10.1007/s00285-014-0808-5). The infection without recovery on this network. It leaves the uniqueness of the endemic state for later work. (Extracts read.)

## One partner at a time

With $`n=1`$ the model is a pair formation model. Such models were brought into epidemiology by **K. Dietz and K. P. Hadeler**, *Epidemiological models for sexually transmitted diseases*, *Journal of Mathematical Biology* 26(1) (1988), 1–25, [doi:10.1007/bf00280169](https://doi.org/10.1007/bf00280169). (Abstract only.)

**M. Kretzschmar and K. Dietz**, *The effect of pair formation and variable infectivity on the spread of an infection without recovery*, *Mathematical Biosciences* 148(1) (1998), 83–113, [doi:10.1016/s0025-5564(97)10008-6](https://doi.org/10.1016/s0025-5564%2897%2910008-6), study the endemic equilibrium of such a model. **We could not read this paper beyond its abstract. It may contain our Theorem 2 for $`\gamma=0`$, so we call the case $`n=1`$ possibly known.** The argument is elementary in any case.

## Similar questions for other models

* **J. C. Miller and A. C. Slim**, *Saturation effects and the concurrency hypothesis: Insights from an analytic model*, *PLOS ONE* 12(11) (2017), e0187938, [doi:10.1371/journal.pone.0187938](https://doi.org/10.1371/journal.pone.0187938). The closest model: births, deaths and changing partners, but a free place finds a new partner at once. Endemic levels are computed numerically. (Extracts of the main text read, the supplement not.)
* **A. A. Lashari and P. Trapman**, *Branching process approach for epidemics in dynamic partnership network*, *Journal of Mathematical Biology* 76 (2018), 265–294, [doi:10.1007/s00285-017-1147-0](https://doi.org/10.1007/s00285-017-1147-0). A stochastic version of the network. (Keyword search only.)
* **S. Kang**, *The endemic equilibrium of the node-level pair-based SIS model is unique and globally attracting*, Zenodo, December 2026, [doi:10.5281/zenodo.25528733](https://doi.org/10.5281/zenodo.25528733). A fixed network, without births, deaths or change of partners. People can be infected again. (Abstract only; not checked by us.)
* **T. Oraby and S. Bhattacharyya**, *A Multiscale Model of Negotiation for Protection against Sexually Transmitted Infections in College Student Partnerships*, Research Square, December 2026, [doi:10.21203/rs.3.rs-12203182/v1](https://doi.org/10.21203/rs.3.rs-12203182/v1). It reduces the endemic states of a pair formation model with reinfection to fixed points of a function of one variable. (Abstract only.)
* **J. Zhang, Z. Jin and Y. Chen**, *Analysis of sexually transmitted disease spreading in heterosexual and homosexual populations*, *Mathematical Biosciences* 242(2) (2013), 143–152, [doi:10.1016/j.mbs.2013.01.005](https://doi.org/10.1016/j.mbs.2013.01.005). One endemic equilibrium in a model with reinfection on fixed contact graphs of two groups. (Abstract only.)

## The method

The route that Leung and Diekmann tried is due to M. A. Krasnoselskii, *Positive Solutions of Operator Equations* (1964). **H. W. Hethcote and H. R. Thieme**, *Stability of the endemic equilibrium in epidemic models with subpopulations*, *Mathematical Biosciences* 75(2) (1985), 205–227, [doi:10.1016/0025-5564(85)90038-0](https://doi.org/10.1016/0025-5564%2885%2990038-0), used it for epidemic models. (Both cited after Leung and Diekmann, not read.) Positive matrices, expansion at the threshold, Chebyshev's inequality for ordered functions and the implicit function theorem are standard tools.

## Known before, and added here

| Part | Known before | Added here, as far as we found |
|---|---|---|
| At least one steady state above the threshold | Not proved in the source. For many models this follows from standard theory, so it may be called half routine. | A proof for every $`n`$ and $`\gamma`$ |
| No steady infection for $`R_0\le 1`$ | Conjectured for $`R_0<1`$ | A proof without recovery, for $`n\ge 2`$ |
| $`n=1`$ | Possibly known, see above | A short worked case |
| Uniqueness without recovery | Conjectured | $`n=2`$; $`n\ge 3`$ for slow pair formation; $`n\ge 3\cdot10^{15}`$ |
| Direction at the threshold | Nothing found for this model | Forward without recovery; a formula for every $`\gamma`$ |
| Second component of the map | Attempt called unsuccessful | Explicit rates where the needed properties fail |

## Limits of the search

* **Searched:** the works that cite the source (OpenAlex, OpenCitations, Europe PMC, Semantic Scholar), read by title, with the closest ones opened; later papers of the authors by keyword; works that cite the neighbouring papers, by title; preprint and data archives by topic; a few public lists of solved problems.
* **GitHub:** no phrase search was made. We read three pull requests on related models in facebookresearch/atlas-lean (24 December 2026). Number 40535 states, without proof, facts on the branching process of free binding sites for n = 1 (after Lashari and Trapman 2018). Number 40097 proves the offspring law of a free site for n = 1. Number 17220 proves the stationary degree distribution of the partnership network (after Leung, Kretzschmar and Diekmann 2015). None is about the existence or uniqueness of the endemic state.
* **Not opened:** Kretzschmar and Dietz (1998), Dietz and Hadeler (1988), Leung's thesis (Utrecht 2016), the supplement of Miller and Slim (2017), J. C. Miller, A. C. Slim and E. M. Volz (2012), J. C. Miller and E. M. Volz (2013), J. O. Lloyd-Smith and others (2004), the collection "Epidemics on Networks" (2024), which cites the source, and the full texts marked "abstract only" above.
* **Not searched:** the general web, MathOverflow, and several trackers of solved problems. For 29 works that cite neighbouring papers not even the title was checked. For Kretzschmar and Dietz (1998) we saw the titles of about 57 of the 98 citing works.
