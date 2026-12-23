# Prior work and credit

Checked 23 December 2026 by a separate AI audit. We found no earlier proof in the sources we could search. **That search did not include Hodge's thesis.** Not finding a proof does not show that none exists, and we make no priority claim.

## The source

**Dipayan Banerjee, Alan L. Erera and Alejandro Toriello**, *On linear threshold policies for continuous-time dynamic yield management*, *Operations Research Letters* 59 (2025), 107245, [doi:10.1016/j.orl.2025.107245](https://doi.org/10.1016/j.orl.2025.107245), [arXiv:2403.11443](https://arxiv.org/abs/2403.11443). We read version 2 on arXiv. Page numbers refer to it.

* Page 2 states Hodge's conjecture that the step widths of the optimal threshold converge to a finite positive constant, and says: "it remains unproven to our knowledge".
* Pages 18–19 add the stronger conjecture that this constant depends on the two rates but not on the prices. The paper gives no formula. For rates 1 and 1 it reports "approximately 0.69" for the step and "approximately 1.44" for the slope, and an extrapolated slope of 1.4420. The exact values are $`\log2=0.6931`$ and $`1/\log2=1.4427`$.
* Theorem 1 of the paper shows that a linear threshold with any slope strictly between $`\lambda_1`$ and $`\lambda_1+\lambda_2`$ has bounded regret. So linear rules were already known to be good. Our result is about the optimal threshold itself.
* Both conjectures are printed for two fares. For more fares the paper studies linear rules, not the steps of the optimal thresholds.

## Hodge's thesis: not read

**D. J. Hodge**, *Problems of Stochastic Optimal Control and Yield Management*, PhD thesis, University of Cambridge, 2008. We know the conjecture only through the 2025 paper, and we could not consult the thesis. **It may contain the value of the limit.** One sign points that way. The 2025 paper quotes a formula from p. 69 of the thesis as its Theorem 12, on excursions above a line. It contains a quantity $`\kappa`$. At the slope $`\lambda_2/\log(1+\lambda_2/\lambda_1)`$ this $`\kappa`$ equals $`\lambda_2`$.

## The threshold rule

That the optimal policy is a threshold policy is due independently to the following three, as credited in the 2025 paper. We saw only abstracts of the first two.

* **Youyi Feng and Baichun Xiao**, *A Dynamic Airline Seat Inventory Control Model and Its Optimal Policy*, *Operations Research* 49(6) (2001), 938–949, [doi:10.1287/opre.49.6.938.10026](https://doi.org/10.1287/opre.49.6.938.10026).
* **Yigao Liang**, *Solution to the Continuous Time Dynamic Yield Management Model*, *Transportation Science* 33(1) (1999), 117–123, [doi:10.1287/trsc.33.1.117](https://doi.org/10.1287/trsc.33.1.117).
* **W. Zhao**, *Dynamic and Static Yield Management Models*, PhD thesis, University of Pennsylvania, 1999. Not read.

## The constant is a familiar number in statistics

Suppose events arrive at random and you test the rate $`\lambda_1`$ against the rate $`\lambda_1+\lambda_2`$. After $`N`$ events in time $`t`$ the logarithm of the likelihood ratio is $`N\log(1+\lambda_2/\lambda_1)-\lambda_2t`$. It is zero on the line with slope $`\lambda_2/\log(1+\lambda_2/\lambda_1)`$. This is the slope of our threshold. The same number is the usual reference value of the Poisson CUSUM chart. What is proved here is that the optimal threshold follows it. We found nobody who links the two.

* **Stan Heidema, Ivo V. Stoepker, Ralph Huits and Edwin R. van den Heuvel**, *The Poisson CUSUM Chart for Monitoring Small Counts: Addressing the Estimation Uncertainty*, *Biometrical Journal* 68(2) (2026), e70127, [doi:10.1002/bimj.70127](https://doi.org/10.1002/bimj.70127). Equation (1) prints the number. We read the passages on it.
* **James M. Lucas**, *Counted Data CUSUM's*, *Technometrics* 27(2) (1985), 129–144, [doi:10.1080/00401706.1985.10488030](https://doi.org/10.1080/00401706.1985.10488030). Cited through the paper above, not read.
* **A. Wald**, *Sequential Tests of Statistical Hypotheses*, *Annals of Mathematical Statistics* 16 (1945), 117–186, [doi:10.1214/aoms/1177731118](https://doi.org/10.1214/aoms/1177731118). Not read.

## A related problem in discrete time

**Alessandro Arlotto and Itai Gurvich**, *Uniformly Bounded Regret in the Multisecretary Problem*, *Stochastic Systems* 9(3) (2019), 231–260, [doi:10.1287/stsy.2018.0028](https://doi.org/10.1287/stsy.2018.0028). They derive a recursion for the optimal threshold, but work with fixed thresholds. In the passages we read and by keyword search we found no limiting slope for the optimal one.

## GitHub

Searches run on 23 December 2026: code and issue searches by paper number, title words, authors and topic found only Google DeepMind's formal-papers-2024 (its file for arXiv:2403.11443 states both conjectures as open) and an arXiv feed. The audit and the AI agent that built this page did not open GitHub themselves.

## Not opened, not searched

* **Not read:** Hodge's thesis, Zhao's thesis, Lucas (1985), Wald (1945). Older papers on revenue management were read as abstracts only, so a remark inside one of them could have been missed.
* **Not found:** Zhao and Zheng (2000), Brumelle and Walczak (2003).
* **Citing works:** Crossref counts one, which is off topic by its title. OpenAlex and Semantic Scholar could not be used (limits on queries).
* **Refused or missing pages:** D. Banerjee's site and one collection of AI proofs do not allow automated reading, and A. L. Erera's page was not found.
* **Not searched:** SSRN, publishers' sites, zbMATH, MathDB, Stack Exchange, OEIS, Zenodo itself (we used DataCite), and general web search.
* **Several fares:** no separate search was made for this extension.
