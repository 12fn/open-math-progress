# Prior work and credit

This is a short version of searches made by AI agents on 22 December 2026. No human expert has checked it. We do not claim to be first.

## What was already known

**Goluskin (2018)**, [*Bounding averages rigorously using semidefinite programming: mean moments of the Lorenz system*](https://doi.org/10.1007/s00332-017-9421-2), *J. Nonlinear Sci.* 28(2), 621–651, [arXiv:1610.05335](https://arxiv.org/abs/1610.05335), is the source of the question and of most tools.

* The conclusion speaks of "the conjectured bound x²z ≤ β(r − 1)² in the Lorenz system at the standard parameters". (A bar over x²z, for the time mean, is lost in this plain-text quotation.)
* At $`r=28`$ the paper proves the bound up to a factor of 1.0000003.
* Section 4.2.1 says: "at some different values of β and σ we have found that quartic V gives sharp bounds on x²z". The values are not given.
* **The identity** $`\mathrm{mean}(x^2z)=\beta(1+\sigma)(r-1)\,\mathrm{mean}(z)-\beta\sigma\,\mathrm{mean}(z^2)`$ is in Appendix B, in the text just below Table 5 (arXiv version 3). An earlier draft of our proof did not credit it. It is our identity (I).
* Section 4.3 explains that the sum of squares vanishes on every trajectory that attains a sharp bound. Our Theorem 3 uses this idea.

**Yue Ma (2026)**, problem [PC-90417](https://openrsi.foundation/openrsi-physics/commons/p/PC-090417/) in Physics Commons, 19 December 2026, claimed the sharp bound at $`\sigma=10`$, $`\beta=8/3`$, $`r=28`$ first. The page says that there is an exact certificate proving the bound. When we looked, the page still listed the problem as provisionally open, and named no other $`r`$. We have not read the certificate, and we do not know whether later versions treat other $`r`$.

**Parker (2024)**, [*The Lorenz system as a gradient-like system*](https://doi.org/10.1088/1361-6544/ad68bb), *Nonlinearity* 37(9), 095022, [arXiv:2401.10649](https://arxiv.org/abs/2401.10649), proves for $`0\le r\le12`$ at $`\sigma=10`$, $`\beta=8/3`$ that every trajectory tends to a steady state. The bound on $`x^2z`$ follows there. Parker does not state it.

**Ovsyannikov, Rademacher, Welter and Lu (2023)**, [*Time averages and periodic attractors at high Rayleigh number for Lorenz-like models*](https://doi.org/10.1007/s00332-023-09933-x), *J. Nonlinear Sci.* 33(5), article 73, [arXiv:2302.14525](https://arxiv.org/abs/2302.14525).

* Proposition 2.3 gives a stable symmetric periodic orbit for all large $`r`$. Equation (40) gives the leading averages of $`z`$ and $`z^2`$ on it.
* Put into Goluskin's identity, they show that the bound fails for all sufficiently large $`r`$, at the classical values and for every $`\sigma`$ above our $`\sigma^*(\beta)`$. **So this failure is a consequence of known results.** The paper itself discusses $`z^3`$, not $`x^2z`$.
* They credit the equation for the modulus, (24), to Sparrow and Swinnerton-Dyer. See Appendix K of C. Sparrow, [*The Lorenz Equations: Bifurcations, Chaos, and Strange Attractors*](https://doi.org/10.1007/978-1-4612-5767-7), Springer, 1982.

**The bound $`\mathrm{mean}(z)\le r-1`$:** W. V. R. Malkus, *Non-periodic convection at high and low Prandtl number*, *Mém. Soc. R. Sci. Liège*, Collect. IV, 6 (1972), 125–128 (cited after Goluskin, not read by us). See also A. N. Souza and C. R. Doering, [*Maximal transport in the Lorenz equations*](https://doi.org/10.1016/j.physleta.2014.10.050), *Phys. Lett. A* 379(6) (2015), 518–523. For the average of $`z^2`$ see E. Knobloch, [*On the statistical dynamics of the Lorenz model*](https://doi.org/10.1007/bf01009519), *J. Stat. Phys.* 20 (1979), 695–709. With Goluskin's identity, the bound on $`\mathrm{mean}(z)`$ gives our Remark 1 ($`\sigma\le1`$) in a few lines.

## What seems to be new

* The sharp bound for $`12<r\le35.5`$, apart from $`r=28`$, at the classical $`\sigma`$ and $`\beta`$, and the Lean proof.
* The description of when the maximum is attained. At $`r=28`$ it may already follow from Yue Ma's certificate.
* The explicit threshold $`1028682470881/28682470881`$ and the failure for every larger $`r`$ at once.
* The formula (6.1), the definition of $`\sigma^*(\beta)`$, and the argument that it is a unique root.
* That every certificate of this kind degenerates at $`r_H`$ (Section 4 of the proof).

"New" means only that the search below found nothing.

## Read later

MingKai Su, aiXiv 2612.03474 (December 2026), was not available when this page was written. An AI session has since read version 2. It treats $`r=28`$ only and has no bound on the mean of $`x^2z`$.

## Limits of the search

Looked at: arXiv, the papers that cite Goluskin and Ovsyannikov et al. in OpenCitations (titles only), Zenodo, DataCite, zbMATH Open, Crossref, Physics Commons, and several sites that collect AI-written mathematics.

**GitHub** was searched only with a few short queries (22 and 23 December 2026). They found no repository of Yue Ma's, only the Physics Commons page itself, and nothing on $`x^2z`$ at other values of $`r`$. A folder by the user H-Freax ([PC-90415](https://github.com/H-Freax/physics-commons-submissions)) treats nine other averages at $`r=28`$.

**Not checked:** General web search. Semantic Scholar. OpenAlex refused the query. MathOverflow and Mathematics Stack Exchange. The papers of Malkus and Knobloch and the original work of Swinnerton-Dyer were not read directly.
