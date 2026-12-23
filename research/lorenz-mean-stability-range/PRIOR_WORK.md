# Prior work and credit

Searches ended on 22 December 2026. The notation is that of [proof.md](proof.md). **We found no earlier statement of Theorem A or Theorem B in the sources we could check.** Both searches ended with the verdict "uncertain", since several likely sources could not be read (see the end). We do not claim to be first.

## What was already known

**The question, the method and the identities.** D. Goluskin, "Bounding averages rigorously using semidefinite programming: mean moments of the Lorenz system", *J. Nonlinear Sci.* 28(2) (2018), 621–651, [doi:10.1007/s00332-017-9421-2](https://doi.org/10.1007/s00332-017-9421-2), [arXiv:1610.05335](https://arxiv.org/abs/1610.05335).

* Section 3.3 says about the mean of $`x^2z`$ that a "sharp upper bound has not been proved". The conclusion speaks of a conjectured bound "in the Lorenz system at the standard parameters", which are $`\beta=8/3`$, $`\sigma=10`$, $`r=28`$. The paper proves it there up to the factor 1.0000003. Theorem A does not answer this conjecture, since $`10>8/3+1`$. Theorem B does not either, since $`28>r_H`$.
* Section 4.2.1 has a remark that may overlap with this page: "at some different values of $`\beta`$ and $`\sigma`$ we have found that quartic $`V`$ gives sharp bounds on" the mean of $`x^2z`$. The paper gives no values and no proof. Our auxiliary functions are quartic too. The question for all parameters at which $`C_\pm`$ are linearly stable is the one studied here.
* Table 5 in Appendix B contains the identity for the mean of $`x^2z`$ that starts our proof.

**Parts of Theorem A that are easy or known.**

* *$`\sigma\le1`$.* The bound follows from Goluskin's identity, Jensen's inequality and $`\langle z\rangle\le r-1`$. The last bound is due to W. V. R. Malkus (*Mém. Soc. R. Sci. Liège*, 1972), cited here after Goluskin.
* *$`\sigma\le\beta/2`$.* Every trajectory converges to a steady state. Our proof is elementary and probably known, but we could not find a published statement.
* *$`r<(\beta+1)(\beta+\sigma)/\sigma`$.* Every trajectory converges. J. P. Parker states this with reference to G. A. Leonov, N. V. Kuznetsov, N. A. Korzhemanova and D. V. Kusakin, "Lyapunov dimension formula for the global attractor of the Lorenz system", *Commun. Nonlinear Sci. Numer. Simul.* 41 (2016), 84–103, [doi:10.1016/j.cnsns.2016.04.032](https://doi.org/10.1016/j.cnsns.2016.04.032), [arXiv:1508.07498](https://arxiv.org/abs/1508.07498). Their Theorem 3 has further conditions on the parameters. The same range of small $`r`$ is therefore known in part of Theorem B.

**Why convergence cannot give Theorem A.** I. Ovsyannikov, J. D. M. Rademacher, R. Welter and B. Lu, "Time averages and periodic attractors at high Rayleigh number for Lorenz-like models", *J. Nonlinear Sci.* 33(5) (2023), article 73, [doi:10.1007/s00332-023-09933-x](https://doi.org/10.1007/s00332-023-09933-x), [arXiv:2302.14525](https://arxiv.org/abs/2302.14525). Let $`\lambda=(\sigma+1)/(\beta+2)`$. Their Proposition 2.3 gives an asymptotically stable symmetric periodic orbit for $`\lambda>2/3`$ and all large $`r`$. Now $`\lambda>2/3`$ means $`\sigma>(2\beta+1)/3`$, and $`\lambda\le1`$ means $`\sigma\le\beta+1`$, where the steady states are stable for every $`r`$. The paper itself speaks of a region of bistability. The same number $`(2\beta+1)/3`$ is the threshold for homoclinic orbits of the origin in X. Chen, "Lorenz Equations Part I: Existence and Nonexistence of Homoclinic Orbits", *SIAM J. Math. Anal.* 27(4) (1996), 1057–1069, [doi:10.1137/S0036141094264414](https://doi.org/10.1137/S0036141094264414). Of that paper we read only the abstract.

**The classical parameters.** For $`\sigma=10`$, $`\beta=8/3`$ the range $`r\le r_H\approx24.7368`$ is only a check here.

* Our [earlier page](../lorenz-mean-x2z/README.md) has $`r\le35.5`$.
* J. P. Parker, "The Lorenz system as a gradient-like system", *Nonlinearity* 37(9) (2024), 095022, [doi:10.1088/1361-6544/ad68bb](https://doi.org/10.1088/1361-6544/ad68bb), [arXiv:2401.10649](https://arxiv.org/abs/2401.10649), proves convergence of every trajectory for $`r\le12`$.
* Yue Ma announced an exact certificate for $`r=28`$ on 19 December 2026 ([PC-90417](https://openrsi.foundation/openrsi-physics/commons/p/PC-090417/)). The announcement concerns the standard parameters only, which are outside both theorems here. We have read the announcement, not the certificate.

**The ingredients.**

* The relation $`(x^2-2\sigma z)'=-2\sigma(x^2-\beta z)`$, on which $`\varphi`$ rests, is classical. H. Giacomini and S. Neukirch use it for general $`\beta`$ in "Integrals of motion and the shape of the attractor for the Lorenz model", [arXiv:chao-dyn/9702016](https://arxiv.org/abs/chao-dyn/9702016). We could not settle who used it first.
* E. Knobloch, "On the statistical dynamics of the Lorenz model", *J. Stat. Phys.* 20(6) (1979), 695–709, [doi:10.1007/bf01009519](https://doi.org/10.1007/bf01009519), is cited by Goluskin for $`\langle z^2\rangle\le(r-1)\langle z\rangle`$. For $`\sigma>1`$ Theorem A needs a bound in the other direction. We did not find that one stated, but it may be in papers we could not read.
* Given these facts, the restatement with $`\varphi`$ and the Hopf frequency is a few lines of algebra.

## Related work on other questions

* A. N. Souza and C. R. Doering, "Maximal transport in the Lorenz equations", *Phys. Lett. A* 379(6) (2015), 518–523, [doi:10.1016/j.physleta.2014.10.050](https://doi.org/10.1016/j.physleta.2014.10.050): the mean of $`xy`$, with control.
* I. Tobasco, D. Goluskin and C. R. Doering, "Optimal bounds and extremal trajectories for time averages in nonlinear dynamical systems", *Phys. Lett. A* 382 (2018), 382–386, [arXiv:1705.07096](https://arxiv.org/abs/1705.07096): the mean of $`z^4`$, and the theory of the method.
* Goluskin's Section 5.4 proves a sharp bound on the mean of $`z^3`$ in a region of $`(\beta,\sigma)`$.
* MingKai Su, aiXiv 2612.03474 (December 2026): $`r=28`$ only, with no bound on $`x^2z`$.

## Limits of the search

**Relevant sources we could not read:** Knobloch 1979; Lücke 1976; Malkus 1972; Foias and others 2001; Swinnerton-Dyer 2001; Leonov 1983 and 2018; Sanchez 2005; Sparrow's book; Pelino and Maimone; and R. Barrio and S. Serrano, "Bounds for the chaotic region in the Lorenz model", *Physica D* 238(16) (2009), 1615–1624, [doi:10.1016/j.physd.2009.04.019](https://doi.org/10.1016/j.physd.2009.04.019). The last one could enlarge the region where convergence is known. Results of Martini and others are known to us only through Parker's paper. An inequality like ours for $`\varphi`$ or for the mean of $`w^2`$ could be in Knobloch, Lücke or Swinnerton-Dyer.

**GitHub** was searched by topic, source and author on 23 December 2026. Nothing on other parameters turned up, but such a search does not see everything. **Places not checked:** MathOverflow and other Stack Exchange sites; general web search; Hugging Face; OEIS; zbMATH; Springer's search; the Zenodo search; the list of citing works in OpenAlex.

**What was searched:** citing works in Semantic Scholar by title, Crossref and DataCite by topic, recent arXiv lists, and the texts of the open papers named above.
