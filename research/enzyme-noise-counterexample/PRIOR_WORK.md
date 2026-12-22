# What was already known?

**The four-state first-passage equations already contain counterexamples.** The two substitutions below are deductions from published equations. We found no explicit refutation of the 2014 conjecture in those papers. We claim only the explicit refutation, the fixed-reset construction with equal means and different variances, and the one-capture criterion, subject to the limits of the search.

## The statement tested

J. R. Moffitt and C. Bustamante, [*FEBS Journal* 281 (2014), 498–517](https://doi.org/10.1111/febs.12545), give Eq. 23 on p. 507, its reciprocal as Eq. 24 and the [quoted conjecture](README.md#the-conjecture) on p. 508 after Fig. 4. The [journal text](https://febs.onlinelibrary.wiley.com/doi/full/10.1111/febs.12545) distinguishes the conjecture from the linear case and the single free state in Eqs. 29–31. We checked the equations and pagination against a [copy of the printed pages](https://www.academia.edu/13811467/Extracting_signal_from_noise_kinetic_mechanisms_from_a_Michaelis_Menten_like_expression_for_enzymatic_fluctuations).

The related paper by J. R. Moffitt, Y. R. Chemla and C. Bustamante, [*PNAS* 107 (2010), 15739–15744](https://doi.org/10.1073/pnas.1006997107), discusses inverse randomness. It proves the formula for linear nearest-neighbour models and conjectures the same substrate dependence for any kinetic model with a Michaelis–Menten mean, so the conjecture goes back to 2010. See the [open article](https://pmc.ncbi.nlm.nih.gov/articles/PMC2936640/) and the [later page](../robust-michaelis-menten-networks/PRIOR_WORK.md).

## Four states, two choices of rates

Both [calculations](parallel.md) use switching rates $`1/2`$ each way, capture rates $`3x/2,x/2`$, no dissociation and no switching while bound. Both give $`\mathbb ET=1+1/x`$. Write $`F=(1+x)^2r`$.

* **S. C. Kou, B. J. Cherayil, W. Min, B. P. English and X. S. Xie**, [*J. Phys. Chem. B* 109 (2005), 19068–19081](https://doi.org/10.1021/jp051490q), [Eqs. 15–23 and condition (b)](https://math.pku.edu.cn/teachers/litj/notes/stoch_topics2015/JPCB_Kou_SingleMoleculeMM.pdf#page=5). For product rates $`1,1`$ the fast return weights are $`(3/4,1/4)`$. The marginal interval law gives $`F=1+x^2+2x/(3x+4)`$. Returning to the same conformer can correlate intervals. Drawing the weights independently after each release is an extra assumption. The free switching here stays finite, unlike the quasi-static limit of Fig. 6. See also [Du and Kou, §4, scenario 2](https://arxiv.org/pdf/1209.6210#page=14) on correlations.
* **A. Kumar, H. Maity and A. Dua**, [*J. Phys. Chem. B* 119 (2015), 8490–8500](https://doi.org/10.1021/acs.jpcb.5b03752), [preprint, p. 22, Eq. A1](https://arxiv.org/pdf/1501.06144#page=22). For product rates $`1,1/2`$ and their start in $`E_1`$, $`F=1+x^2+(4x^2+2x)/(3x+4)`$. We impose return to $`E_1`$ after either product to repeat this law independently. [Kumar, Adhikari and Dua, supplementary Eqs. 31–38](https://arxiv.org/pdf/2010.00758#page=15) allow general initial weights. Their ratio of quadratics for the rate allows cancellations.

The [five-state example](proof.md) uses a common capture rate. The time spent waiting for substrate changes the probabilities of the two routes, even though the average duration of each route is the same.

## Related results and limits

**Pooled releases.** [Jeong and coauthors (2017), Eq. 1](https://arxiv.org/pdf/1703.04710#page=3) also imply an example for two independent enzymes, each taking exponential steps of rates $`x,1`$. The stationary gap has mean $`(1+1/x)/2`$. Its survival is the product of the ordinary and residual survivals,

```math
 \frac{x e^{-t}-e^{-xt}}{x-1}\,
 \frac{x^2 e^{-t}-e^{-xt}}{x^2-1}.
```

Integrating this product against $`2t\,dt`$ gives the second moment and hence $`F=1+x^2+2x^2/(1+x)^2`$, by continuity at one. These are dependent intervals from pooled events.

**Scope of earlier formulas.** The review credits Jung, Yang and Sung for a general bound network with one free state. Related work includes Yang and coauthors, Chaudhury, Cao and Sinitsyn, and [Avila, Piephoff and Cao](https://arxiv.org/pdf/1312.4909#page=5). [Singh and coauthors (2025)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11926178/) separate binding and complex residence in their moment calculation. Independence between cycles does not imply this separation within a cycle. [Garai and Chowdhury](https://arxiv.org/pdf/1412.3196#page=2) derive corrections to the noise formula in a branched mechanism where the mean also changes.

The search also covered work on switching and dynamic disorder by Singh, Chaudhury and collaborators, Kundu and coauthors and Xie, on unbinding by Reuveni, Urbakh and Klafter, and on mean laws and network structure by Cao, Piephoff and coauthors, Wong and coauthors, and Nam and Gunawardena. Grima and coauthors study stochastic corrections to kinetics. Barato and Seifert give fluctuation bounds for product counts. Randomness above one, approximate agreement of a measured mean, and bounds on count fluctuations alone do not answer the question. The separate [Barato–Seifert counterexample](https://github.com/the-omega-institute/trureturing/pull/26073) concerns skewness and randomness.

The December 2026 search included citation indexes, preprints, deposits, author pages and public problem and proof repositories. Some checks reached only abstracts or excerpts. Citation lists were incomplete. Other implicit examples could have been missed. We make no priority claim for the [further results](further-results.md).
