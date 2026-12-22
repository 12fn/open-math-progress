# What was already known?

**Scope of the result.** The proof extends two sufficient conditions in D. L. Pires and M. Broom, [*More can be better: An analysis of single-mutant fixation probability functions under 2 × 2 games*](https://doi.org/10.1098/rspa.2022.0577), *Proc. R. Soc. A* **478** (2267), 20220577 (2022). References below use [arXiv v3](https://arxiv.org/abs/2207.07716), 29 November 2022. The question comes from [§3.1.1](https://arxiv.org/pdf/2207.07716#page=11). The authors report numerical tests of strict orders there. The version allowing ties is our formulation.

## Where the two sufficient conditions end

Use the authors' [model and fixation formula](https://arxiv.org/pdf/2207.07716#page=3). Apply the tests to **effective** entries $`u\mapsto1-w+wu`$. This preserves the fitnesses, and matters when comparing products.

| Journal | Preprint | Sufficient conditions for strict decline |
|---|---|---|
| 3.1 | [Theorem 1](https://arxiv.org/pdf/2207.07716#page=7) | $`b<a,\ c\le d`$ or $`b\ge a,\ bc\le ad`$ |
| 3.2 | [Theorem 2](https://arxiv.org/pdf/2207.07716#page=9) | $`c\ge d\ge b\ge a`$ or $`c<d,\ bc\ge ad,\ c+d\ge2b`$ |

Under $`a\le c,\ b\le d`$, if $`a>b`$ then Theorem 2 cannot apply and Theorem 1 leaves exactly $`c>d`$. If $`a\le b`$, failing Theorem 1 requires $`bc>ad`$. Then failing Theorem 2 requires both $`c<d`$ and $`c+d<2b`$. This gives the [full split including ties](README.md#what-the-published-theorems-cover).

The authors already discuss [eventual decline](https://arxiv.org/pdf/2207.07716#page=10) for $`d>b>c>a`$. In the remaining part, (21) works from $`N\ge(d-c)/(d-b)`$. Their [equations (26)–(30)](https://arxiv.org/pdf/2207.07716#page=13) also imply $`\rho_3<\rho_2`$ everywhere under dominance. The [main page](README.md) gives the small-size calculation. [Pires's thesis](https://openaccess.city.ac.uk/id/eprint/34779/1/Pires%20thesis%202024%20PDF-A.pdf#page=52) (2024, p. 33) retains the distinction between proofs and tests. So do the [paper deposit](https://zenodo.org/records/7391102) and [ISDG](https://zenodo.org/records/7600533) and [MMEE](https://zenodo.org/records/7600519) slides.

**Closest later calculation.** J. Mohamadichamgavi and M. Broom, [*Proc. R. Soc. A* **480** (2300), 20240195 (2024)](https://doi.org/10.1098/rspa.2024.0195), [§5.1.3, Figure 9](https://arxiv.org/pdf/2403.09864#page=14), compute cooperator fixation in particular Prisoner's Dilemmas at several sizes, including zero delay. This samples $`c>a>d>b`$. Other citing work concerns [mobile populations](https://doi.org/10.1371/journal.pone.0289366), [networks of communities](https://arxiv.org/abs/2404.03718), multiplayer mixing and [incentive costs under Fermi updating](https://arxiv.org/abs/2506.02968).

## What varies in the comparison?

- [Taylor et al. (2004)](https://doi.org/10.1016/j.bulm.2004.03.004) compare fixation with neutrality. [Antal and Scheuring (2006)](https://doi.org/10.1007/s11538-006-9061-4) obtain large-size behavior, including exponentially small fixation under strict disadvantage.
- Chalub and Souza study [changing the mutant count at fixed size](https://arxiv.org/abs/1602.00478) and [large-population approximations](https://arxiv.org/abs/1408.6501). [De Souza, Ferreira and Neves (2019)](https://doi.org/10.1007/s00285-018-1300-4), [Proposition 1 and Theorem 6](https://arxiv.org/pdf/1805.00117), address curve shapes and limits at fixed initial fraction. [Sample and Allen](https://arxiv.org/abs/1610.07081) compare orders of limits. Here we fix the **number** of mutants and add one resident.
- [Traulsen, Nowak and Pacheco (2006)](https://doi.org/10.1103/PhysRevE.74.011909), [equations (5)–(6)](https://arxiv.org/pdf/q-bio/0609020#page=2), already give the Fermi ratio and arbitrary-count fixation formula using accumulated payoffs. Divide the payoff difference by $`N-1`$ for our convention. [Wu, Bauer, Galla and Traulsen (2015)](https://doi.org/10.1088/1367-2630/17/2/023043) study the equivalence with exponential fitness. The [extension](fixed-counts.md) compares adjacent population sizes at fixed intensity on mean payoffs.
- Both failures on dropping an inequality follow already from [Pires and Broom's Theorem 3](https://arxiv.org/pdf/2207.07716#page=13). Fix $`c>d`$ and make either $`a`$ or $`b`$ sufficiently large, keeping the other inequality. Theorem 1 also gives decline outside dominance. The referee provides exact examples, one using the authors' Figure 1 matrix.
- [ATLAS #28047](https://github.com/facebookresearch/atlas-lean/pull/28047) formalized the product formula. [#51308](https://github.com/facebookresearch/atlas-lean/pull/51308) links it. [#19775](https://github.com/facebookresearch/atlas-lean/pull/19775), described in [issue #19843](https://github.com/facebookresearch/atlas-lean/issues/19843), concerns asymptotic limits. [#18613](https://github.com/facebookresearch/atlas-lean/pull/18613) and [#57410](https://github.com/facebookresearch/atlas-lean/pull/57410) concern constant-fitness fixation times. The [Lean file here](lean/Dominated.lean) derives the formula from the first-step equations and proves the comparison.

## Search limits

The 22 December 2026 review covered paper versions, author lists, citations, deposits, public problem boards, code indexes, OEIS and MathOverflow. The extension search also used web and arXiv searches for dominance, increasing or decreasing fixation, fixed mutant counts, population size, exponential fitness, Fermi comparison, death–birth updating and counterexamples. We found no earlier statement covering the remaining games or the full fixed-count comparisons. Some sources were visible only as abstracts. Rate limits affected OpenAlex and some DOI lookups, and some databases or full texts required sign-in or browser verification. This search cannot establish priority.
