# Prior work and credit

**Priority is uncertain for both results.** The search through 22 December 2026 found neither an exact volume calculation for both sets nor a direct uniform map onto all of Sing’s triples under conditions I to III. Many ingredients were already known.

## The law, the tests and the cone

[Sing et al. (2009), §3.1](https://arxiv.org/pdf/0907.4991#page=3) gave the law. [Sing (2010)](https://arxiv.org/abs/0912.2274) fitted stellar models. After a [two-parameter construction](https://arxiv.org/abs/1308.0009), David M. Kipping published [*Efficient, uninformative sampling of limb-darkening coefficients for a three-parameter law*](https://doi.org/10.1093/mnras/stv2379), *MNRAS* **455**(2), 1680–1690 (2016), [arXiv:1509.03483v2](https://arxiv.org/abs/1509.03483).

* [Sections 2.6–2.8](https://arxiv.org/pdf/1509.03483v2#page=4) already locate the minimum and give both membership tests. Exact testing with uniform proposals already permits rejection sampling. [Sections 4.2–4.3](https://arxiv.org/pdf/1509.03483v2#page=7) give the simulation frequencies and counts. The volume estimate 13.199 is our conversion of those counts.
* [Equation (75) and §5.6](https://arxiv.org/pdf/1509.03483v2#page=9) already give a three-uniform map and inverse for a fitted cone. Kipping reports 97.3% validity and 94.4% coverage. The [referee’s simulation](audit-opus/ref_mc2.py) gives 97.4% and 94.1%. These are estimates for the cone. Eq. (28) is a separate region.
* In LDC3 v1.0 archived in [allesfitter 1.2.10](https://pypi.org/project/allesfitter/1.2.10/#files), the choice of criteria belongs to `criteriatest`. See also [Parviainen](https://arxiv.org/abs/1711.03329). In `forward`, bounding the sine and cosine combination gives $`c_4\ge 4.5008417723-\sqrt{36+17.1421356237^2}/4\approx-0.03962`$ up to rounding. The physical triple $`(1,-0.1,-0.25)`$ and a neighbourhood are missed. Both its limb intensity and minimum slope are 0.35. Conversely the cube input $`(\alpha_h,\alpha_r,\alpha_\theta)=(0.125,0.99,0.75)`$ gives $`c_3\approx0.263>0`$, which violates condition III. This comparison concerns the archive only.

## Nearby constructions

[Hippke, Agol & Heller, §3.6.3](https://arxiv.org/pdf/2612.22018#page=8) describe the Sing slice, quadratic factor and line integration for Gaussian probabilities. They impose positivity and monotonicity, omit III and mark the Sing case as unimplemented. Their hit-and-run coverage study concerns four parameters. [Price & Rogers, p. 2](https://arxiv.org/pdf/2612.04659#page=2) describe exact three-parameter sampling as impossible in passing. We found no proof or restriction on the transforms there. Allowing scalar inversion suffices here. Their construction uses a different four-parameter law.

[Cassese et al., §3.3.2](https://arxiv.org/pdf/2511.02067#page=8) use four gamma draws and Dirichlet weights for rejection-free coverage of globally concave cubic polynomials. Sing uses fractional powers and a limb curvature test. Cassese et al. cite work in preparation by S. Hattori et al. on higher orders. We found no public Sing result from that project. [Kipping, §§4.2–4.3](https://arxiv.org/pdf/2612.00155#page=14) also discusses hybrid laws.

[Kato & Kuriki, Prop. 3.3](https://arxiv.org/pdf/1108.1033#page=12) give positive polynomial coordinates, including the vertex-square form. Their volumes are spherical. [Manderson, ch. 2](https://api.research-repository.uwa.edu.au/ws/portalfiles/portal/32682241/THESIS_MASTER_OF_PHILOSOPHY_MANDERSON_Andrew_Anthony_2018.pdf#page=24) uses derivative constraints and auxiliary priors. [Wilson et al.](https://arxiv.org/abs/2006.00326) use monotone Bernstein regression. An earlier AI search for this project suggested splitting by the minimum, inverting a cumulative distribution and using Dirichlet weights.

## Applications and limits of the search

[Espinoza & Jordán](https://arxiv.org/abs/1601.05485), [Sandford & Kipping](https://arxiv.org/abs/1710.07293) and [Keers et al.](https://arxiv.org/abs/2410.18617) use existing coordinates. [Felix et al., Appendix D](https://arxiv.org/pdf/2504.13039#page=18) compare Sing fits and discuss bias. Other close topics include [quadratic priors](https://arxiv.org/abs/2409.03812), [power-2](https://arxiv.org/abs/1909.00067), [JKTEBOP](https://arxiv.org/abs/2301.02531), [precision](https://arxiv.org/abs/2510.00124), [light curves](https://arxiv.org/abs/1908.03222), [TransitFit](https://arxiv.org/abs/2103.12139) and [Kepler-167 e](https://arxiv.org/abs/2511.15317).

The search also covered profile and stellar comparisons by [Morello et al.](https://arxiv.org/abs/1704.08232), [Kostogryz et al.](https://arxiv.org/abs/2206.06641), [Alderson et al.](https://arxiv.org/abs/2211.10488) and [Patel & Espinoza](https://arxiv.org/abs/2203.05661). [Hippke et al.](https://arxiv.org/abs/2612.20264) give a series for transit flux.

The prior-work audit covered citations, arXiv, software releases, deposits and public claims indexes. Two OpenAlex citations (2021 and 2026) remained unidentified. **Not checked on GitHub** were current LDC3 code, history, forks, issues and pull requests, upstream packages, code searches, claims repositories and their issue and review threads. No priority claim follows from this search.
