# Prior work and credit

This is a short version of searches made by AI agents on 22 December 2026. No human expert has checked it. **We found no earlier proof or solution, but we do not claim to be first.**

## What was already known

**Olson, Goluskin, Schultz and Doering**, [Heat transport bounds for a truncated model of Rayleigh–Bénard convection via polynomial optimization](https://doi.org/10.1016/j.physd.2020.132748), *Physica D* 415, 132748 (published in 2020 online, issue dated January 2021), [arXiv:2004.07204v2](https://arxiv.org/abs/2004.07204v2), are the source of the question and of most of what is used here. Equation numbers are those of arXiv v2.

* The model (10), the method, the general quadratic $`V`$ in (40) with the relations (41), and the four blocks (45).
* The thresholds $`k'`$ and $`R'`$ in (39), and the bounds in all four regimes in (38).
* For $`L_1<R\le R'`$: the sharp bound (46), and that no quadratic $`V`$ proves it beyond $`R'`$.
* For $`k\le k'`$, $`R>R'`$: the bound (49), and that numerically optimal quadratic $`V`$ agree with it "precisely" (p. 24–25). The caption of Figure 10 already calls the bound optimal. What we add is a proof.
* For $`k>k'`$, $`R>R'`$: the bound (D.1) and the remark that it is not optimal, the family (D.4), the reduced problem (D.5)–(D.7), and its numerical agreement with the full problem. On p. 21 they write that they "were unable to derive an analytical expression". Appendix D says more exactly that they had none "that is simple enough to be useful", so they may have had a complicated one.
* That the bounds do not depend on the Prandtl number: the paper stresses this and writes the best quadratic bound as a function of $`k`$ and $`R`$ only.
* The limit 5 of the quadratic bounds for large $`R`$ (section 7.4).

**Souza and Doering**, [Transport bounds for a truncated model of Rayleigh–Bénard convection](https://doi.org/10.1016/j.physd.2015.05.009), *Physica D* 308 (2015), 26–33, first proved (D.1), and the bound (46) for $`R\le\sqrt{L_1L_2}`$. We rely on the description in the 2020 paper and did not read this one.

**The model** goes back to [Howard and Krishnamurti (1986)](https://doi.org/10.1017/s0022112086000940) (six modes). [Hermiz, Guzdar and Finn (1995)](https://doi.org/10.1103/physreve.51.325) and [Thiffeault and Horton (1996)](https://doi.org/10.1063/1.868956) each added one mode.

**The method** of bounding time averages with sums of squares is reviewed by [Chernyshenko, Goulart, Huang and Papachristodoulou (2014)](https://doi.org/10.1098/rsta.2013.0350). [Tobasco, Goluskin and Doering (2018)](https://doi.org/10.1016/j.physleta.2017.12.023) proved that it is sharp when auxiliary functions of every kind are allowed. The link between quadratic auxiliary functions and the older background method is due to [Chernyshenko](https://arxiv.org/abs/1704.02475).

## What seems to be new

The proof that the reduced problem gives the true optimum among quadratic $`V`$, its solution through one root of a quartic, the proof that (49) is optimal, and the statements in [section 8](proof.md#8-consequences) of the proof that are not credited there.

## Related work on other questions

* Olson and Doering, [Heat transport in a hierarchy of reduced-order convection models](https://arxiv.org/abs/2203.02067) (2022), return to HK8 and study larger models. We found nothing there on this question.
* Olson's dissertation (University of Michigan), Appendix C, repeats the remark that the reduction agrees with the full problem numerically. The [repository](https://deepblue.lib.umich.edu/bitstream/handle/2027.42/162943/mlolson_1.pdf?sequence=1) refused automated access, so only text indexed by a search engine was seen. **It is the most likely place for an earlier solution that we have missed.**
* Welter, [Rotating Rayleigh–Bénard Convection: Attractors, Bifurcations, and Heat Transport via a Galerkin Hierarchy](https://doi.org/10.1137/24M1641245), *SIAM Journal on Applied Dynamical Systems* 24 (2025), 1851–1890, [arXiv:2402.14724](https://arxiv.org/abs/2402.14724), adds rotation and changes the hierarchy of models.
* Two claims from December 2026 concern other systems: [internally heated convection](https://zenodo.org/records/25349615) and [convection at infinite Prandtl number with stress-free boundaries](https://hexagonmath.org/2612.05155). We did not check them.

## Limits of the search

Looked at: the arXiv history of the paper, the papers citing it in Semantic Scholar (14) and OpenCitations (13), arXiv, Zenodo, DataCite, OEIS, and several sites that collect AI-written mathematics.

**Not checked, or only in part:**

* GitHub: only two short code searches (the model's name, and the authors' names with the topic), which found nothing related.
* MathOverflow and the other Stack Exchange sites, which limited our access.
* OpenAlex lists 19 citing papers. We saw 16 different ones in other indexes, nine of them in full text.
* No fresh general web search was made in the last round. The earlier search did include one.
* Olson's dissertation, see above.
* The journal version of the 2020 paper. We read arXiv v2.
* The [remark on symmetry](proof.md#9-remark-what-symmetry-does-and-does-not-remove) had no search of its own.

Very recent work, unindexed work and work in other vocabularies can have been missed.
