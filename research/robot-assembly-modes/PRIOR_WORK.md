# Prior work and credit

Checked 22 December 2026. **Each of the four groups of results overlaps with earlier work. We found no earlier proof, or claim of a proof, of any of them in full.** The search had gaps, listed at the end, and we do not claim to be first.

| Statement | Already public | Not found earlier |
|---|---|---|
| **Count and smallest polynomial** (Theorem 1) | The conjecture. The counts for $`n=3`$ to $`12`$, implied by public tables. A route from known theorems to separation by $`s`$, once the count is known | A proof of the count for every $`n`$ |
| **Real assembly modes** (Theorems 2 and 4) | All-real examples for $`n=3,4,5`$. Regions with 2, 4 and 6 modes for one orientation of a related triangular robot | All-real designs for every $`n`$. Every even number, along one varying leg |
| **Regular designs** (Theorem 3 and rigid platforms) | The rigid triangle with six modes per orientation. Work on a fourth leg | The hinged count $`2^{n+1}-2(n+1)`$, and the rigid regular counts 8 and 2. This part has the least overlap |
| **Product rule** | The condition on the graph, doubling for each added point, multiplication over pieces and over a rigid base, and the factor for cycles of length 3 to 12 | The factor for every cycle length, and one formula for all graphs |

## The source

* Tommaso Marchi, Giovanni Mottola, Josep M. Porta, Federico Thomas and Marco Carricato, *Position and Singularity Analysis of a Class of Planar Parallel Manipulators with a Reconfigurable End-Effector*, [*Machines* 9(1) (2021), 7](https://doi.org/10.3390/machines9010007). The conjecture is an unnumbered bullet in §3.2, p. 7. They computed the polynomial for $`n=3`$ to $`6`$ on several designs and found 252 solutions numerically for $`n=7`$. Tables 1 to 6 give all-real examples with 12, 28 and 60 modes for $`n=3,4,5`$, found by a genetic search. The conclusions, p. 14, list as future work a proof of minimality for all $`n`$, and all-real examples at least for $`n=6`$.
* The same authors, *Position Analysis of a Class of n-RRR Planar Parallel Robots*, [*Mechanisms and Machine Science* (2020), 353–361](https://doi.org/10.1007/978-3-030-55807-9_40). According to our prior-work audit, §3 already conjectures both the degree and its minimality.

## Theorem 1: what the public tables already give

A framework of points and bars in the plane is *minimally rigid* if it is rigid but loses this when any bar is removed. Its *realization number* is the number of complex ways to build it with generic lengths, up to moving the whole plane. Two public collections list these numbers for many graphs:

* Jose Capco, Matteo Gallet, Georg Grasegger, Christoph Koutschan, Niels Lubbes and Josef Schicho, [data set, Zenodo 1245517](https://zenodo.org/records/1245517) (2018), all such graphs with at most 12 vertices, based on their paper [*The Number of Realizations of a Laman Graph*, *SIAM Journal on Applied Algebra and Geometry* 2(1) (2018), 94–125](https://doi.org/10.1137/17M1118312).
* Georg Grasegger, [*Collection of complex realization numbers of minimally rigid graphs in the plane*, Zenodo 21488870](https://zenodo.org/records/21488870) (2026), selected larger graphs.

Join the $`n`$ pins of the robot by a rigid framework $`H`$, and call the whole framework $`G`$. The number of assembly modes is then the realization number of $`G`$ divided by that of $`H`$. This quotient rule is in Sean Dewar, Anthony Nixon and Ben Smith, [*The d-dimensional realisation number of a rigid graph*, arXiv:2602.20766](https://arxiv.org/abs/2602.20766), Theorem 1.2, Claim 3.5 and Corollary 5.2.

| $`n`$ | Record | $`G`$ | $`H`$ | Assembly modes |
|---:|---|---:|---:|---:|
| 3 | LamanGraphs6, position 4 | 24 | 2 | 12 |
| 4 | LamanGraphs8, position 380 | 112 | 4 | 28 |
| 5 | LamanGraphs10, position 100585 | 480 | 8 | 60 |
| 6 | LamanGraphs12, position 43595363 | 1984 | 16 | 124 |
| 7 | V14, line 526810 | 14112 | 56 | 252 |
| 8 | V16, line 2951470 | 69088 | 136 | 508 |
| 9 | V18, line 159135 | 350880 | 344 | 1020 |
| 10 | V20, line 644 | 1798720 | 880 | 2044 |
| 11 | V22, line 18 | 9362496 | 2288 | 4092 |
| 12 | V24, line 21 | 50601840 | 6180 | 8188 |

Positions and lines are counted from 1. The numbers for $`H`$ from $`n=7`$ on are in Table 8 of Georg Grasegger, Christoph Koutschan and Elias Tsigaridas, [*Lower Bounds on the Number of Realizations of Rigid Graphs*](https://doi.org/10.1080/10586458.2018.1437851), [arXiv:1710.08237](https://arxiv.org/abs/1710.08237). [check_catalogue.py](check_catalogue.py) repeats these lookups. It decodes each graph and does not recompute the published numbers. **Neither collection mentions the robot, and the last step, the division, is ours.**

Other overlaps:

* **$`n=3`$.** Bill Jackson and J. C. Owen, [*The number of equivalent realisations of a rigid graph*, arXiv:1204.1228](https://arxiv.org/abs/1204.1228), Lemma 8.8, give the 12 for the triangular prism. Goran Malić and Ileana Streinu, [*Computing Circuit Polynomials in the Algebraic Rigidity Matroid*, arXiv:2304.12435](https://arxiv.org/abs/2304.12435), §13.2, compute an irreducible polynomial of degree 12 in the added squared distance. It can be read as the smallest polynomial for $`s`$.
* **Separation by $`s`$.** Theorem 7.1 of Jackson and Owen characterizes frameworks that have only one realization. Add the bar $`C_2X_1`$ to the robot and join all pins. Together with the pinned criterion of Brigitte Servatius, Offer Shai and Walter Whiteley, [*Combinatorial Characterization of the Assur Graphs from Engineering*, arXiv:0801.2525](https://arxiv.org/abs/0801.2525), the theorem gives that $`s`$ determines the assembly mode for generic pins and lengths. So minimality follows once the count is known. This is a deduction made during our audit. We did not find it stated for the robot.

## Theorems 2 and 4: real assembly modes

* **All real, $`n=3,4,5`$:** Marchi et al., as above.
* **All real, $`n=3`$, much earlier:** Daniel Lazard and Jean-Pierre Merlet, [*The (true) Stewart platform has 12 configurations*](https://doi.org/10.1109/ROBOT.1994.350969) (1994), §4, and Ciprian Borcea and Ileana Streinu, [*The Number of Embeddings of Minimally Rigid Graphs*, *Discrete and Computational Geometry* 31(2) (2004), 287–303](https://doi.org/10.1007/s00454-003-2902-0), Lemma 5.3 of the [arXiv version](https://arxiv.org/abs/math/0207126). Their 24 embeddings of the prism are 12 for fixed pins.
* **A special case with four corners:** Ioannis Z. Emiris and Guillaume Moroz, [*The assembly modes of rigid 11-bar linkages*, arXiv:1010.6214](https://arxiv.org/abs/1010.6214), have 56 real embeddings, which are 28 with the ground triangle fixed. Two corners share a pin there.
* **A weaker bound for every $`n`$:** Theorem 6.9 of Jackson and Owen implies designs with at least $`2^n`$ real modes. This is again our deduction.
* **Several counts for one robot:** Philippe Wenger and Damien Chablat, [*Kinematic analysis of a class of analytic planar 3-RPR parallel manipulators*, arXiv:0909.0442](https://arxiv.org/abs/0909.0442), Fig. 3, show regions with 2, 4 and 6 modes for one orientation of the platform.
* **All-real results for other graphs:** Evangelos Bartzos, Ioannis Z. Emiris, Jan Legerský and Elias Tsigaridas, [*On the maximal number of real embeddings of minimally rigid graphs*](https://doi.org/10.1016/j.jsc.2019.10.015), *Journal of Symbolic Computation* 102 (2021), 189–208, and a [November 2026 deposit by Arifuddin](https://zenodo.org/records/24145786) on a graph with 880 realizations.

## Theorem 3 and rigid platforms

* **The hinged regular design.** We found no earlier count. Marchi et al., §5, describe a five-leg prototype with common lengths, but its pins need not form a regular pentagon.
* **The rigid triangle** is classical. Nicolás Rojas and Federico Thomas, [*The Forward Kinematics of 3-RPR Planar Robots: A Review and a Distance-Based Formulation*, *IEEE Transactions on Robotics* 27(1) (2011), 143–150](https://doi.org/10.1109/TRO.2010.2092251), derive degree six for one orientation. Marchi et al. count 12 with both.
* **Four legs on a rigid platform.** David Daney, Ioannis Z. Emiris, Yves Papegay, Elias Tsigaridas and Jean-Pierre Merlet, [*Calibration of parallel robots: on the Elimination of Pose–Dependent Parameters*](https://www-sop.inria.fr/coprin/PDF/eucomes2006.pdf) (2006), §2, study when the lengths are compatible. Robert Connelly, Tibor Jordán and Walter Whiteley, [*Generic global rigidity of body–bar frameworks*, *Journal of Combinatorial Theory, Series B* 103(6) (2013), 689–705](https://doi.org/10.1016/j.jctb.2013.09.002), Theorem 1, give uniqueness for two generic bodies joined by enough bars. A prescribed regular platform is not covered by it directly.

## The product rule

* **Which graphs work:** Servatius, Shai and Whiteley, Theorems 4, 6 and 7, give the criterion and the decomposition into pieces.
* **Doubling and the rigid base:** Dewar, Nixon and Smith, Lemma 4.1, Proposition 4.5 and Corollary 5.2.
* **Products:** Georg Grasegger, [*Explorations on the number of realizations of minimally rigid graphs*, arXiv:2502.04736](https://arxiv.org/abs/2502.04736), Lemma 3 and Theorem 4, and Jackson and Owen, Theorem 8.9.
* **The same building block:** João Pedro Gandarela, Thiago Rios, Stefan Menzel and André Freitas, [*Efficient Learning of Mechanism Designs and Compositionality*, arXiv:2610.40005](https://arxiv.org/abs/2610.40005), p. 33, use a cycle with one bar per vertex, alternating between two pins. They show that it is rigid and does not split into smaller parts. They do not count.

Together with the tables above, this already gives the product for all graphs whose cycles have lengths 3 to 12. New is the factor for every length, and with it the single formula.

## The extension to coincident pins

The [referee's extension](audit-opus/EXTENSION.md) was **not** covered by the audit behind this page, which dealt with one distinct pin per corner. We made a short separate search on 22 December 2026. It covered arXiv, Crossref and Zenodo by key terms, and a text search in five recent papers on realization numbers. We found no statement of the formula. Known cases are:

* **The example of Emiris and Moroz** above, with four corners and one neighbouring pair of equal pins. The formula gives their 28.
* **Small cases in the tables.** If the $`n`$ corners use $`q\ge2`$ different pins, the count follows in the same way from a graph with $`n+q`$ vertices. So all cases with $`n+q\le12`$ are implied by Zenodo 1245517.

Papers on *coincident-point rigidity*, such as [arXiv:2112.10480](https://arxiv.org/abs/2112.10480) and [arXiv:1607.02039](https://arxiv.org/abs/1607.02039), seem from their titles to ask when such frameworks are rigid, not how many realizations there are. We did not read them in full. Semantic Scholar refused these queries.

## Limits of the search

* The search covered arXiv, Crossref, OpenAlex, OpenCitations, Semantic Scholar, Zenodo, DataCite, MathOverflow, OEIS, GitHub, the authors' publication pages and several public collections of AI-produced mathematics.
* We identified 13 of the 15 papers that OpenAlex counts as citing the *Machines* paper. OpenAlex refused the list itself (HTTP 429). For most citing papers we saw only the abstract or the title.
* The page builder did not reread the 2020 conference paper. The statement about its §3 comes from the audit.
* The sequences $`2^{n+1}-4`$ and $`2^{n+1}-2(n+1)`$ are in the OEIS, shifted, as [A028399](https://oeis.org/A028399) and [A005803](https://oeis.org/A005803), without this interpretation.
* Work that is not indexed, very recent, or under other names would be missed.

## Checksums

The catalogue files are not included here. Download them from [record 1245517](https://zenodo.org/records/1245517) (CC BY-NC 4.0) and [record 21488870](https://zenodo.org/records/21488870) (CC BY 4.0). The files we used have these SHA-256 values.

| File | SHA-256 |
|---|---|
| LamanGraphs3-10.zip | `8c9efcc5aad3fe6e1e726ab048ee80359b9005f2482e4e2b22f586675973f3e7` |
| Realizations3-10.zip | `37f501f87007eda4a3227b439801a0225422a57a09e87afb7372131775d473c8` |
| LamanGraphs12.zip | `40eb8b054d14fdf2ab5b2332848fd679793c8602446f5ea4affd1b3f28b3225a` |
| Realizations12.zip | `c93d612f411be5be040743415cd2a7fea45f43f8010565eb2bc7cc403508e43e` |
| RealizationNumbersPlaneCollectionV14.zip | `b55bf84fea3c9ceb536c2a1770012cbdafcc4234c99aedc80edc614a01bede66` |
| RealizationNumbersPlaneCollectionV16.zip | `faecc95acb5df10a0a2e49c726c230dad7df60a55139b3317979f271b7b7e379` |
| RealizationNumbersPlaneCollectionV18.zip | `fd3f3344fe955f0012cc76a35057cc9bc8111f68954b31f03e91129803fa9180` |
| RealizationNumbersPlaneCollectionV20.zip | `b46204e5bf706d7d6db6317a9ca8dc437b7118751c710e6d2199eeff68aeb7be` |
| RealizationNumbersPlaneCollectionV22.zip | `ba415e5ca6347c624b03878964ac0c77f22fad587dcd0413025f496dc80caecf` |
| RealizationNumbersPlaneCollectionV24.zip | `a9749a3234311165cedd55f6981371bef85e26ce27b85436df972ab7c4b79a34` |
