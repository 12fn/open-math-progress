# Prior work

Checked on 22 December 2026. The search had limits, listed at the end.

## Credits

- **Volume bound.** $`c\ge V/v_3`$ is due to Thurston. See equation (1.1) of [Jaco, Rubinstein, Spreer and Tillmann](https://arxiv.org/abs/1808.02836).
- **Equality.** [Fominykh, Garoufalidis, Goerner, Tarkaev and Vesnin](https://arxiv.org/abs/1502.00383) study the tetrahedral manifolds, those with $`c\,v_3=V`$, and list the orientable ones with up to 25 tetrahedra.
- **Just above equality.** In [slides from 2025](https://nomc.math.tsu.ru/company/partners/Fominykh.pdf) (pp. 11–16 and 20–23), Fominykh calls a manifold with a geometric triangulation by $`k`$ tetrahedra almost tetrahedral if $`(k-1)v_3<V<k\,v_3`$. Then $`c=k`$. The slides count 5,942 orientable examples with at most nine tetrahedra. [A 2025 abstract by Nagibin](https://kmc.sfu-kras.ru/conf2025/files/sbornik_2025.pdf#page=109) treats the same class. A [Belgrade seminar in September 2026](https://www.mi.sanu.ac.rs/novi_sajt/seminars/programs/seminar15.sep2026.php) announced further results and infinite families of links. We could read only the abstract of that talk. We found no statement there of a smallest possible positive difference.
- **Five tetrahedra around an edge.** [Adams, Theorem 2.1](https://arxiv.org/abs/1511.02372) determines the ideal bipyramids of largest volume. For five different tetrahedra around an edge this gives volume at most about 4.98677, a loss of 5δ. This is a special case of our local estimate.
- **One tetrahedron with a given angle.** [Abrosimov and Ogarko, §2, Theorem 2](https://zenodo.org/records/25244572) (15 December 2026) use the same function, with its sharp maximum, derivatives and concavity. Our estimate for one tetrahedron follows from it. Their stability theorem concerns convex ideal polyhedra with a fixed face lattice, not triangulations of manifolds.
- **Stability of near-maximal simplices.** [Francaviglia, Frigerio and Martelli](https://arxiv.org/abs/1201.0660) (Proposition 2.14, Lemma 2.16, Theorem 0.5) prove that simplices of nearly maximal volume are nearly regular, without explicit constants. They deduce a strict estimate for stable complexity in dimension at least four.
- **Censuses.** [Burton](https://arxiv.org/abs/1405.2695) lists the cusped hyperbolic manifolds with up to nine tetrahedra. [Li](https://arxiv.org/abs/2512.02142) ([conference version](https://doi.org/10.4230/LIPIcs.SoCG.2026.73)) lists the orientable ones with ten.
- **Two-bridge links.** [Ishikawa and Nemoto](https://arxiv.org/abs/1503.03599) find exact complexities for an infinite family using volume. [Morgan and Spreer](https://arxiv.org/abs/2406.09629) prove lower bounds for two-bridge links in general and state a conjecture for the exact values.
- **Survey.** [Vesnin, Matveev and Fominykh](https://doi.org/10.1070/RM9829) treat volume bounds, tetrahedral manifolds and the two-bridge family (Theorems 4.18 and 4.19, §§4.4–4.5). We found no positive gap there.
- **Upper bounds and diagrams.** These come from [KnotInfo](https://knotinfo.org/descriptions/tetrahedral_census_name.html), in the package [database_knotinfo 2026.12.16](https://pypi.org/project/database-knotinfo/2026.12.16/). KnotInfo credits Marc Kegel for the census names.
- **Tools of the proof.** Straightening: [Francaviglia](https://arxiv.org/abs/math/0305275), see also [Costantino, Frigerio, Martelli and Petronio](https://arxiv.org/abs/math/0402339). Angle structures: Casson and Rivin, in the form given by [Futer and Guéritaud](https://arxiv.org/abs/1004.0440). Diagram triangulation: [Kim, Kim and Yoon](https://arxiv.org/abs/1612.02928). Knot complements: [Gordon and Luecke](https://doi.org/10.2307/1990979).

## The gap theorem

We found no earlier positive lower bound for $`c\,v_3-V`$ that holds for all non-equality cases, with or without an explicit constant.

The manifold behind the upper limit 0.088166988191 is not new. It is o10_150682 in Li's public ten-tetrahedron census. Rounding the volumes in that census already suggests this limit. We add an interval certificate for the one manifold.

Two recent papers of Feng, Lin and coauthors on the number of tetrahedra at an edge, [arXiv:2610.25217](https://arxiv.org/abs/2610.25217) and [arXiv:2612.24869](https://arxiv.org/abs/2612.24869), concern related but different questions.

## The 386 exact values

**Thurston cases (286).** KnotInfo's upper bounds already equal $`V/v_3`$ rounded up for 285 of them. The exception is 12n_683, where we lowered the upper bound.

**Known formulas.** Corollary 1.1 of Ishikawa and Nemoto already gives 9_31 = 12, 10_45 = 14 and 12a_499 = 18. Conjecture 1 of Morgan and Spreer also predicts 10_42 = 14, 11a_77 = 16 and 12a_497 = 18. The first two of these follow from Thurston's bound. The third uses the gap theorem. For 26 of the exact rows the general upper bound of Ishikawa and Nemoto has the same value as ours.

**Public triangulations.** Triangulations of the stated size were already public for 373 of the 386 knots, 276 of the Thurston cases and 97 of the gap cases. They are in the Hoste–Thistlethwaite and Christy tables shipped with SnapPy and Regina, a 2012 data file of [Burton, Coward and Tillmann](https://arxiv.org/abs/1212.1531) and the files of Li. A [data set by Guilloux](https://perso.imj-prg.fr/antonin-guilloux/famed-exploration-of-andersen-kashaev-volume-conjecture/) has 364 of them. These matches were found numerically.

**Sizes 11 and 12 (81 values).** Li has posted data for [11](https://github.com/Shakugannotorch/snappy_11_tets) and [12](https://github.com/Shakugannotorch/snappy_12_tets) tetrahedra. [Li's page](https://shana-y-li.github.io/research.html) describes the write-up for 11 as being drafted and the work on 12 as ongoing. Numerically, 37 of our exact values appear in the first and 44 in the second, 81 in all. If those lists are complete, they give these values without our theorem. Of the 81, these 11 use the gap theorem here:

- Size 11: 10_62, 10_150, 11a_310, 11a_339, 11n_18, 12n_168, 12n_249.
- Size 12: 10_156, 12n_107, 12n_446, 12n_838.

A complete list for 12 tetrahedra would also settle our 47 values equal to 13, by exclusion. Of these, 39 already follow from Thurston's bound.

**Open rows with upper bound 11 (67 rows).** All 67 appear in Li's list for 11 tetrahedra. Together with the ten-tetrahedron census they would be exactly 11. We leave them open because we use no census. There is also a [public comparison of KnotInfo with the ten-tetrahedron census](https://github.com/hmirin/knotinfo-10tetra-crosswalk), which identifies 96 knots.

## The 14 smaller triangulations

"Smaller" means smaller than the KnotInfo entry of 16 December 2026. Two were already public: the [2012 data file](https://people.smp.uq.edu.au/BenjaminBurton/code/knots-large.rga) of Burton, Coward and Tillmann (see §5.1 of [their paper](https://arxiv.org/abs/1212.1531)) contains 12a_309 with 21 tetrahedra and 12a_734 with 20. We found no earlier triangulation as small for the other 12. Such triangulations can often be found by running SnapPy or Regina for longer, so others may have them unpublished.

## Limits of the search

- The citation service OpenAlex refused further requests, and other citation lists were incomplete. Not all papers citing the works above were seen.
- Two data sets of Dunfield and coauthors on Harvard Dataverse ([FZIHMB](https://doi.org/10.7910/DVN/FZIHMB) and [BT1M8R](https://doi.org/10.7910/DVN/BT1M8R)) could not be downloaded. They may contain small triangulations of some of these knots.
- Code search on GitHub was limited, and talks without slides could not be checked.
- We did not verify the enumerations behind the censuses.
- The comparisons with other data sets are numerical. They are used here only to give credit.
