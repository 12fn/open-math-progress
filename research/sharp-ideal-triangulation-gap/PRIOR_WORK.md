# Prior work

Checked on 22 December 2026. The search had limits, listed at the end. Here $`d=c\,v_3-V`$, where $`c`$ is the least number of ideal tetrahedra.

## The gap for orientable manifolds

* **Volume bound.** $`c\,v_3\ge V`$ is due to Thurston. See equation (1.1) of [Jaco, Rubinstein, Spreer and Tillmann](https://arxiv.org/abs/1808.02836).
* **The case d = 0.** This is public. [Fominykh, Garoufalidis, Goerner, Tarkaev and Vesnin](https://arxiv.org/abs/1502.00383) ([journal version](https://doi.org/10.1080/10586458.2015.1114436)) study these tetrahedral manifolds, show that they have the largest volume for their complexity (Theorem 1.1), and list them. [Vesnin, Tarkaev and Fominykh](https://old.math.nsc.ru/~vesnin/papers/ves_tar_fom_Trudy_IMM_color.pdf) had already studied the largest volume at complexity ten in 2014. A [survey by Vesnin, Matveev and Fominykh](https://doi.org/10.1070/RM9829) covers the field up to 2018.
* **The manifold with the smallest positive d.** It is `o10_150682` in the complete ten-tetrahedron census of [Li](https://arxiv.org/abs/2512.02142) ([conference version](https://doi.org/10.4230/LIPIcs.SoCG.2026.73)), which has 150,730 orientable manifolds and 496,638 minimal triangulations. The census data give its volume, its complexity 10 and its only minimal triangulation, with the signature we use. We learned of it through SnapPy, which distributes the census.
* **What the censuses show.** We compared the volumes in the public tables numerically. This is our comparison, and its rounding errors are not certified:

| Tetrahedra | Manifolds | Smallest positive d | Source |
|---|---:|---|---|
| 2–9 | 61,911 | 0.091941295 (t12832) | [Burton](https://arxiv.org/abs/1405.2695) |
| 10 | 150,730 | 0.088166988 (o10_150682) | [Li](https://arxiv.org/abs/2512.02142) |
| 11 | 505,351 | 0.141146412 | [snappy_11_tets 2.0](https://pypi.org/project/snappy-11-tets/2.0/) |
| 12 | 1,686,304 | 0.089865590 | [snappy_12_tets 1.1](https://pypi.org/project/snappy-12-tets/1.1/) |

The last two were released on 20 December 2026. So up to twelve tetrahedra the smallest value could already be read off from public data. We found no earlier statement that covers all sizes.

* **Just above d = 0.** Fominykh calls a manifold *almost tetrahedral* if it has a triangulation with $`k`$ tetrahedra and $`(k-1)v_3<V<k\,v_3`$. Then $`c=k`$ follows at once from the volume bound. See the [slides of June 2025](https://nomc.math.tsu.ru/company/partners/Fominykh.pdf) (pp. 11–16), the [conference abstract by Nagibin](https://kmc.sfu-kras.ru/conf2025/files/sbornik_2025.pdf#page=109) (pp. 108–111, in Russian) and the [announcement of a seminar in September 2026](https://www.mi.sanu.ac.rs/novi_sajt/seminars/programs/seminar15.sep2026.php). So the step from triangulation and volume to complexity is theirs, for all our examples. Theorem 3 of the abstract glues a tetrahedral and an almost tetrahedral manifold along thrice-punctured spheres and shows that complexities add. Such a gluing keeps the value of $`d`$, so it gives infinite families with one and the same $`d`$. We found no statement there of a smallest or second smallest positive $`d`$. The [prior-work page of our earlier result](../ideal-triangulation-volume-gap/PRIOR_WORK.md) describes the sources of the local volume estimates and of the straightening argument.

## The extension: all manifolds, and the next orientable value

These are Theorems A and B of [extension.md](extension.md). A separate search was made for them on 22 December 2026. It looked for the values, the volumes, the signatures and the general statements.

* **The smallest positive d without orientability (0.0868450484739…).** We found no earlier claim of this value, of a gap for all sizes, or of the manifold with 17 tetrahedra.
  * [Fominykh, Garoufalidis, Goerner, Tarkaev and Vesnin](https://arxiv.org/abs/1502.00383) list the nonorientable tetrahedral manifolds with up to 21 tetrahedra, and the orientable ones with up to 25. These all have $`d=0`$.
  * [Burton](https://arxiv.org/abs/1405.2695) lists all cusped hyperbolic manifolds with up to nine tetrahedra, including the nonorientable ones. In the 14,045 nonorientable entries of [the data](https://people.smp.uq.edu.au/BenjaminBurton/code/hypcensus.zip), 36 have $`d=0`$ numerically, and the smallest positive $`d`$ is about 0.09011862, for m187. That is our numerical comparison. We found no census of all nonorientable manifolds that reaches 17 tetrahedra. Li's censuses are orientable.
  * Two recent works look similar but ask other questions. [Volume per cusp in hyperbolic three-manifolds](https://hexagonmath.org/2612.04376v1) (December 2026) looks for the least volume with a given number of cusps, and allows nonorientable manifolds. [Feng, Lin and Wu](https://arxiv.org/abs/2612.24869) (§9.3) also use the orientation double cover, for manifolds with geodesic boundary.
* **The next orientable value (0.0892245219296…).** We found no earlier claim of this value, of the three manifolds with 16 tetrahedra, or of their equal volumes. In the table above only the row for ten tetrahedra has a positive $`d`$ of at most 0.0893. The public orientable censuses stop at 12 tetrahedra, below the size needed here.

## The 23 knots

* **Upper bounds.** All 23 are public. [KnotInfo](https://knotinfo.org/descriptions/tetrahedral_census_name.html) lists each knot with a range from 10 to our value. SnapPy's tables contain a triangulation of that size for all but 12n_727, where the stored one has 18 tetrahedra and KnotInfo's bound is 17. We took the diagrams from the package [database_knotinfo 2026.12.16](https://pypi.org/project/database-knotinfo/2026.12.16/).
* **9_41 and 10_32.** The [census with twelve tetrahedra](https://github.com/Shakugannotorch/snappy_12_tets) of 20 December 2026 gives an independent route to 13. In that table the largest volume with $`d>0`$ is 12.0894336869, and the manifolds with $`d=0`$ have volume 12.1792992769. The complements of 9_41 and 10_32 have volumes 12.0989360259 and 12.0909368719, between the two, so they are not in the table. For 10_32 we also compared, for all rows, the first homology of the covers of degree two, three and four. No row matches the knot. Both conclusions use the claimed completeness of the table. If it is complete, the value 13 for these two knots follows from public data. We have not seen the author state it.
* **10_32 as a two-bridge knot.** The upper bound 13 also follows from Theorem 1.1 of [Ishikawa and Nemoto](https://arxiv.org/abs/1503.03599) ([journal version](https://doi.org/10.32917/hmj/1471024946)), with the continued fraction $`69/29=[2,2,1,1,1,3]`$. The knot is outside the family for which they prove the exact value.
* **12n_783.** The upper bound 19 is public. We found no earlier proof that 18 tetrahedra are not enough.
* **The other 20 knots.** We found no published lower bound that matches. Exact values for families of two-bridge links are known, from [Ishikawa and Nemoto](https://arxiv.org/abs/1503.03599) and [Morgan and Spreer](https://doi.org/10.2140/agt.2026.26.2315), but they do not settle these knots.

## Limits of the search

We searched arXiv, journal pages, author pages, Semantic Scholar, public code and data, and web search engines, in English and partly in Russian. OpenAlex refused our requests for citing papers, code search on GitHub was incomplete, and some sites could not be reached. Work that has been announced only in talks may be missing. Semantic Scholar's lists of citing papers were available for most of the main sources, but not for all, and many entries had no abstract. Some author pages were out of date or blocked. The searches for the extension had the same limits. A few of the numbers above come from comparing volumes in public tables with floating-point accuracy.
