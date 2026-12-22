# Earlier work and credits

Checked on 22 December 2026. This page says what was known, what we use, and where the search had gaps. We found no earlier determination of the 22 crosscap numbers. That is a statement about our search and not a claim of priority.

## The knots and their known bounds

- **KnotInfo**, by Charles Livingston and Allison H. Moore, is the source of the diagrams, the ranges, the known values and the genera. We used the release 2026.12.16 of the Python package [database_knotinfo](https://pypi.org/project/database-knotinfo/2026.12.16/) by Sebastian Oehms. KnotInfo also lists the maximal cusp volume $`V`$ and the meridian length $`|m|`$. The number $`2V/|m|`$ is a numerical value of our height, and it already points to the same 22 knots and 572 ranges.
- **All 22 upper bounds are old.** Benjamin Burton and Melih Ozlen, [*Computing the crosscap number of a knot using integer programming and normal surfaces*](https://arxiv.org/abs/1107.2382), improved 13 of them. They went from 4 to 3 for 12n_113, from 5 to 4 for 12n_140, 201, 206, 227, 266, 771, 781, 819 and 883, and from 6 to 4 for 12n_364, 365 and 766. For the other nine we found the bound 4 in KnotInfo.
- Benjamin Burton, [arXiv:1111.7055](https://arxiv.org/abs/1111.7055), and William Jaco, Hyam Rubinstein, Jonathan Spreer and Stephan Tillmann, [arXiv:2108.07599](https://arxiv.org/abs/2108.07599), computed further exact values with normal surfaces. None of the 22 knots is in their tables.
- **Seong-Jin Lee**, [arXiv:2611.04243](https://arxiv.org/abs/2611.04243), Proposition 3.1(a) and Table 3, shows that the nonorientable four-genus of 12n_888 and 12n_626 is 3. Pushing a surface into the four-ball keeps its first Betti number, so the crosscap number is at least 3. Hence our bound 3 for 12n_888 was already implied. For 12n_626 the bound 3 was implied, and ours is 4. At most 571 of our 572 improved bounds can be new.

## The geometry

- **The length bound.** Ian Agol, [*Bounds on exceptional Dehn filling*](https://arxiv.org/abs/math/9906183), Theorem 5.1, and Marc Lackenby, [*Word hyperbolic Dehn surgery*](https://arxiv.org/abs/math/9808120), Lemma 3.3, bound the boundary length of an essential surface by $`6|\chi|`$. The constant comes from Böröczky's packing bound. Stephan Burton and Efstratia Kalfagianni, [*Geometric estimates from spanning surfaces*](https://arxiv.org/abs/1608.05035), Theorem 2.4, state it for hyperbolic knot complements and credit both. Their Section 2 also compares the cusp area with the lengths of the meridian and a transverse curve. The height inequality for essential spanning surfaces is implicit there.
- **Kazuhiro Ichihara**, [arXiv:2507.09986](https://arxiv.org/abs/2507.09986), Lemmas 2.1 and 2.3, states the area formula and the length bound side by side. Together they give the height inequality at once for an essential spanning surface.
- **What we add** is the reduction from an arbitrary spanning surface to an essential mapped surface, which uses only standard surgery arguments, and the certified computation. We did not find this used before for the crosscap numbers in KnotInfo.
- Colin Adams, A. Colestock, J. Fowler, W. Gillam and E. Katerman, [*Cusp size bounds from singular surfaces in hyperbolic 3-manifolds*](https://kisonecat.com/research/cusp-size-bounds.pdf), Example 3 and Theorem 4.1, bound the longitude length by the genus and apply checkerboard surfaces to alternating knots.
- Alex Davies, András Juhász, Marc Lackenby and Nenad Tomasev, [*The signature and cusp geometry of hyperbolic knots*](https://arxiv.org/abs/2111.15323), give a lower bound for the genus from cusp geometry, and an upper bound for a version of the crosscap number.
- Noboru Ito and Yusuke Takimura relate crosscap numbers to volume ([DOI 10.1142/S0129167X20501116](https://doi.org/10.1142/S0129167X20501116), Corollaries 6 and 7) and to knot projections ([arXiv:2008.11061](https://arxiv.org/abs/2008.11061)).
- Verified computation of cusp areas was studied before, for example in [arXiv:2512.16181](https://arxiv.org/abs/2512.16181).

## Alternating knots

- Colin Adams and Thomas Kindred, [arXiv:1205.5520](https://arxiv.org/abs/1205.5520), showed that state surfaces determine the crosscap number of an alternating knot. We use the form in Kindred, [arXiv:1905.11367](https://arxiv.org/abs/1905.11367), Corollary 2.4.
- **The 13-crossing table is not ours.** Isaias Bahena, Thomas Kindred and Jason Parsley, [arXiv:2512.09887](https://arxiv.org/abs/2512.09887), computed crosscap numbers of alternating knots through 19 crossings. Their [data of 27 February 2026](https://github.com/IsaiasBahena/minimal-genus-state-surfaces/commit/bb2ba159ba45276af12c03c5dda553beedf66386) contain all 4,878 alternating 13-crossing knots, including the correct value 1 for 13a_4878, which an [older list](https://thomaskindred.com/knot-data) gives as 2 under the name 13_0. We recomputed these values only to test our inequality.
- Other bounds for crosscap numbers are due to Efstratia Kalfagianni and Christine Lee ([arXiv:1408.4493](https://arxiv.org/abs/1408.4493)), Ito and Yamada ([arXiv:2303.09996](https://arxiv.org/abs/2303.09996)), McConkey ([arXiv:2308.09159](https://arxiv.org/abs/2308.09159)) and Jabuka ([arXiv:2012.14801](https://arxiv.org/abs/2012.14801)). We found none of the 22 values there.

## Software

[SnapPy](https://snappy.computop.org/) and its census of link exteriors, Spherogram, [Regina](https://regina-normal.github.io/), [FLINT/Arb](https://flintlib.org/) through python-flint, [HiGHS](https://highs.dev/) (for the search only) and [Lean](https://lean-lang.org/).

## How we searched, and what we could not see

An AI system searched the web for each of the 22 knot names in several spellings, together with words for crosscap number, nonorientable genus and spanning surface. It read the tables of the papers above, the history of KnotInfo, recent arXiv listings, citing papers through Semantic Scholar, OpenCitations and zbMATH, and public repositories and collections of claimed solutions.

There were gaps:

- OpenAlex citation queries and the global search on GitHub refused requests (HTTP status 429).
- MathOverflow showed a CAPTCHA and OEIS refused some requests, so these were searched only in part.
- Some abstracts were missing, and some author pages were offline or needed a login. One paper of Ito and Takimura on lower bounds ([DOI 10.1142/S0218216519500925](https://doi.org/10.1142/S0218216519500925)) was seen only as an abstract.
- Some dated queries at Zenodo and DataCite timed out.

If you know an earlier source for any of these values, we would like to correct this page.
