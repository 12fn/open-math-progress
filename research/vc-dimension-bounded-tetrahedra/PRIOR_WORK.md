# Source and priority audit

Checked 20 December 2026 (Denver local date). I found no earlier public proof
of either 15 or 16 **for bounded tetrahedra with the positive class inside**.
Priority remains provisional. The searches below are evidence of what was
discoverable, not an exhaustive bibliographic guarantee.

## What the sources establish

* David P. Dobkin and Dimitrios Gunopulos, [*Concept Learning with Geometric
  Hypotheses*, COLT 1995, pp. 329–336](https://doi.org/10.1145/225298.225338).
  I checked the text of the [Princeton report TR-563-95](https://www.cs.princeton.edu/research/techreps/262)
  via its [PostScript source](https://www.cs.princeton.edu/techreports/1995/563.ps.gz).
  The discussion of Lemma 6 and Fig. 6 gives the 14–16 interval. They deserve
  credit for both the upper bound and the icosahedral construction with
  perturbations of four disjoint faces. The present construction also varies
  the four faces with the labels.
* Gábor Takács and Béla Pataki, [*Lower Bounds on the Vapnik-Chervonenkis
  Dimension of Convex Polytope Classifiers*](https://doi.org/10.1109/INES.2007.4283688),
  2007. I read Theorems 6–7 and their proofs in the
  [author-uploaded revised text](https://www.researchgate.net/publication/4266014_Lower_Bounds_on_the_Vapnik-Chervonenkis_Dimension_of_Convex_Polytope_Classifiers).
  Theorem 6 attributes the 14 to Dobkin and Gunopulos. At four cuts the
  15 from Theorem 7 is for MINMAX, allowing MAX as well as MIN. The extra
  center can be labeled using that choice. A point in the convex hull of
  all the others can never be excluded by a convex set keeping all the others.
  Even the class MIN of intersections of four halfspaces would require a
  boundedness argument to yield tetrahedra.
* [Andrey Kupavskii, *The VC-dimension of k-vertex d-polytopes*](https://arxiv.org/abs/2004.04841)
  concerns general estimates. The [2019 JMLR paper of Csikós, Kupavskii and
  Mustafa](https://jmlr.org/papers/volume20/18-719/18-719.pdf) discusses the
  three-dimensional halfspace bound and higher-dimensional asymptotics.
  A result for unions or intersections of halfspaces without the bounding
  requirement does not by itself imply the result here.
* Daniel Kalmanovich and Aryeh Kontorovich, [*The VC-dimension of vertex-bounded
  polytopes*](https://arxiv.org/abs/2612.18511), [§1 and end of §7](https://arxiv.org/pdf/2612.18511#page=25).
  I read the arXiv source for the definition, the scope of Theorem 1.1
  (dimension at least four) and the low-dimensional discussion. They credit
  the preceding authors and still report 14–16. The arXiv history returned
  only v1, submitted 11 December 2026. I also checked the history of
  2004.04841, which listed v1 and v2.
* The local shortlist (unpublished note) and novelty notes (unpublished note)
  supplied the target, the distinction between MIN and MINMAX, and the lead
  of a perturbed icosahedron with three extra points and an apparent 15-point
  probe. Those were the two files present in the supplied scout directory.
  I wrote a new search, obtained an independent candidate for 15, then found
  and certified 16 with four extra starting points. The results here rely on
  the final 16-point certificate alone.

## Citation search

I queried the Semantic Scholar citation lists again and screened returned
titles and available metadata. The following are the counts **returned by
that service**. They are search provenance and may change.

| Work | Records returned |
|---|---:|
| [Dobkin–Gunopulos](https://api.semanticscholar.org/graph/v1/paper/9e7c52733d3cac920f3a68388f9998d88b027b7a/citations?fields=title,year,abstract) | 27 |
| [Takács–Pataki](https://api.semanticscholar.org/graph/v1/paper/147e0045368ed28c863b9099c68d01144d67b70a/citations?fields=title,year,abstract) | 8 |
| [Kupavskii](https://api.semanticscholar.org/graph/v1/paper/arXiv:2004.04841/citations?fields=title,year,abstract) | 8 |
| [Csikós et al., JMLR](https://api.semanticscholar.org/graph/v1/paper/8d49cb7b687f89a9cce91a6505fdac2a42df997e/citations?fields=title,year,abstract) | 24 |
| [Kalmanovich–Kontorovich](https://api.semanticscholar.org/graph/v1/paper/arXiv:2612.18511/citations?fields=title,year,abstract) | 0 |

The 2026 paper appeared among the earlier works' citers. Nearby hits concerned
halfspace unions, Voronoi classification and other notions of VC dimension.
I did not obtain the full text of every citer, in particular the separate
Takács thesis through CiteSeerX. OpenAlex citation filters for W1979753916,
W1992096626 and W7251932151 returned HTTP 429. Citation lists can omit
new material, split versions and omit papers without indexed references.

## Other searches

* Web and paper searches used variants of “VC dimension tetrahedra 15 16”,
  “16 points shattered”, “3-simplices”, “V(3,4)”, “MIN(3,4)”,
  “icosahedron”, “bounded”, “2612.18511”, paper titles and authors.
  Site searches on [MathOverflow](https://mathoverflow.net/), Mathematics
  Stack Exchange and indexed repository pages produced no relevant resolution.
* Queried the [OEIS](https://oeis.org/search?fmt=json&q=VC%20dimension) JSON
  search for VC dimension, shattering, Vapnik Chervonenkis and initial
  numeric hits for 2,7,15 and 2,7,16. No relevant sequence was identified.
  Numeric hits alone are especially weak evidence in this problem.
* Queried [Left to Solve](https://lefttosolve.com/api/problems?q=VC%20dimension)
  for VC dimension, tetrahedra and the paper identifier. The returned
  VC topics included torus boxes, regular polygons and additive VC dimension.
  Searched [Is it solved?](https://isitsolved.com/) through indexed claims
  and its public sitemap listings, including journal slugs. A tetrahedron
  hit concerned a Turán problem.
* Searched the [armchair-mathematics arXiv sweep catalogue](https://github.com/incrediblecrab/armchair-mathematics/blob/main/results/arxiv-sweeps/all_conjectures.json)
  in memory, including VC and shattering variants and the paper identifier.
  The VC hits concerned other problems. Also screened the
  [published-preprints index](https://github.com/eli3360593302-hue/published-preprints/blob/main/catalogue/index.csv)
  and [solved-conjectures contents](https://github.com/1337isnot1337/solved-conjectures/blob/main/CONTENTS.md).
  These are checks of public lists, not global code searches.
* Checked the [AI Proof Watch sitemap](https://aiproofwatch.com/sitemap.xml),
  [trureTuring research](https://www.trureturing.org/research) and
  [conjectures](https://www.trureturing.org/conjectures), and
  [Palomar results](https://data.palomar-registry.org/api/v1/results?q=VC%20dimension).
  Used targeted searches for Emergent Mind, Zenodo, DataCite and MathDB.
  The direct MathDB page returned 403. Searches of dynamic pages,
  URL lists and indexed snippets have limited recall.
