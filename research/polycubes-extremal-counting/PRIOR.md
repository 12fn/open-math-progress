# Prior-work check on 19 December 2026

## Decisive match

**The first problem in Kurz §II.11 was already answered.** The important hit came from the [OpenAlex citation list for the monograph](https://api.openalex.org/works?filter=cites:W7251703814). It led to Pragyaan Gaur, [*Discrete Geometry: Convex Hull Extremal Problems*](https://doi.org/10.5281/zenodo.25339314), a collection released December 17. I read the relevant manuscripts from the [catalogue at the archived revision](https://github.com/pragyaangaur/discrete-geometry/blob/0c83dae395c22f03e85eedb2fbdf314782a9fcfd/PAPERS.md).

- [Paper 008, *A tree criterion and a counting formula for polycubes of maximum convex hull volume*](https://github.com/pragyaangaur/discrete-geometry/blob/0c83dae395c22f03e85eedb2fbdf314782a9fcfd/preprints/perfect-polycubes/paper.pdf), dated December 15, 2026. Theorem 1 on p. 2 gives the same path monotonicity and acyclicity characterization. Corollary 6 on p. 6 describes perfect sets. Corollary 8 on p. 7 is exactly the uncompressed orbit formula (1) in our proof. Gaur also treats the alternating-pairs restriction, proves the exact normalized cycle volume in Lemma 4 and gives a quantitative loss. This is a prior written solution, irrespective of the status of any formal verification. The [raw PDF](https://raw.githubusercontent.com/pragyaangaur/discrete-geometry/0c83dae395c22f03e85eedb2fbdf314782a9fcfd/preprints/perfect-polycubes/paper.pdf) matched the copy on the main branch when checked.
- [Paper 006, *Maximum-volume polycubes with one more cell than a simplex*](https://github.com/pragyaangaur/discrete-geometry/blob/0c83dae395c22f03e85eedb2fbdf314782a9fcfd/preprints/dplus2-polycubes/paper.pdf), also dated December 15. Theorem 1 covers the marked-edge-pair case $n=d+2$.
- I found these manuscripts after deriving the same criterion and orbit formula and writing the proof and programs here. I found no bounded-size scheme formula, degree and period theorem, rotation-weighted sum or all-size three-dimensional coefficient table in those manuscripts. Those further results are the focus of this package. I make no priority claim for them.

## Other papers and citations

- The [arXiv submission history](https://arxiv.org/abs/2612.18485) showed only v1, December 11. The question is on [printed p. 123](https://arxiv.org/pdf/2612.18485v1#page=127). The definition, equality conditions and small-size counts are on [pp. 54–56](https://arxiv.org/pdf/2612.18485v1#page=58), with computer data on [p. 125](https://arxiv.org/pdf/2612.18485v1#page=129). I also checked [Kurz's earlier paper](https://arxiv.org/pdf/math/0702786) and [FRICO abstract](https://www.tu-chemnitz.de/mathematik/discrete/workshop/frico06/Abstracts/kurz.pdf). The abstract mentions a description but gives no counting theorem.
- The [citations of the earlier arXiv paper](https://api.openalex.org/works?filter=cites:W1566507365) led to Zixuan He, [*Convex-hull volume extrema for hypercube nets and a classification of maximum-volume polycubes*](https://api.datacite.org/dois/10.5281/zenodo.25130125), indexed with date December 12. The surviving [OpenAlex record](https://openalex.org/W7250716936) and DataCite abstract describe a facet-based growth test with canonical parents and a symmetry quotient, relevant to algorithmic enumeration. The Zenodo record and PDF returned HTTP 410. I could not audit a full paper and do not rely on it.
- The other work found citing the monograph, [Pullagurla on minimum site perimeter](https://doi.org/10.5281/zenodo.25238134), concerns planar minimizers. I checked the OpenAlex citation lists for [the earlier thesis](https://api.openalex.org/works?filter=cites:W79090808), [Gaur's collection](https://api.openalex.org/works?filter=cites:W7252718536) and [He's preprint](https://api.openalex.org/works?filter=cites:W7250716936) as well. The Semantic Scholar request was rate limited. Index coverage for recent preprints can be incomplete.

## Sequences, community sources and machine-assisted work

I searched by the arXiv identifier, the exact open-problem wording, titles, combinations of Kurz, polycubes, maximum convex hull, perfect, tree, enumeration, counting and quasipolynomial, and numerical prefixes including $9,31,48,260,532$ and $31,165,766$. Beyond the papers above I did not locate another solution or a prior version of the fixed-dimension formulas.

- [OEIS A304067](https://oeis.org/A304067) counts trees rooted at a nonedge. Its interpretation matches excess one by the bijection in §4. [A122133](https://oeis.org/A122133) is planar. [A000162](https://oeis.org/A000162) and [A049429](https://oeis.org/A049429) concern unrestricted classes. I checked indexed pages and individual [OEIS source entries](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A304/A304067.seq). Direct OEIS sequence search and bulk downloads returned access errors, so the prefix search relied on web indexing.
- I searched [MathOverflow](https://mathoverflow.net/), Math Stack Exchange, [Is It Solved?](https://isitsolved.com/journal), [Left to Solve](https://lefttosolve.com/programs/Papers), [Hexagon](https://hexagonmath.org/), [CertXiv](https://certxiv.org/), [aiXiv](https://aixiv.online/abs/2612.04717) and [Solved conjectures](https://itsdavis.com/solved-conjectures/). These were public-page and web-index searches. Direct downloads of Left to Solve pages returned 403, with indexed results available. No exhaustive coverage of private, unindexed or dynamic records is implied.
- I checked the [Armchair Mathematics index](https://github.com/incrediblecrab/armchair-mathematics), its [arXiv sweep](https://github.com/incrediblecrab/armchair-mathematics/blob/main/results/arxiv-sweeps/README.md) and [queue](https://raw.githubusercontent.com/incrediblecrab/armchair-mathematics/main/results/arxiv-sweeps/queue.json). [TrureTuring issue 44852](https://github.com/the-omega-institute/trureturing/issues/44852) is about odd polygons. Only public web pages and raw materials were read on GitHub.


## Source identification

The SHA-256 digests of the PDFs read locally are given below so the source versions can be identified. The proofs and checkers do not need downloaded papers.

| PDF | Digest |
|---|---|
| [Kurz v1](https://arxiv.org/pdf/2612.18485v1) | `2e86fdc7faf672226a858e7d50cb89ea70dbc43d1f58d9971b271d2b9d5365ee` |
| [Gaur 008](https://raw.githubusercontent.com/pragyaangaur/discrete-geometry/0c83dae395c22f03e85eedb2fbdf314782a9fcfd/preprints/perfect-polycubes/paper.pdf) | `a44a73f640f4f4c0460c7bf9e0114f122707254ed28a45f548893349ece3c7b4` |
