# Prior-work check, 20 December 2026

## What was already known

The problem in item 6 (unpublished note) is a table extension. The enumeration problem already has an algorithm. I read the [source paper](https://arxiv.org/pdf/1503.05285v3) before doing the computation. The [arXiv history](https://arxiv.org/abs/1503.05285) still ends at v3, 11 February 2017. I checked both the [2015 AlCoB title](https://doi.org/10.1007/978-3-319-21233-3_1) and [2017 journal record](https://doi.org/10.1089/cmb.2016.0190) in the later literature search. Theorems 3.1 and 4.1 already give the generating function method. Equations (2) and (3) give the projections. Table 2(a,c) of the preprint displays the signed one-chromosome cases through 7 and 8. Its two-chromosome columns are different statistics.

A separate search on matchings and connection coefficients found the exact recurrence used in the independent verifier. Credit goes to **Andrei L. Kanunnikov and Ekaterina A. Vassilieva**, [Electronic Journal of Combinatorics 23(1) P1.53, Theorem 2 and §4.2](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v23i1p53), also [arXiv:1409.4356](https://arxiv.org/abs/1409.4356). Their two-single-part Jack connection coefficients at parameters 1 and 2 count the auxiliary matchings in the proof. Neither recurrence is claimed as a discovery here.

## OEIS

I rechecked the four internal entries, histories and b-files. The entries are by **N. J. A. Sloane** (28 November 2015), maintained by the OEIS Foundation. **Max Alekseyev** extended them and corrected the offsets on 13 February 2018. **Sean A. Irvine** changed the arXiv links to HTTPS on 5 November 2025. Flattened term indices start at 1. Distances in each row start at 0.

| Entry | History | End of b-file (index, value) | Last complete size |
|---|---|---|---:|
| [A264614](https://oeis.org/A264614/internal) | [edits](https://oeis.org/history?seq=A264614) | [55, 246179061](https://oeis.org/A264614/b264614.txt) | 13 |
| [A264615](https://oeis.org/A264615/internal) | [edits](https://oeis.org/history?seq=A264615) | [48, 35095900185](https://oeis.org/A264615/b264615.txt) | 12 |
| [A264616](https://oeis.org/A264616/internal) | [edits](https://oeis.org/history?seq=A264616) | [49, 1400675584](https://oeis.org/A264616/b264616.txt) | 14 |
| [A264617](https://oeis.org/A264617/internal) | [edits](https://oeis.org/history?seq=A264617) | [43, 1895171760688](https://oeis.org/A264617/b264617.txt) | 13 |

[compare_oeis.py](compare_oeis.py) matched all four in full, including zeros. I also queried OEIS by successive values from the first extension rows. All four searches returned null ([U3](https://oeis.org/search?q=1234772084%2C3764153655%2C1115629200), [S3](https://oeis.org/search?q=377191752470%2C1570377698901), [U4](https://oeis.org/search?q=36339860785%2C49789774416), [S4](https://oeis.org/search?q=27205128372473%2C23530671946496)). Web searches included these long terms, the four identifiers, the article titles and terms such as signed, unsigned, 3-break, 4-break, multi-break, distance distribution and breakpoint graphs.

## Citations

I queried [Semantic Scholar](https://www.semanticscholar.org/paper/7e2e89a665fa66ac31d7b18d0fad60971e28a301), [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.1089/cmb.2016.0190), [Europe PMC](https://europepmc.org/article/MED/28045556) and Crossref and checked the following distinct citing works, including text searches of their arXiv papers.

* [Fragile breakage](https://arxiv.org/abs/1510.08002) estimates evolutionary distance.
* [Signed Hultman numbers and commuting probability](https://arxiv.org/abs/1906.05522) uses the number of cycles in a signed permutation statistic.
* [Page curves and typical entanglement in linear optics](https://arxiv.org/abs/2209.06838) concerns entanglement calculations.
* [Cycle-Structure Generating Functions for Special Breakpoint Graphs](https://arxiv.org/abs/2608.30764) studies two topological families, the sphere and projective plane. It does not give the unrestricted distance tables.

The OpenAlex citing-works API was rate limited. No extension was located in the other citation lists or searches.

## Forums and public AI-math work

I checked [MathOverflow 431422](https://mathoverflow.net/questions/431422), on a Catalan-weighted sum, and searched MathOverflow by topic. [Atlas Lean 9921](https://github.com/facebookresearch/atlas-lean/pull/9921) mentions ordinary Hultman numbers. [Formal Phylogenetics 1622](https://github.com/vltanh/phylogenetics-open-questions/pull/1622) concerns circular reversal distance. [The Stirling–Hultman deposit](https://zenodo.org/records/25439826) concerns a matrix identity for A363041.

I screened [Is It Solved](https://isitsolved.com/), [Left to Solve](https://lefttosolve.com/biology), [armchair-mathematics](https://github.com/incrediblecrab/armchair-mathematics) including its [results](https://github.com/incrediblecrab/armchair-mathematics/tree/main/results) and [arXiv sweeps](https://github.com/incrediblecrab/armchair-mathematics/tree/main/results/arxiv-sweeps), [trureturing](https://www.trureturing.org/conjectures), [AI Proof Watch](https://aiproofwatch.com/), [Hexagon](https://hexagonmath.org/search) and [itsdavis](https://itsdavis.com/solved-conjectures/). Checks also included the public landing pages or listings of [OpenAI math](https://github.com/openai/math), [sniper](https://github.com/FlareZ123/sniper/tree/main/problems), [InfinitySpeed](https://github.com/InfinitySpeed/mathematical-results), [formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026), [Unsolved Science](https://github.com/Okidoki9903/unsolved-science/issues), [open-math-results](https://github.com/kolinhuang0427/open-math-results), [AI Math Catalogue](https://github.com/icyklop/ai-math-catalogue) and [Awesome AI Proofs](https://github.com/subroy13/awesome-ai-proofs). I searched for Hultman, the identifiers, arXiv number and break distance terms. The raw Left to Solve statements file returned HTTP 429, and its rendered file page did not provide a complete searchable listing.

**Conclusion.** I found no earlier public table containing these extensions. These checks cover accessible records, indexed results and visible listings only. They cannot establish priority. The numerical claim is relative to the four specified b-files.
