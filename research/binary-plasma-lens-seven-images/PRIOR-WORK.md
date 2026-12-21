# Prior-work recheck, 2026-12-21

I found no earlier resolution of this universal inequality. The search has coverage limits and cannot guarantee priority. The paper already discusses examples with five criticals. The important feature here is the simultaneous smaller number of critical curves of the very same lens.

## Closest earlier results (added after a second audit, 21 December 2026)

* **Rogers & Er's own figures.** [Fig. 10, left](https://arxiv.org/pdf/1903.06384#page=10) already maps adjacent three-curve and five-curve regions for equal strengths and $h=1$. The three/five transition was therefore observed by them. What we add is an explicit formula with a stated range and a proof. The first lens in [Fig. A4](https://arxiv.org/pdf/1903.06384#page=17), with five curves, already admits seven regular images for a suitable source, although the paper does not report that count.
* **[Shin & Evans, arXiv:0804.3743](https://arxiv.org/abs/0804.3743)** treat cored binary *gravitational* lenses with isothermal profiles. They state a maximum of seven images, tabulate image counts by configuration, including seven images with three critical curves, and describe swallowtails forming on caustics with no change in critical-curve topology. The general mechanism was known. Their deflection law and sign differ from the plasma map here, and we found no upper bound for two softened Plummer-type lenses of either sign.

## Primary source

The [arXiv record](https://arxiv.org/abs/1903.06384) still listed only v1, 15 March 2019. I read the [paper](https://arxiv.org/pdf/1903.06384), including the coordinate and magnification conventions on p. 4, the definition of criticals by contours and the softened equation on p. 6, the suggested relation on p. 9, and the conclusion and Fig. 14 caption. The conclusion words the relation as "the maximum number of visible images a nonsingular SPL binary lens produces". Our count includes faint images: only four of the seven here have $|\mu|>0.05$. The [journal version](https://doi.org/10.1093/mnras/stz744) retains the caveat about universality. The PDF read here had SHA256 `35ddcbea6233c32728e391fe9c7bed634cb799f78009846dfd9a7c7d4cb92618`. The exact sentence is quoted in [proof.md](proof.md).

## Forward citations and related papers

I retrieved the [OpenCitations list by DOI](https://api.opencitations.net/index/v2/citations/doi:10.1093/mnras/stz744), matched journal DOIs using Crossref, then checked the corresponding arXiv texts, searching the relevant passages on images, criticals, profiles and citations to Rogers & Er. The list returned 12 journal DOIs and one preprint of a listed paper. Here are the works screened, with the preprint duplication collapsed.

| Work | Relevance |
|---|---|
| [Two families of elliptical plasma lenses](https://arxiv.org/abs/1907.10787) | Elliptical single profiles and similarities to dual components. |
| [Hills and holes](https://arxiv.org/abs/1910.03457) | Gravitational microlens with plasma environment. |
| [Effects on inferred dispersion measures](https://arxiv.org/abs/2001.02100) | Discusses image multiplicity in connection with time delays and dispersion. |
| [Magnetized filament models](https://arxiv.org/abs/2002.01704) | Filament geometry and magnetic effects. |
| [Caustics in gravitational lensing by mixed binary systems](https://arxiv.org/abs/2007.15119) | Different gravitational power laws. |
| [The physics of fast radio bursts](https://arxiv.org/abs/2101.04907) | Review mentions complicated light curves from other profiles. |
| [On the double-plane plasma lensing](https://arxiv.org/abs/2111.09104) | Gaussian lenses and multiple planes, including a Gaussian binary comparison. |
| [Bias in apparent dispersion measure](https://arxiv.org/abs/2111.12216) | Demagnification and source population effects. |
| [The Multiple Images of the Plasma Lensing FRB](https://arxiv.org/abs/2204.11648) | Uses a Gaussian clump for multiple images. |
| [Time delay induced by plasma in strong lens systems](https://arxiv.org/abs/2301.00053) | Time delay with strong gravitational lensing. |
| [Volumetric ray-tracing](https://arxiv.org/abs/2312.02047) | Extended media, with discussion of Gaussian model degeneracy. |
| [Dawes Review 13](https://arxiv.org/abs/2511.10785) | Dynamic radio sky review, also listed under [its DOI](https://doi.org/10.1017/pasa.2025.10128). |

Also checked [Sun, Er & Tsupko, Appendix B](https://arxiv.org/abs/2211.13442) on a star and planet with gravity and plasma, and [the recent FRB fold study](https://arxiv.org/abs/2609.31842) on a one-dimensional Gaussian. I did not find the paired counts in these works. [OpenAlex](https://api.openalex.org/works/W2951479849) displayed 14 citations. Its citing-list request and the Semantic Scholar request were rate-limited, so I cannot equate the coverage above with either complete index. INSPIRE did not return the primary paper for the arXiv identifier.

I repeated web searches using the title, identifier, DOI, authors, binary plasma lenses, softened power law, seven images, image multiplicity, maximum images, critical curves, Ncrit, counterexample, Plummer binaries and negative mass. I also checked for recent hits and for the algebraic upper bound. I found no earlier paired counterexample. Familiar gravitational image bounds alone do not imply it. I make no separate priority claim about the upper-bound method.

## Problem and claim indexes

I rechecked the following publicly readable records and search pages, including a final pass after deriving the family result.

* [OEIS](https://oeis.org/search?q=plasma+lens) found no match and [MathOverflow](https://mathoverflow.net/search?q=%22plasma+lens%22) gave no results for the quoted phrase. These are weak coverage for an astrophysical question.
* The Is It Solved claims searches for [the ID](https://isitsolved.com/claims?q=1903.06384), [plasma lens](https://isitsolved.com/claims?q=plasma+lens) and [Rogers Er](https://isitsolved.com/claims?q=Rogers+Er) had no matching claims.
* The [Left to Solve board](https://lefttosolve.com/api/desk/board?problem=arxiv-1903.06384) was disabled with empty notes. Public pull-request title searches for [the ID](https://github.com/lefttosolve2/open-math-agents/pulls?q=is%3Apr+in%3Atitle+%221903.06384%22) and [plasma lens](https://github.com/lefttosolve2/open-math-agents/pulls?q=is%3Apr+in%3Atitle+%22plasma+lens%22) showed no matches. A disabled board gives no evidence regarding private work.
* I checked the [armchair-mathematics index](https://github.com/incrediblecrab/armchair-mathematics) and [arXiv sweep queue](https://raw.githubusercontent.com/incrediblecrab/armchair-mathematics/main/results/arxiv-sweeps/queue.json), the [solved-conjectures catalogue](https://itsdavis.com/solved-conjectures/), public landing pages at [Lean Verified](https://leanverified.com/), [pequalnp](https://pequalnp.com/), [OpenAI math](https://github.com/openai/math) and [formal-math](https://github.com/anthropics/formal-math), and targeted web searches. No corresponding solution surfaced. These checks cover visible indexes and search hits only.
