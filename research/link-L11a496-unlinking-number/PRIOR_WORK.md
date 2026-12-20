# Prior-work check, 20 December 2026 (UTC)

**Verdict.** I found a previously reported four-change upper bound,
the lower bound three, and the general theorems used here. I did not
locate a prior proof excluding three for this link or an exact smooth
four-ball value. This is a search report with incomplete coverage.
It cannot establish priority.

## Primary sources and version check

I re-read the arXiv submission histories and the relevant parts of
the papers. The current versions I found were

| Work | Relevance |
|---|---|
| [Nagel–Owens, v2](https://arxiv.org/abs/1503.03092) | Lemma 2.2 and Corollary 3 give the signed bound and the general embedding obstruction. Their table goes through nine crossings. |
| [Bulai, v1](https://arxiv.org/abs/1701.01386) | Signature conventions and related computations at ten crossings. |
| [McCoy–Park, v2](https://arxiv.org/abs/2603.10732) | Theorem 6(ii) gives the paired coordinates in the equality case. It leaves the individual Gram representation to check. The special alternating hypothesis of Theorem 1 is unnecessary here. |
| [Dai–Hayman–Juhász–Morellato, v1](https://arxiv.org/abs/2610.10206) | The text reports aggregate results in §5.2. The case-specific claim is a data row. |
| [Krushkal, v3](https://arxiv.org/abs/math/0510507) | §3.2 and Lemma 3.3 recall the relationship between Milnor invariants and disjoint immersed disks. |

The [supporting release](https://github.com/andras-juhasz/slice-genus-unknotting-rl/releases/tag/v1.0-preprint)
has “L11a496{0,0}” at “[3;5]” after theory and “[3;4]” in the final
file, with upper source `exhibited_by_RL_unknotting`. I checked both
fields directly in the §5.2 CSVs. I did not replay their search.
The [live LinkInfo row](https://knotinfo.org/linkinfo/results.php?searchmode=singleknot&desktopmode=0&mobilemode=0&submittype=singleknot&singleknot=L11a496%7B0%2C0%7D)
showed “[3,4]”. [Knot Atlas](https://katlas.org/wiki/L11a496) agrees
on the PD. [sources.py](sources.py) permits a fresh comparison.

## Citations and related results

I looked up the works and their citation counts in OpenAlex by arXiv
DOI. Citation-list requests to OpenAlex and Semantic Scholar were rate
limited. I used [OpenCitations for Nagel–Owens](https://api.opencitations.net/index/v2/citations/doi:10.1112/blms/bdv072),
Crossref title lookups, full-text and title searches, and checked
specific leads in the scout independently. The OpenCitations records
I recovered were Bulai, a [signature survey](https://doi.org/10.1007/978-3-030-62497-2_2),
[Slicing knots in definite 4-manifolds](https://doi.org/10.1090/tran/9151),
[Untwisting information from Heegaard Floer homology](https://doi.org/10.2140/agt.2017.17.2283)
and [a Casson–Lin invariant](https://doi.org/10.5802/aif.3330).
The same service gave no citing records under the two 2026 preprint
DOIs for McCoy–Park and Dai et al. Its coverage is visibly incomplete.

I checked [Lee](https://arxiv.org/abs/2610.25430), who applies
McCoy–Park to knots, and the special alternating result discussed by Dai et al.
I also checked the subject matter of the [AI survey](https://doi.org/10.5281/zenodo.24989031)
and [trefoil subadditivity paper](https://arxiv.org/abs/2611.29233)
flagged as citing the dataset paper. I found no determination of this entry.
Other checks included [Jablan–Radović on alternating families](https://emis.de/ft/23550),
[homotopy trivialization](https://arxiv.org/abs/2412.18075) and
[clasper surgery](https://arxiv.org/abs/2605.03062).
A bound for changing a link to a homotopically trivial link alone does
not give the sign obstruction in §3 of the proof.

I searched arXiv, web indexes, [Zenodo](https://zenodo.org/api/records?q=%22unlinking%20number%22)
and [DataCite](https://api.datacite.org/dois?query=%22unlinking%20number%22)
using the name, “11a496”, “unlinking number”, “LinkInfo” and related
terms including signature, Milnor, homotopy, Goeritz, determinant 80,
three components and four-ball crossing number. An exact-name hit in
work on [widths](https://www.researchgate.net/publication/394321577_Widths_of_links_via_diagram_colorings)
concerns a diagram width. The recent [general Turk's head deposit](https://doi.org/10.5281/zenodo.25323922)
and [three-strand deposit](https://doi.org/10.5281/zenodo.25409442)
study a different family. In particular the latter's commutator-power
argument for exponent at least two does not give the exclusion here,
where the absolute triple coefficient is one.

## Forums and AI-math projects

- [OEIS](https://oeis.org/search?q=L11a496) and [MathOverflow](https://mathoverflow.net/search?q=L11a496)
  returned no exact-name match with or without the initial L. The
  OEIS topic hits [A089797](https://oeis.org/A089797) and
  [A089891](https://oeis.org/A089891) count links or knots with value
  one. Broader MathOverflow web queries encountered human verification.
  I also searched via Stack Exchange and web indexes.
- [Is It Solved](https://isitsolved.com/search?q=L11a496) and
  [Left to Solve](https://lefttosolve.com/api/problems?q=L11a496)
  gave no exact-name match. I checked the latter's
  [solutions](https://lefttosolve.com/solved) and [papers](https://lefttosolve.com/papers),
  and tried topic searches. The former's “unlinking number” hits
  concerned Möbius bands for knots.
- I searched public HTML [issues](https://github.com/search?type=issues&q=L11a496)
  and [pull requests](https://github.com/search?type=pullrequests&q=L11a496%20OR%2011a496)
  for the identifier, and [Armchair](https://github.com/incrediblecrab/armchair-mathematics)
  issues and pull requests for the identifier and “unlinking number”.
  The public pages and indexes I checked also included
  [TrureTuring](https://trureturing.org/conjectures),
  [AI Proof Watch](https://aiproofwatch.com/), [Papex](https://papex.org/ai-claims),
  [Hexagon](https://hexagonmath.org/search?q=L11a496),
  [itsdavis](https://itsdavis.com/solved-conjectures/catalogue/),
  [Sniper](https://github.com/FlareZ123/sniper),
  [InfinitySpeed](https://github.com/InfinitySpeed/mathematical-results),
  [DeepMind](https://github.com/google-deepmind/formal-papers-2026),
  [We-Solve](https://github.com/We-Solve/research),
  [LuminaBench](https://github.com/LuminaBench/solved-conjectures),
  [the AI math catalogue](https://github.com/icyklop/ai-math-catalogue)
  and [OpenAI's history](https://github.com/openai/math/blob/main/history.md).
  No matching result surfaced. This screening can miss unindexed,
  dynamically loaded, code-only, private or differently named work.
