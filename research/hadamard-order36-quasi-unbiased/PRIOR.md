# Prior-work recheck

Checked 19 December 2026 Mountain time (20 December UTC). I found no
explicit settlement of the pair question or a claim of the eight-member
packing in the sources searched. This is a search report, with no claim
to priority. The individual Hadamard bases have a particularly close
precedent.

## Source and numerical bounds

* [Araya, Harada and Suda, arXiv history](https://arxiv.org/abs/1504.01236)
  ends with v3 on 30 September 2015. I checked [§2.1](https://arxiv.org/pdf/1504.01236#page=4),
  [§4.1 and Table 1](https://arxiv.org/pdf/1504.01236#page=12) and the
  upper bound in [Table 2](https://arxiv.org/pdf/1504.01236#page=19).
  The authors put 199 as an upper bound at (36,9,144). Their explanation
  of the dash in Table 1 refers to impossibility. There is no such dash
  at this entry. I could not check the [AMS typeset text](https://doi.org/10.1090/mcom/3122)
  directly because access to its PDF returned 403.
* [Kao, Suda and Yu, v1](https://arxiv.org/abs/2204.04108)
  give an upper bound of 79 in [§6.1](https://arxiv.org/pdf/2204.04108#page=12).
  [De Laat, Machado and de Muinck Keizer, v3](https://arxiv.org/abs/2211.16471)
  of 4 September 2023 give 67 in [Table 6.2](https://arxiv.org/pdf/2211.16471#page=17).
  The lower-bound column there reports bounds from AHS. It has a dash
  for this row.
* I read [Nyam-Osor, version 2, 13 November 2026](https://zenodo.org/records/24193105/files/quasi_unbiased_hadamard_l4.pdf).
  Its main case has weight four. The other-parameters discussion reports
  an upper bound of 52 at (36,9). I did not validate that certificate.
  The proofs here do not rely on any prior numerical bound.

## Closest constructions

* [Tonchev, v1, Theorem 2.4 and proof](https://arxiv.org/pdf/2109.05514#page=7)
  classifies Hadamards in the Pless symmetry code. In particular Tonchev
  reports 272 cliques of size 36 on 408 words oriented to have 15 plus
  signs, all giving equivalent Hadamard matrices. This is the source of
  the construction idea. The count of bases is prior work. The relevant
  extra step is finding bases with pairwise disjoint sets of sign lines.
  Sign parity depends on the column normalization. A single column
  negation swaps the parity classes and preserves all row distances.
  We independently check the lines, bases and cross products. I saw no
  disjoint packing result in Tonchev's paper.
* [Harada and Ishizuka, v1](https://arxiv.org/abs/2303.05056) study
  individual Hadamards in near-extremal codes. I also checked the scope of
  [the skew classification, v1](https://arxiv.org/abs/2402.11074)
  and [the December three-entry paper, v1](https://arxiv.org/abs/2612.25699).
  [On Regular Quaternary Hadamard Matrices](https://www.cs.uleth.ca/~hadi/research/regular-quat-2025-f-1.pdf)
  treats unbiased mates. Ordinary unbiased real pairs at order 36 have
  constant cross magnitude 6, a different condition.
* [Kharaghani and Suda, v1, Example 4.13](https://arxiv.org/pdf/1601.04416#page=11)
  use scale 144 at order 48 with weight 16. [Unbiased weighing matrices
  of weight 9, v2](https://arxiv.org/abs/2501.15444) has weight nine on
  the input matrices. Here the inputs are Hadamards of weight 36.
  [Harada's later paper](https://doi.org/10.1002/jcd.70001) reports
  orders 10, 16, 18 and 32 in its abstract, checked via the citation feed.
  I did not obtain its full Wiley text. I also consulted
  [Harada's bibliography](https://www.math.is.tohoku.ac.jp/~mharada/harada-pub.html).

## Coverage and limitations

* I checked the latest versions visible on the arXiv records linked above.
  [Semantic Scholar's AHS citation feed](https://api.semanticscholar.org/graph/v1/paper/arXiv:1504.01236/citations?fields=title,abstract)
  and its [DOI lookup](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1090/mcom/3122/citations?fields=title,abstract)
  returned eight citing titles. Besides the papers above these included
  [Extremal orthogonal arrays](https://arxiv.org/abs/2512.23459),
  [Codes with symmetric distances](https://arxiv.org/abs/2501.11461),
  [Constructions of self-orthogonal and LCD subspace codes](https://arxiv.org/pdf/2407.05695#page=7),
  and [On binary codes related to mutually quasi-unbiased weighing matrices](https://arxiv.org/abs/1504.03502).
  I screened titles and available abstracts, following relevant results
  into the papers. [OpenAlex](https://api.openalex.org/works/W2300589161)
  reported nine citations. Its filtered listing and several other
  Semantic Scholar follow-up requests were rate limited. Coverage of
  citing works is therefore incomplete.
* Searched for variations of quasi-unbiased Hadamard, MQUWM, (36,9,144),
  (36,36,9,144), order 36, weight 9, Pless, disjoint cliques, 272,
  3-distance codes, the authors and arXiv identifiers. I included
  [Zenodo](https://zenodo.org/api/records?q=%22quasi-unbiased%22),
  [DataCite](https://api.datacite.org/dois?query=quasi-unbiased%20Hadamard&sort=-created),
  web-indexed papers and repository results. No matching construction
  surfaced.
* I searched [MathOverflow](https://mathoverflow.net/) via web indexing
  and [Stack Exchange search](https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=quasi-unbiased)
  for quasi-unbiased, unbiased Hadamard and Hadamard 36. I searched
  [OEIS](https://oeis.org/) via web indexing for quasi-unbiased,
  unbiased Hadamard, weighing matrices and Pless. [A001382](https://oeis.org/A001382)
  concerns length 24. Direct OEIS search and the names file returned
  403. Direct MathOverflow HTML search also returned 403.
* [Is it solved?](https://isitsolved.com/claims?q=quasi-unbiased)
  was queried for quasi-unbiased, Hadamard, 1504.01236 and Pless symmetry.
  For [Left to Solve](https://lefttosolve.com/) I checked indexed
  results and the public [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)
  statements and data. Direct sitemap access returned 403. I also checked
  [armchair-mathematics](https://github.com/incrediblecrab/armchair-mathematics)
  including its results. For these two projects I streamed the public
  main-branch source archives in memory and screened common text, Lean,
  TeX and data formats in those directories, skipping files over 80 MB.
  The scan looked for variations of quasi-unbiased, the two main paper
  IDs, unbiased Hadamard and Hadamard near order 36, weighing or Pless.
  An ordinary weighing-matrix conjecture in the catalogue is distinct.
  This was a text screen, with no coverage guarantee for differently
  worded mathematics, PDFs, unmerged changes or recent updates.
* Additional indexed searches or public project-page checks included
  [trureturing](https://github.com/the-omega-institute/trureturing),
  [AI Proof Watch](https://aiproofwatch.com/archive),
  [Hexagon](https://hexagonmath.org/search),
  [Lean4Human](https://lean4human.org/en/),
  [MathDB](https://mathdb.com/),
  [formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026),
  [sniper](https://github.com/FlareZ123/sniper),
  [conjecture-lab](https://github.com/RyGuy108/conjecture-lab),
  [proof-ledger](https://github.com/vinnor/proof-ledger) and
  [LuminaBench](https://github.com/LuminaBench/solved-conjectures).
  Some tracker pages refused direct requests. These checks can miss
  unindexed work.
