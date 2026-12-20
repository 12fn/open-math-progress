# Prior-work recheck

Reviewed 20 December 2026. I found no public value at 15 or 16 in the sources below. This is a search report, with incomplete citation coverage. In particular the scout's numerical proposal at 15 was known locally before this work.

## Original sources

* The [arXiv history](https://arxiv.org/abs/2405.09710) lists v1 only. I read the original paper, including [§6.3](https://arxiv.org/pdf/2405.09710#page=14), and checked the [2025 journal article](https://link.springer.com/article/10.1007/s00233-025-10505-6). Both tables end at 14 with 2,525,655,957. Theorem 3.4 and the introductory summary differ on the equality sign. See [proof.md](proof.md) for the resolution.
* [A371505](https://oeis.org/A371505), its [internal entry](https://oeis.org/A371505/internal) and [b-file](https://oeis.org/A371505/b371505.txt) have the same end point. The comment uses the weak comparison. A023998 counts elements of the ambient monoid, a different quantity.
* I checked the publication or profile pages of [Orellana](https://math.dartmouth.edu/~orellana/research.html), [Saliola](https://professeurs.uqam.ca/professeur/saliola.franco/), [Schilling](https://www.math.ucdavis.edu/~anne/research.html) and [Zabrocki](https://garsia.math.yorku.ca/~zabrocki/papers.html). No extension surfaced there.

## Citations and related results

I searched the paper title, DOI, arXiv identifier, author combinations, the sequence identifier, the old final term, both proposed decimal answers with and without separators, and phrases involving submonoids, uniform block permutations, antichains and refinement. I used web and research-paper searches, and checked the full texts of the following citing works.

| Paper | Relevance |
|---|---|
| [Arcis, arXiv:2607.03727](https://arxiv.org/pdf/2607.03727) | Extends the structural description to the tied-symmetric monoid. Its small example does not supply these counts. |
| [Frankel, arXiv:2609.19326v2](https://arxiv.org/pdf/2609.19326v2) | Discusses refinement orders in work on hyper $(b,t)$-ary partitions. The restrictions on partitions are different. |
| [Arcis, arXiv:2612.00594](https://arxiv.org/pdf/2612.00594) | Generalizes uniform block permutation monoids to Coxeter groups. I found no extended table of intermediate submonoids. |

I also checked [Arcis and Juyumaya on Party-Hecke algebras](https://arxiv.org/abs/2603.19917), a related search hit. The counts did not appear. [OpenAlex](https://openalex.org/W4407873258) reported a citation count of four. Its reverse lookup and the Semantic Scholar API returned HTTP 429. I could verify three citing papers directly and could not account for the fourth record. OpenCitations returned no records for the journal DOI.

## Public questions, claim trackers and code

* [MathOverflow](https://mathoverflow.net/search?q=%22uniform+block+permutations%22) showed zero results for the exact phrase and for A371505. Searches scoped to MathOverflow and Math Stack Exchange gave no match. [Is it solved?](https://isitsolved.com/claims?q=A371505) returned no matching claim for A371505, 2405.09710, the phrase or either unpunctuated answer. [Hexagon](https://hexagonmath.org/search?q=uniform+block+permutations) returned no work for the phrase or A371505.
* Checked [Left to Solve](https://lefttosolve.com/), its [solved page](https://lefttosolve.com/solved) and public [pull-request search](https://github.com/lefttosolve2/open-math-agents/pulls?q=is%3Apr+%22A371505%22) for A371505, 2405.09710 and the subject phrase. No relevant item appeared. The pull-request searches returned no matches. I streamed the [public source snapshot](https://github.com/lefttosolve2/open-math-agents) and searched the text and source files outside the proofs directory, including the statements, with the same identifiers, topic phrase and exact values. The full scan of proof files timed out. A partial scan of proof text turned up two case-insensitive matches for A371505, both inside hexadecimal strings in unrelated [Erdős](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos835.johnson_chromaticNumber.R2.H1.R1.H1.R1.H1.R1.H2.R1.H2.lean) and [OEIS](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA231577.conjecture.R1.H1.R1.H2.R1.H3.lean) files.
* Scanned text and source files in public source snapshots of [armchair-mathematics](https://github.com/incrediblecrab/armchair-mathematics) and [frontier-knowledge-hub](https://github.com/lluiseriksson/frontier-knowledge-hub) by streaming them in memory. Checked the identifiers, title phrase and exact answers. Reviewed the [Coxeter note](https://github.com/lluiseriksson/frontier-knowledge-hub/blob/main/contributions/2026-12-02_coxeter_ubpm_split_sharp/NOTE.md) and [tied-symmetric note](https://github.com/lluiseriksson/frontier-knowledge-hub/blob/main/contributions/2026-12-17_submonoids-tied-symmetric-03727-lean/NOTE.md). Neither supplies the requested census. The Coxeter cardinalities concern sizes of monoids.
* Also checked public pages or indexed results for [TrureTuring](https://www.trureturing.org/) and [AI Proof Watch](https://aiproofwatch.com/archive). These checks are limited by site indexing and dynamic page content. The archive query on AI Proof Watch appeared to return the same page for different searches.

Searches can miss unindexed claims, differently expressed numbers, attachments and private work. I have no evidence that the exact values were already published, and make no assertion of priority.
