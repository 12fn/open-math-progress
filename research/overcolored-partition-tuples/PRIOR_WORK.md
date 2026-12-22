# Prior-work check, 19 December 2026

## Findings

I found **no prior proof of all nine** in this search. There is substantial overlap for the three rows with $k=5$. Those three follow quickly from earlier results. This is a search report, with no claim of priority.

Let $B_{r,s}^k$ be the series in [equation (1.2)](https://arxiv.org/pdf/2609.03926v4#page=3) and let $P_h(q)=(f_2/f_1^2)^h$ be the ordinary overpartition $h$-tuple series. In characteristic five, $B_{r,s}^5(q)=B_{r,s}^1(q^5)$. Thus the required indices reduce to $5n+2$ or $5n+4$ in $B_{r,s}^1$.

* **Row 2, $(4,4,5)$.** $`B_{4,4}^1=P_4`$. [Keister, Sellers and Vary (2009), Theorem 6](https://math.colgate.edu/~integers/j17/j17.pdf#page=3) gives the zero classes $`2,3\bmod5`$ for $`P_4`$, since those are the quadratic nonresidues.
* **Row 5, $(4,1,5)$.** [Thejitha and Fathima, Theorem 1.15](https://arxiv.org/pdf/2609.03926v4#page=6) with $`p=5`$, $`m=j=0`$, $`s=k=1`$ and nonresidue $`2`$ or $`3`$ gives those same zero classes for $`B_{4,1}^1`$.
* **Row 7, $(4,5,5)$.** $`B_{4,5}^1=P_4(q^2)(P_1(q)/P_1(q^2))^5`$ by splitting off the odd parts. The last factor is supported on multiples of five. The two zero classes of $`P_4`$ just cited double to $`4,1\bmod 5`$ for $`P_4(q^2)`$, so the product has those zero classes too.

These are deductions from existing statements. They also cover the companion indices in [the proof](proof.md). The proof and formalization here reprove these cases independently.

## Versions, papers and citations

* The [unversioned arXiv history](https://arxiv.org/abs/2609.03926) still showed v4, dated 15 November 2026. I checked the [versioned PDF, p. 29](https://arxiv.org/pdf/2609.03926v4#page=29) and equation (1.2) on p. 3 directly.
* [arXiv:2609.32614v1, Conjecture 4.1](https://arxiv.org/pdf/2609.32614v1#page=13) includes the nine in a longer list, with extra tuples $(2,2,1)$ and $(4,4,4)$. Its references include 2609.03926. The authors [withdrew it on 15 November](https://arxiv.org/abs/2609.32614). I found the conjecture there, without a proof of this list. This project concerns the v4 list only.
* The [OpenAlex record](https://openalex.org/W7208771603) reported one incoming citation, while the [cites filter](https://api.openalex.org/works?filter=cites:W7208771603) returned no records. I checked the reference in the [companion record](https://openalex.org/W7214727565) and in the PDF itself. I also searched OpenAlex for titles containing `overcolored` and for `"Overcolored Partition" Thejitha`. Semantic Scholar rate-limited the citation lookup. Full-text arXiv and general web searches used both arXiv IDs, the title, `Thejitha Fathima`, `overcolored`, `Conjecture 7.1`, `25n+10`, `25n+20`, `overpartition k-tuples` and `quadratic nonresidue`.
* The [earlier parity paper](https://arxiv.org/abs/2603.01669), [Hussain, Ghoshal and Jana](https://arxiv.org/abs/2603.12401), the [MathDB entry](https://mathdb.com/p/ge51c8e48f9c/thejitha-fathima-overcolored-partition-congruence-conjecture) and the [Google DeepMind formalization](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2603.01669) lead to a different work and a conjecture about powers of two. The corresponding formal-papers directory for 2609.03926 returned 404. I also screened [arXiv:2609.39697](https://arxiv.org/abs/2609.39697) on generalized colored overpartitions. It cites the earlier parity work.

## Other indexes

* Searched indexed [OEIS](https://oeis.org/) pages for `overcolored`, `overcoloured`, overpartition tuples and overcubic congruences. [A015128](https://oeis.org/A015128) concerns ordinary overpartitions. Direct OEIS requests returned 403, so this part used search-index text. [MathOverflow](https://mathoverflow.net/) site searches by ID, author, overcolored and overpartition congruences modulo five found no matching answer.
* [Is It Solved](https://isitsolved.com/posed?status=settled) searches for [Thejitha](https://isitsolved.com/search?q=Thejitha) and [overcolored](https://isitsolved.com/search?q=overcolored) returned no matches. Checked [Left to Solve](https://lefttosolve.com/) and its indexed pages, the [Armchair Mathematics index](https://github.com/incrediblecrab/armchair-mathematics), the [TrureTuring book](https://the-omega-institute.github.io/trureturing-mdbook/), MathDB and Emergent Mind. The latter has related entries on [generalization](https://www.emergentmind.com/open-problems/generalize-conjectured-congruences-other-r-s-k) and [other progressions](https://www.emergentmind.com/open-problems/congruence-families-progressions-27n-9-27n-18). The main TrureTuring site was inaccessible.
* I repeated public HTML issue searches with each of `2609.03926`, `2609.32614`, `Overcolored` and `Thejitha` on [Left to Solve](https://github.com/lefttosolve2/open-math-agents/issues?q=2609.03926), [Armchair Mathematics](https://github.com/incrediblecrab/armchair-mathematics/issues?q=2609.03926), [TrureTuring](https://github.com/the-omega-institute/trureturing/issues?q=2609.03926) and [open-math-results](https://github.com/kolinhuang0427/open-math-results/issues?q=2609.03926). All returned the empty-results message. These searches have limited coverage of repository files, differently titled work and unindexed material.

No registration, submission, public interaction, GitHub API or GitHub CLI was used. The search cannot exclude other proofs, recent postings or results under different notation.

