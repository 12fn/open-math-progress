# Prior work

Checked 22 December 2026. We found no earlier determination of the order of $\ln n(k)$. OpenAlex refused its citation list, but its four citing works were identified through other indexes, and none concerns this problem.

## What was already known

* **The question.** [Habib, Roy, Hasan, Rahman and Bayzid, *Terraces in species tree inference from gene trees*](https://doi.org/10.1186/s12862-024-02309-z) prove $n(4)=6$ and ask how $n(k)$ grows.
* **Superpolynomial growth and an exponential upper bound.** [The-Anh Vu-Le](https://github.com/vltanh/phylogenetics-open-questions/blob/main/answers/packages/habib2024.7-universal-five/docs/paper.tex) (draft of 14 December 2026) proves $`\liminf \ln n(k)/(\ln k\,\ln\ln k)\ge1`$ and $n(k)\le D(k-3,k-2)+2$ with Delannoy numbers $D$, and $n(5)=11$. The Delannoy estimate for rooted runs, the decomposition along successive heavy paths, the product bound for grafted opponents, the balanced index tree for blocks along a path and the use of a caterpillar on the groups all come from that work.
* **Caterpillars.** A balanced opponent on $2^h$ leaves contains no caterpillar with more than $2h$ leaves, a classical bound of Kubicka, Kubicki and McMorris. [Martin and Thatte, Proposition 13](https://arxiv.org/pdf/1201.5168v5#page=13) prove that two trees share at least about $(\log_2 n)/3$ leaves when one is a caterpillar. So $\ln c(k)$ was known to grow linearly. With Vu-Le's estimate, its coefficient was known to lie between $(\ln 2)/2$ and $2\ln(1+\sqrt2)$.
* **Six labels.** Our earlier page proves [$`n(6)=19`$](../phylogenetic-universal-host-six-leaves/README.md).

## What we believe is new

* The order $\ln n(k)=\Theta((\ln k)^2/\ln\ln k)$, with the limits 1/12 and 45, and in particular subexponential growth.
* The exact caterpillar coefficient: $\ln c(k)=k\ln(1+\sqrt2)+O(\ln k)$.

## Where we looked

arXiv, bioRxiv and Research Square versions of the source, Semantic Scholar, Europe PMC, Crossref, DataCite, Zenodo, the public phylogenetics question package and its pull requests, Left to Solve, Is It Solved, and public collections of AI-generated results. Related work on random trees, balanced pairs and many trees ([Markin](https://arxiv.org/abs/1812.06951), [multiple trees](https://arxiv.org/abs/2607.12778)) uses different quantifiers. Unindexed or very recent work could be missed.
