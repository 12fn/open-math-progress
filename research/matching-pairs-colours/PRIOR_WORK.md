# Prior work and credit

Checked 23 December 2026 by a separate AI audit. We found no earlier proof of these conjectures. Some of the birthday-problem literature was seen only by title or abstract. Not finding a proof does not show that none exists.

## The source

**Richard Arratia and Stephen DeSalvo**, "On the Random Sampling of Pairs, with Pedestrian Examples", *Advances in Applied Probability* 47(1) (2015), 292–305, [doi:10.1239/aap/1427814592](https://doi.org/10.1239/aap/1427814592), [arXiv:1211.6486v2](https://arxiv.org/abs/1211.6486v2). We read arXiv version 2 (2 June 2013) in full, not the journal text.

| Part | Already in the paper | Added here |
|---|---|---|
| Conjecture 1 | The question, and the remark that Conjecture 2 would give the value 0.1832000624087106 | Proof with this constant, never reached |
| Conjectures 2 and 3 | Proofs for two and three colours, the table for 2 to 10 colours, the limit $`l(c)`$ (Theorem 2) | Proofs for every number of colours, and the speed of convergence |
| Conjectures 4 and 5 | The question, the limit for shoes with a sketched proof (Theorem 3), the value 0.199808674053 | Proofs, partly by computer for Conjecture 5 |
| The worst drawer of shoes with a given number of colours | The question is mentioned: "we do not have evidence for the analog of Conjecture 2" (Section 9.2) | The answer for every number of colours, and the speed of convergence, partly by computer ([shoes-every-n.md](shoes-every-n.md)) |
| Shoes with different laws for left and right | A sketch that the error can come arbitrarily close to 1 | nothing |
| Fair coin for left or right | Not studied as a conjecture. A footnote mentions coin flips in other shoe rules | The version, and its solution |

The two limits of the paper already show that neither constant can be smaller. The argument for the exact error of $`p(n,x)`$ when $`x>1/(n+1)`$ is the paper's display (19).

The paper's Lemma 1 and its use of random arrival times (Poissonization) are part of our proof. The question came from a sampling method in which one needs pairs that match, [arXiv:1110.3856](https://arxiv.org/abs/1110.3856).

## Standard tools

* **Random arrival times.** Poisson embedding is a standard tool for repeats with unequal probabilities. See M. Camarri and J. Pitman, "Limit Distributions and Random Trees Derived from the Birthday Problem with Unequal Probabilities", *Electron. J. Probab.* 5 (2000), 1–18, [doi:10.1214/ejp.v5-58](https://doi.org/10.1214/ejp.v5-58). We read only the abstract. It is about the time of the repeats and does not mention the colour of the repeat.
* **Lemma S3** is Sidorenko's inequality for complete bipartite graphs, a well-known case. The proof is included, so nothing rests on a citation.
* **Negative association** of the events "colour $`i`$ has been seen" is used in [shoes-every-n.md](shoes-every-n.md), Section 5. It is a standard result. The one inequality that is needed has a short proof there. Sources: K. Joag-Dev and F. Proschan, "Negative Association of Random Variables with Applications", *Ann. Statist.* 11 (1983), 286–295, [doi:10.1214/aos/1176346079](https://doi.org/10.1214/aos/1176346079); D. Dubhashi and D. Ranjan, "Balls and bins: A study in negative dependence", *Random Structures Algorithms* 13 (1998), 99–124, [doi link](https://doi.org/10.1002/%28sici%291098-2418%28199809%2913:2%3C99::aid-rsa1%3E3.0.co;2-m). We did not open these two papers.

## Not opened

These are the nearest neighbours we know of. We have seen only the title.

* S. Galbraith and M. Holmes, "A non-uniform birthday problem with applications to discrete logarithms", *Discrete Appl. Math.* 160 (2012), 1547–1560, [doi:10.1016/j.dam.2012.02.019](https://doi.org/10.1016/j.dam.2012.02.019). It has two types of draws, so it is the closest to the shoes.
* T. Nakata, "Integral Transforms That Preserve Schur Convexity with an Application to Occupancy Problem with Collisions" (2011), [doi:10.1109/icnc.2011.69](https://doi.org/10.1109/icnc.2011.69).
* K. Joag-Dev and F. Proschan, "Birthday Problem with Unlike Probabilities", *Amer. Math. Monthly* 99 (1992), 10–12, [doi:10.1080/00029890.1992.11995799](https://doi.org/10.1080/00029890.1992.11995799).
* Wu and others (2022), [doi:10.1016/j.ipl.2021.106225](https://doi.org/10.1016/j.ipl.2021.106225).

## Searched and not searched

This search was made for the five conjectures. For the newer part, the worst drawer of shoes for every number of colours, no separate search was made. The search below is of the same day and covers the same paper.

**Searched, nothing found:** Crossref (it lists no citations of the paper), Semantic Scholar, DataCite, Europe PMC, and six later papers by DeSalvo, by keyword. Three public lists of AI results were checked only for an address that would fit. On GitHub, a code search by topic and an issue search by the arXiv number found no claim. A few keyword searches of MathOverflow and Mathematics Stack Exchange, made later the same day, found nothing relevant.

**Not searched:** Google Scholar, zbMATH, IEEE Xplore, OpenAlex, Zenodo, Hugging Face, OEIS, the general web, the authors' homepages, DeSalvo's dissertation of 2012, and public trackers of solved problems. Coverage was thin for Sidorenko-type inequalities, for extremal distributions of the form "one special, the rest equal", and for sampling in cryptography.
