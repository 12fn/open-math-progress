# Prior work and credit

Checked 23 December 2026 by AI agents. **We found no proof of the conjecture and no earlier copy of the lower formula.** That does not show that none exists. An information theorist would call the proof a direct application of known results.

## The source

R. S. Williamson, M. Sahani, J. W. Pillow, *The Equivalence of Information-Theoretic and Likelihood-Based Methods for Neural Dimensionality Reduction*, *PLoS Computational Biology* 11(4) (2015), e1004141, [doi:10.1371/journal.pcbi.1004141](https://doi.org/10.1371/journal.pcbi.1004141). Correction: 15(6) (2019), e1007139, [doi:10.1371/journal.pcbi.1007139](https://doi.org/10.1371/journal.pcbi.1007139).

What the authors already had:

* the bound ρ/2 in the limit ρ → 0 for two fixed laws Q₀, Q₁, equations (21) and (48) to (52), and that it is tight there;
* the remark that it is far from tight when spikes are common;
* **the curve of the true minimum for binary stimuli**, found by a numerical search (Fig. 6). By eye it agrees with our lower formula.

After equation (52) they write:

> We conjecture that the bound holds for all values of ρ. [...] We have been unable to find any counter-examples to this (or to the more general conjecture), but have so far been unable to find a general proof.

**Equation (53)**, the case ρ = 1/2, appears to be misprinted in the PDF we read, and in the same way on the journal's web page. It shows Q₁ in all three places, which would make the ratio exactly 1/2. By (48) and (52), one of the two terms in the denominator must have Q₀. With that reading our theorem gives 1 − 1/(2 ln 2) = 0.2787 (rounded) in place of 1/4. We have not seen whether the corrected file of 2019 differs.

## The method

I. Sason, S. Verdú, *f-Divergence Inequalities*, *IEEE Transactions on Information Theory* 62(11) (2016), 5973–6006, [doi:10.1109/TIT.2016.2603151](https://doi.org/10.1109/TIT.2016.2603151), [arXiv:1508.00335](https://arxiv.org/abs/1508.00335).

* **Theorem 1:** the best constant between two f-divergences is the supremum of the ratio of the two functions. Two-point distributions show that it is sharp. Both terms of the information per bin are f-divergences between Q₁ and P, so this turns the conjecture into a calculus problem in one variable. Our proof solves that problem and is self-contained.
* **Theorem 6:** the same bound when the densities are bounded. This is the tool behind [bounded-rates.md](bounded-rates.md).

A short version is *f-Divergence Inequalities via Functional Domination*, ICSEE 2016, [doi:10.1109/ICSEE.2016.7806028](https://doi.org/10.1109/ICSEE.2016.7806028), [arXiv:1610.09110](https://arxiv.org/abs/1610.09110).

**What we add, as far as our search found:** the proof for every ρ and the formula 1 + ρ/ln(1−ρ). The upper formula is the same one with spike and silence exchanged.

## The search

* None of the 45 citing works we found treats the bound, judging by their titles.
* GitHub searches of 23 December 2026 (paper number, title words, topic) found no proof of the conjecture, only general material on information theory for spike trains.

## Not opened, not searched

* The corrected PDF attached to the 2019 notice. The site does not allow programs to fetch it.
* The full texts of the citing works.
* There was no separate search for the upper formula or for [bounded-rates.md](bounded-rates.md).
* Of the two papers by Sason and Verdú we read only Theorems 1 and 6 of the first, in the arXiv version, and the abstract of the second.
