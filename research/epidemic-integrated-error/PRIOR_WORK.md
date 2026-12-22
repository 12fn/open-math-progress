# Prior work and credit

Checked 22 December 2026. We looked for earlier work on each result on this page. Not finding one is not proof that none exists, and we make no priority claim.

## The source

[Prasse and Van Mieghem, *Time-dependent solution of the NIMFA equations around the epidemic threshold*, J. Math. Biol. 81 (2020), 1299–1355](https://doi.org/10.1007/s00285-020-01542-6). The [published PDF](https://pure.tudelft.nl/ws/files/85556019/Prasse_VanMieghem2020_Article_Time_dependentSolutionOfTheNIM.pdf) is open. We use its Assumptions 1 to 3, formula (20), Theorem 3 with (21) and (22), Section 6 and Conjecture 1 (p. 1315). The paper itself says that the formula does not converge pointwise in time for general initial states.

## Conjecture 1: the authors withdrew it in 2021

[Prasse, Devriendt and Van Mieghem, *Clustering for epidemics on networks: A geometric approach*, Chaos 31 (2021), 063115](https://doi.org/10.1063/5.0048779), solve the equations exactly on the complete graph with equal rates, self-infection included (Theorem 4). On p. 063115-9 they write: "Theorem 4 implies that Conjecture 1 in Ref. 42 is wrong." They add that this holds at least for the complete graph and general initial states. The sentence is in the [journal version](https://ora.ox.ac.uk/objects/uuid%3Afc73da75-14b1-4685-b71d-3380ea7fd6e8/files/rvh53wx229) and the [accepted manuscript](https://repository.tudelft.nl/file/File_47772ebb-4050-4ffa-a432-16941a5730e2), but not in the preprint [arXiv:2102.13151](https://arxiv.org/abs/2102.13151). The finding is theirs. They do not compute the integral.

Our two-node example differs in having no self-infection. We add its exact limit $`3/8`$ and a Lean proof that its integral does not tend to 0.

## Theorems A and B: known in special cases

* **Complete graph with self-infection, equal rates.** The exact solution above determines the limits. If the mismatch $`|\xi(0)|/|v_\infty|`$ tends to $`z`$ and the curing rate to $`\delta_*`$, then $`\int E\,dt\to z/\delta_*`$ and $`\int E^2dt\to z^2/(2\delta_*)`$. We did not find these two limits written down there. The solution is also restated by [Persoons and Van Mieghem, Phys. Rev. E 114 (2026), 044304](https://doi.org/10.1103/6jqp-bz2r), (5) to (7).
* **Regular graphs with equal rates and equal initial values.** The formula is exact. The 2020 paper says so after its Corollary 3 and credits Van Mieghem (2014). We did not see the 2014 paper.
* **All other networks.** We found no limit formula and no criterion.

## Theorem C and the range of Theorem 3

The estimate of Theorem 3 is repeated, without a lower limit on the initial state, in Theorem 3.7 of [Prasse's thesis (2021)](https://repository.tudelft.nl/file/File_e11675d9-4ede-454c-8eac-832d0d0a516a) and in the text on Fig. 3 of the 2021 paper. [Prasse, Achterberg and Van Mieghem, Phys. Rev. E 105 (2022), 014302](https://doi.org/10.1103/PhysRevE.105.014302), refer to it in Proposition 4. We found no published correction, and no earlier remark that the estimate loses a logarithm for unequal curing rates and vanishing seeds. We have not searched separately for the repair with the largest eigenvalue of $`B-S`$. That the linearised model grows at this rate is standard.

[Keliger, Physica A 644 (2024), 129843](https://doi.org/10.1016/j.physa.2024.129843), shows for a wide class of epidemic models that small initial states lead to the same course up to a shift in time. This is close in spirit. It does not compare the two growth rates.

## Theorem D

Section 6 of the 2020 paper reports in simulations that a time average of the error decreases linearly. Where Theorem 3 applies it bounds every time average at once. For the complete graph with self-infection, the statement on the squared error follows from the exact solution. We found no general theorem with these conclusions.

## Different questions with similar names

* [Persoons, Sensi, Prasse and Van Mieghem, Phys. Rev. E 109 (2024), 034308](https://doi.org/10.1103/PhysRevE.109.034308), pose conjectures on how the prevalence decays, and [Persoons and Van Mieghem, arXiv:2612.34343](https://arxiv.org/abs/2612.34343), prove one at or below the threshold. These are not the Conjecture 1 of this page.
* [Nagy, Horváth and Simon, Electron. J. Qual. Theory Differ. Equ. 2026, No. 10](https://doi.org/10.14232/ejqtde.2026.1.10), study the prevalence on regular graphs and its dependence on the network.

## How we searched

Titles, DOIs, authors and topic words in arXiv, Crossref, OpenAlex, Semantic Scholar, OpenCitations, Europe PMC, Zenodo, DataCite, MathOverflow and OEIS, the authors' publication lists, and public collections of AI-generated mathematics. **Known gap:** OpenAlex reports 33 papers citing the 2020 paper. We could identify 27 of them there. The other six remain unchecked, and not every citing paper was read in full. A repeated query was blocked by a rate limit. We made no separate literature search for 5(f) and 5(g) of [small-seeds.md](small-seeds.md).

## How this work came about

An earlier AI literature search for this project suggested the two-node example and the projection argument. An AI agent (OpenAI GPT-6.3 Astra, via Codex) wrote [proof.md](proof.md), the exact checks and the Lean files. The first AI referee (Anthropic Claude) checked these and wrote Theorems A to D. The second AI referee (Anthropic Claude, separate session) checked those and found the short argument and the repair in [small-seeds.md](small-seeds.md). The AI agent that prepared this page (Anthropic Claude) derived these two again and added parts (a) to (e) of section 5 of that file. The third AI referee (Anthropic Claude, separate session) sketched 5(f) and wrote 5(g) there. One more AI session (Anthropic Claude) completed the first, wrote out the second and tested both. No human has reviewed the mathematics.
