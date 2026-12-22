# Prior work and credit

Checked 22 December 2026. We found no earlier determination of the six-team value, no improvement on the published 1/43 example and no upper bound for it. Not finding one is not proof that none exists, and we make no priority claim.

## The source of the question

Richard Hoshino and Ken-ichi Kawarabayashi.

* [*The Linear Distance Traveling Tournament Problem*](https://doi.org/10.1609/aaai.v26i1.8358), Proceedings of the AAAI Conference on Artificial Intelligence 26 (2012), 1770–1778. Problem 3 asks for $`OG_n`$ for $`n\ge6`$. The paper conjectures that the six-team loss is positive.
* [*Generating Approximate Solutions to the TTP using a Linear Distance Relaxation*](https://doi.org/10.1613/jair.3713), Journal of Artificial Intelligence Research 45 (2012), 257–286, also [arXiv:1401.6049](https://arxiv.org/abs/1401.6049). Page numbers here refer to this paper.

These parts are theirs:

* the seven travel profiles and the 295 schedules (Theorems 1 and 2),
* the comparison over all relabelings and the quantity $`OG_n`$ (Section 7),
* the six-team example with 43 against 44, a loss of 1/43 (p. 275),
* the method. Theorem 4 (pp. 274–275) proves zero loss for four teams. It turns schedules into vectors of leg counts and compares them with the library through triangle inequalities and, in the last cases, by averaging library schedules. Our certificates do the same for six teams, with weights found by linear programming.

Problem 1 (p. 276) reads "Determine the value of OGn for n ≥ 6." The text also asks "whether this gap can be made larger".

## The number of six-team schedules

Bas Loyen, Duncan Bart, Florian Richoux and Daan van den Berg, [*The Traveling Tournament Problem: Valid Solutions Are Different Across Instance Sizes*](https://doi.org/10.1007/978-3-032-15635-8_30), IJCCI 2025, Communications in Computer and Information Science (2026), 491–503 ([author copy](https://richoux.fr/publications/loyen2025ecta.pdf)). They count **54,427,728** valid six-team schedules with the first round fixed. Our programs arrive at the same number. We found no comparison with the line library there.

## The heuristic and approximation results

* David Van Bulck, Fan Yang, Dries Goossens and Michael Trick, [*The Traveling Tournament Problem: An Overview*](https://arxiv.org/abs/2609.03612) (September 2026), Section 5.4, lists the 2012 line heuristic and notes that no approximation ratios are provided. It does not mention $`OG_6`$ or Problem 1, and gives no six-team value. **Our result does not fill that gap**, because it concerns the full library and not the heuristic.
* Jingyang Zhao and Mingyu Xiao, [AAAI 2023](https://doi.org/10.1609/aaai.v37i10.26433), and Zhao, Xiao and Chao Xu, [MFCS 2022](https://doi.org/10.4230/LIPIcs.MFCS.2022.83), prove approximation guarantees that include cities on a line. They compare costs on the line itself. Here the line schedules are used on other metrics, where their relative costs change.
* Zhao and Xiao, [arXiv:2308.14124](https://arxiv.org/abs/2308.14124), prove hardness of approximation as the number of teams grows. That is a different question.

## How we searched

We searched by title, author, paper number, "LD-TTP", "optimality gap", "OG6" and the numbers 1/43, 1/28, 9/193, 202/193, 1544, 1616 and 54,427,728. The sources were arXiv, OpenAlex, Crossref, OpenCitations, Semantic Scholar, DataCite, Zenodo, OEIS, MathOverflow, GitHub and several public lists of AI-generated mathematics. We went through the records of all works listed as citing either 2012 paper, but did not read all of them in full. GitHub's code search needs a login, and some sites blocked direct access. Private or very recent work can be missing.

## How this work came about

This extends an earlier literature check made in this project. An earlier computer search in this project had found a metric with library cost 174 and optimum 168, a loss of 1/28. That example, the search with a fixed first day and the linear programming approach come from that step. The verifier recomputes both numbers, and also the paper's 44 and 43. The search program here is adapted from the earlier one, and the verifier shares no code with it. The AI referee found the three-pairs example and the loss of 3/43 for the procedure of Section 6.
