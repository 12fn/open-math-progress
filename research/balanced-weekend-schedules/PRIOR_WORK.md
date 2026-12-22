# Prior work and credit

Checked 22 December 2026. We found no earlier answer to Problem 3 and no earlier bound of the form $`n^2/4`$. Not finding one is not proof that none exists, and we make no priority claim.

## The source

Richard Hoshino, *A Recursive Algorithm to Generate Balanced Weekend Tournaments*, Proceedings of the AAAI Conference on Artificial Intelligence 32(1), 2018, pp. 6195–6201, [doi:10.1609/aaai.v32i1.12076](https://doi.org/10.1609/aaai.v32i1.12076), [open-access PDF](https://cdn.aaai.org/ojs/12076/12076-13-15604-1-2-20201228.pdf). What is known from this paper:

* The model with its five rules, motivated by a Canadian university soccer league (p. 6196), and the measure of total deviation (p. 6201).
* Schedules for every even $`n\ge8`$, built by recursion from schedules for 8, 10 and 12 teams, and none for $`n\le6`$.
* The upper bound $`7n^2/4`$ for the total deviation, for all even $`n\ge8`$, and an upper bound $`n^{1+1/p}`$ for the $`p`$-norms with $`p\ge2`$.
* The proof that total deviation zero is impossible. The paper gives no positive numerical lower bound.
* The conjecture, in the introduction, that the upper bounds "are close to optimal". So quadratic growth was expected. Theorem 1 confirms it for the total deviation, and Theorem 3 shows that the constant can be lowered from $`7/4`$ to $`1/4`$.
* The total 32 for the 8-team schedule is stated there. The totals 164 and 248 for 10 and 12 teams are what we compute from Tables 10 and 11.

## Works that cite the paper

Citation indexes list two. Both are about Swiss-system chess tournaments, and neither treats weekend schedules. In the text of the first, Hoshino appears only as background: Führlich, Cseh and Lenzner, [*Improving Ranking Quality and Fairness in Swiss-System Chess Tournaments*](https://doi.org/10.1145/3490486.3538298) (2022), and Sauer, Cseh and Lenzner, [the later article](https://doi.org/10.1515/jqas-2022-0090) in the *Journal of Quantitative Analysis in Sports* (2024).

## Related work on other measures

* **Bahar Milani**, [*Structural Deviation Spectra and Budget-Constrained Optimization in Partially Mirrored Traveling Tournaments*](https://doi.org/10.5281/zenodo.25007970), Zenodo, 9 December 2026. This archive also compares the two halves of a season pair by pair. It counts the pairs whose place differs, whatever the distance, and allows up to three home or away games in a row, so the weekend rule is absent. The literature check found that none of its 1,920 published eight-team schedules satisfies the weekend rule. It contains no lower bound for the measure used here.
* **Zeng and Mizuno** study the smallest gap between two games of the same pair together with the number of breaks, in [2012](https://doi.org/10.1016/j.cor.2011.10.004) and [2013](https://doi.org/10.1142/S0217595913400083). Only the abstracts were read.
* **[RobinX](https://robinxval.ugent.be/RobinX/threeField.php)**, a classification of scheduling problems, has constraints on the gap between two games of a pair. If a season is split in halves and each missing slot costs one, the total shortfall below the ideal gap is half of Hoshino's total deviation. No bound for it under the weekend rule was found.

## How we searched

AI agents searched several times, partly starting from each other's leads, for the paper, its title variants, its problem number, the key terms and the claimed bounds. They used arXiv, Crossref, OpenAlex, Semantic Scholar, OpenCitations, DataCite, Zenodo, OEIS, MathOverflow, GitHub and several public collections of AI-produced mathematics. The author's publication list shows no later paper on the problem. A copy of the paper on the author's page still asks the same question.

## How this work came about

An earlier step of this project counted, for every odd slot, the pairs that have met in one half and not yet in the other. This gives $`n(n-2)/8`$. The even slots give the same amount again. The signed sum in [proof.md](proof.md) captures both and is what Lean checks. The AI referee pointed out the conjecture on p. 6196, computed the size at which the construction starts, and found the best schedules for 8 and 10 teams. A second AI agent, which also prepared this page, closed the gap for 10 teams and added the statement on single pairs.

## Limits of the search

* Some services refused requests or were rate limited, among them OpenAlex, GitHub and MathOverflow.
* The results in [extension.md](extension.md) were found after the search. The search looked for known minima at small sizes only in passing. Nobody has searched for the statement on single pairs.
* Work that is not indexed, or that uses other names, would be missed.
