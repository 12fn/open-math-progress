# Who gets the vaccine first, in a model with a very infectious disease

**This is about the equations of a mathematical model. It is no advice on vaccination.**

## In short

There is vaccine for only a part of a population. The vaccine is **leaky**: it lowers the risk at every contact, here by 80 %, but it does not protect completely. The population consists of groups. Some groups have many contacts, others have few. Which division of the vaccine leads to the **fewest infections** in the whole epidemic?

How infectious the disease is, is measured by a number called **R0**. It is the average number of people that one infected person infects at the very beginning.

N. Gavish and G. Katriel found a surprising answer for very large R0. One should begin with the groups that are **least** exposed, and fill one group after the other. In the groups with many contacts nearly everybody gets infected sooner or later, vaccine or not, so there the vaccine is of little use. They proved that this rule is nearly the best one, and conjectured that for large R0 it is **exactly** the best one.

- **This is true if every group is exposed and no two groups are equally exposed.** Then the rule is the only best one, for any number of groups, as soon as R0 is large enough.
- **If two groups are equally exposed,** the rule has to break the tie: it fills one of them first. This **can fail**. Sometimes it is better to divide the vaccine equally.

This is a boundary case of the rule. Even there the rule is nearly the best one, as Gavish and Katriel proved.

**Status.** Draft. The proofs are by hand, and the main statements are also proved in Lean 4 ([lean/](lean)). No peer review, no human expert. Details are [below](#status).

## Two small examples

### Three groups, all different

This is the first example of Gavish and Katriel. Group 1 has 25 % of the people. Group 2 has 50 %, with twice as many contacts per person as group 1. Group 3 has 25 %, with four times as many. There is vaccine for 40 % of all people. The table shows how many people are infected in the whole epidemic.

| R0 | first the group with most contacts | first the group with fewest contacts |
|---|---|---|
| 3 | 29.9 % | 59.2 % |
| 5 | 72.0 % | 71.3 % |
| 10 | 93.4 % | 82.8 % |
| 20 | 99.0 % | 92.8 % |

For a small R0 the first column is better. For a large R0 the second column is better, and then it is the best of all divisions. In between, for example at R0 = 5, a third division is better than both.

### Two groups, equally exposed

Two groups of the same size meet only each other, never themselves. There is vaccine for half of all people. The rule gives everything to one group.

| R0 | everything to one group | half to each group |
|---|---|---|
| 3 | 44.6 % | 53.9 % |
| 4 | 68.2 % | 67.5 % |
| 6 | 83.9 % | 80.6 % |
| 10 | 93.2 % | 92.1 % |
| 20 | 99.1 % | 99.0 % |

For a large R0 the equal division is better. The gain is small, but it never disappears: we prove that for every R0 from 18 on the equal division is the only best one. The reason: people who escape infection also protect those they would have met. Here these are the members of the other group. So it helps to have such people in both groups.

If the two groups meet themselves more often than each other, it is the other way round, and the rule is right again.

## Calculate it yourself

```sh
python3 allocation.py          # the two tables
python3 allocation.py search   # the best division of the first example, for several R0 (about 15 seconds)
```

Python 3 is enough. You can change the sizes and the contacts at the top of the program.

## How the proof works

1. **Look at those who escape.** For a large R0 nearly everybody is infected. The few who escape are nearly all vaccinated. In a group with the exposure index e, their part is about exp(−0.2 · b · e), where b grows with R0. So a dose is worth much more in a group with a small e.
2. **Everything else is smaller.** Move some vaccine from one group to another. Then the epidemic changes a little everywhere, and this acts back on all groups. We show that this feedback is much smaller than the gain in step 1, for all divisions of the vaccine at the same time. So every move towards a less exposed group helps. Hence the best division fills the groups in the order of e.
3. **Equal groups.** If two groups have the same e, step 1 does not decide, and the small feedback of step 2 becomes important. It depends on who meets whom. We calculate it, and it tells which division is best.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 6 pages. **Start here.** Section 2 has the proof of the conjecture for distinct indices, Sections 3 and 4 treat equal indices |
| [allocation.py](allocation.py) | The small calculator |
| [check/run.sh](check/run.sh) | Runs all checks and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/check.py](check/check.py) | Tests both theorems on random models in high precision, and the examples with rigorous bounds. It also notices planted errors |
| [lean/](lean) | The proof in Lean 4, with its own check |

## Check it yourself

```sh
sh check/run.sh        # about a minute, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. If something is wrong, the script stops with a line `CHECKS FAILED` and a non-zero exit code. It checks:

- Theorem 1 and the inequalities of its proof, on 150 random models with 2 to 5 groups. No other division is better than the rule. The opposite order is always worse,
- Theorem 5, the calculation for equally exposed groups, on 56 random models. The error goes to 0 as it should, and a wrong formula is noticed,
- the example with two groups, with interval arithmetic, which includes all rounding errors,
- the example of Gavish and Katriel: the order changes between R0 = 5.7 and R0 = 5.8, as in their Figure 1,
- that the tables on this page and in the paper agree with the calculation.

These are tests. **The proofs do not depend on any program.**

## What it does not say

- It says nothing about real vaccination. The model leaves out severe illness and death, vaccine that lowers the spread by those who are infected, changes of behaviour, and much more.
- "Large R0" can be very large. For the first example our proof needs R0 of about 51, but the calculation shows the best division from about 5.8 on. If two groups are nearly equally exposed, the necessary R0 can be as large as you like.

## Credit and prior work

- **The model, the rule and the conjecture:** N. Gavish, G. Katriel, *Optimal vaccination at high reproductive numbers: sharp transitions and counterintuitive allocations*, Proc. R. Soc. B 289 (2022), 20221525, [arXiv:2202.03909](https://arxiv.org/abs/2202.03909). On page 7 of version 1: "Conjecture 1. For sufficiently large R0 the optimal allocation v_optimal solving (2) coincides with the asymptotic allocation v* given by (3)." They proved it for two groups that differ in their susceptibility only.
- **What equal indices mean there:** Theorem 1 of that paper numbers the groups "without loss of generality" so that e_1 ≤ e_2 ≤ … ≤ e_n. So equal indices are allowed, and formula (3) names one division for each numbering. We show that for large R0 every best division still solves the simpler linear problem from which the authors derive (3).
- **The closest later work we found:** E. Kisdi, *Optimal vaccination strategies for imperfect vaccines and variable host susceptibility*, J. Theor. Biol. 594 (2024), 111899, [doi:10.1016/j.jtbi.2024.111899](https://doi.org/10.1016/j.jtbi.2024.111899). It treats people who differ in their susceptibility, and vaccines of many kinds. It may contain the case of our Theorem 1 in which the groups differ in nothing else. We have read only the abstract.
- **Other limits:** M. J. Penn, C. A. Donnelly, *Asymptotic analysis of optimal vaccination policies*, Bull. Math. Biol. 85 (2023), 15.
- **The paper of Gavish and Katriel in Lean 4:** Google DeepMind, [formal-papers-2022](https://github.com/google-deepmind/formal-papers-2022), folder `arxiv/2202.03909`. It states the conjecture as open.

**What we have not read** for this work: the paper of Kisdi, apart from the abstract; the main text of Gavish and Katriel as printed in the journal, which may differ from version 1 on arXiv; the complete paper of Penn and Donnelly, which we only searched for the conjecture; and the Lean files of Google DeepMind, of which we know only the description.

**What the searches found.** On 23 December 2026 the list of citing papers in Europe PMC was looked through, and DataCite, zbMATH and the web were searched, with few queries. No proof of the general case was found. On arXiv we looked at the titles of the 13 papers whose abstracts mention a vaccine, optimal, allocation or prioritization, and the reproduction number. Crossref was not searched. We make no claim to be the first. If you know of earlier work, please open an issue.

## Status

- **The proofs** were found by an AI session.
- **Another AI session refereed them.** It found no gap. It gave a shorter proof of the main theorem and an elementary proof for the example with two groups, and it asked us to say clearly what remains true for equal indices.
- **When the paper was written,** the wording of the conjecture was compared with the paper of Gavish and Katriel, and every step was proved again from the beginning. No step failed. The proofs of Theorem 5 and Proposition 6 were replaced by simpler ones, and the number 18 in Proposition 6 is new.
- **A third AI session refereed the text of the paper and these new versions,** and compared the quotations with the paper of Gavish and Katriel. It found no gap in the proofs. It asked for small corrections, which have been made: among them that every group must be exposed, and one rounded number.
- **Lean:** Theorem 1 and the example with two groups (Proposition 4) are proved in Lean 4 with Mathlib, with the three standard axioms only. Theorem 5 and Proposition 6 are proved on paper only. Details are in [lean/README.md](lean/README.md).
- No peer review, no human expert.

## Use of AI

The proofs, the programs, the Lean files, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Gavish and Katriel for the model, the rule and the conjecture.

## Licence

Programs, Lean files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
