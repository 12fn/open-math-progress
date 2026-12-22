# The Jäschke temperature rule for four or more heat exchangers in series

> **Checking status (22 December 2026): AI-generated, read by two AI referees, no human review.** Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude). The referee read the source paper as text and as page images, recomputed the main numbers with separate programs and found no gap in the proof. The corrections the referee asked for, on wording, credit and practical size, are applied. The AI session that built this page then checked the proof and the quotations once more. The first referee has not read the corrected text. **Re-checked on our other machine by a separate AI session** (also Claude): it read the corrected text, rederived both rules, both examples and the uniqueness proof, and found no mathematical error. Its corrections on scope are applied, and one more AI session recomputed its new examples. It had no network access, so it did not check the quotations or the prior work. Equation (A.12) and the sentences on p. 39 were compared with the paper once more after that. **One file has a weaker status:** the [remark on the logarithmic mean](logarithmic-mean.md) was written by the AI referee and checked by one more AI session. The main examples and the corrected rule are also in Lean.

**For four or more heat exchangers in series, equal Jäschke temperatures need not mark the best split of a flow. In the paper's model, which uses the arithmetic mean of the end temperature differences, a small change makes the rule exact: subtract the sum of all earlier terms, not just the last one.** With the usual logarithmic mean, neither rule is exact in general. The example answers a conjecture of Johannes Jäschke and Sigurd Skogestad (2014) in the negative, by an exact example. The effect on their own example is about 5 parts per million of the cost. For three exchangers the correct formula was already public, in their own patent application of 2013.

**Links:** [proof](proof.md) · [logarithmic mean](logarithmic-mean.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [what Lean proves](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

A cold stream has to be heated. It is split into two branches. On each branch it passes one or more heat exchangers, each fed by its own hot stream. Then the branches join again. How much should go through each branch, so that the most heat is picked up?

At the best split, moving a little flow from one branch to the other gains nothing. Checking this seems to need all flow rates and the size of each exchanger. Jäschke and Skogestad found that a few temperature readings are enough. They combine them into one number per branch, the *Jäschke temperature*, and adjust the split until the numbers agree.

They proved this for one and two exchangers on a branch, and wrote about longer branches (p. 39):

> For $`M_j\ge4`$ we conjecture that the Theorem is true.

Here $`M_j`$ is the number of exchangers in series on branch $`j`$. The theorem assumes, as we do, that the driving force in each exchanger is the plain average of the temperature differences at its two ends (the *arithmetic mean*).

## Example: four against one

Measure temperatures from the cold feed. Every hot stream has heat capacity rate 1, every exchanger has conductance 1, and all heat has the same price. Both branches get flow 1.

| Branch | Hot inlets | Cold outlets | Printed terms | Printed sum | Change of heat per unit of own flow |
|---|---|---|---|---:|---:|
| A | 16, 16, 16, 16 | 8, 12, 14, 15 | 4, 8, 9, 10 | 31 | 12 |
| B | 124 | 62 | 31 | 31 | 31/2 |

The two Jäschke temperatures agree. But B gains more from extra flow than A loses, so moving a little flow from A to B picks up more heat. The rate is $`31/2-12=7/2`$. The split is not the best one.

The printed terms are twice the heat derivative when a branch has one or two exchangers, so 31 should be compared with $`2\cdot12=24`$ on A and $`2\cdot31/2=31`$ on B. Read literally, (16) and (19) also differ from the derivative of cost (14) by this factor $`-1/2`$. A common factor does not affect the equal-temperature rule and is not the error discussed here.

## The correct rule

Let $`T_i`$ be the cold outlet and $`H_i`$ the hot inlet of exchanger $`i`$, measured from the cold feed, with $`T_0=0`$. The paper's terms (18) are

```math
a_i=\frac{T_i-T_{i-1}}{H_i-T_{i-1}}\,(T_i+T_{i-1}-a_{i-1}),\qquad a_0=0.
```

The correct terms subtract the sum of all earlier terms:

```math
A_i=\frac{T_i-T_{i-1}}{H_i-T_{i-1}}\,(T_i+T_{i-1}-S_{i-1}),\qquad S_i=S_{i-1}+A_i,\quad S_0=0.
```

With net prices $`p_i`$, equal sums $`\sum_i p_iA_i`$ on all branches are exactly the condition that no small change of the split changes the cost to first order. The inner sum $`S`$ carries no prices. The rule needs the same readings as before: cold feed, cold outlets and hot inlets.

In the example the terms on A become 4, 8, 7, 5 with sum 24, against 31 on B. So the correct rule sees the difference.

* It holds for any number of exchangers, if the hot inlet differs from the cold inlet at each one ([proof, §2](proof.md#2-exact-marginal-for-any-number-of-stages)).
* The first two terms are the same in both rules. From the third on, the printed term is always too large when heat flows from hot to cold ([§4](proof.md#4-where-the-printed-formula-first-differs-and-in-which-direction)).
* For equal prices, a split that meets the correct condition is the only best one among all splits with positive temperature differences at both ends of every exchanger ([§5](proof.md#5-sufficiency-for-heat-maximization)). Such a split need not exist: with one exchanger per branch, unit conductances and capacity rates, hot inlets 16 and 1 and total flow 2, no admissible split satisfies the condition. For unequal prices the condition can even hold at a locally worst split ([open questions](CONJECTURES.md)).

## Practical size

The effect on the paper's own example is very small. For the data of Table B.6, the printed rule gives a cost of −3938.798 against an optimum of −3938.817, a loss of about 0.02, or 5 parts per million. Both round to the published −3.9388 (thousands). With the logarithmic mean the loss is about 0.60 out of 3917 (0.015%), and the corrected rule still loses about 0.40, because most of that loss comes from the arithmetic-mean approximation. The paper's three main case studies have at most two exchangers per branch and are not affected. In the exact witness above the loss is 0.27% of the heat. The authors' point that the optimum is flat holds in these examples. The correction matters for the theorem, and we make no claim of a significant operating loss.

We also make no claim about any real plant.

## Three exchangers

The problem starts one stage earlier than the conjecture. The paper reports a computer-algebra proof of both theorems for $`M_j=3`$ with constant hot-stream temperatures (pp. 39, 45 and 47). The formula printed there is also incorrect: with three exchangers against one and constant hot temperatures, the printed sums can be 21 and 21 while the heat derivatives are 19/2 and 21/2. So Theorems 2 and 3 need the correction above for $`M_j=3`$ as well. The authors' elimination itself was right. The first line of (A.12) agrees exactly with the corrected formula, and one term is lost when that line is simplified. The cases $`M_j=1`$ and $`M_j=2`$ are unaffected.

The sentence on p. 39 is: "Moreover, we prove the case $`M_j=3`$ for heat exchangers with constant hot stream temperatures (this corresponds to very large hot stream heat capacities)." The numbers are these, with conductance 2/3 everywhere and flow 1 on both branches:

| Branch | Hot temperatures | Cold outlets | Printed terms | Correct terms | Change of heat per unit of own flow |
|---|---|---|---|---|---:|
| A | 16, 16, 16 | 8, 12, 14 | 4, 8, 9 (sum 21) | 4, 8, 7 (sum 19) | 19/2 |
| B | 84 | 42 | 21 | 21 | 21/2 |

Equation (A.12) on p. 47 is quoted in full in the [proof, §4](proof.md#where-appendix-a3-changes-the-coefficient). Write $`T_1,T_2,T_3`$ for the cold outlets and $`H_1,H_2,H_3`$ for the hot inlets. The first line of (A.12) is a long fraction. It equals

```math
\frac{(T_3-T_2)\,(T_3+T_2-a_1-a_2)}{H_3-T_2}.
```

This is the correct third term. The last line is $`(T_3-T_2)(T_3+T_2-a_2)/(H_3-T_2)`$, so $`a_1`$ has dropped out. We see this as one slip in a simplification, after a derivation that was right. We may also have misread the setting. If so, we would like to know.

## What was known, and what is added

**The correct condition for up to three exchangers was already known.**

* **Jäschke and Skogestad, patent application, 2013.** Page 15 of [WO 2013/164472 A1](https://patents.google.com/patent/WO2013164472A1/en) prints a closed formula for three exchangers with equal prices. It is exactly our corrected sum $`A_1+A_2+A_3`$. We proved this identity by computer algebra and in Lean. The general recursion lower on the same page is the one printed in the 2014 paper. The two disagree at three exchangers: for hot inlets 16, 16, 16 and cold outlets 8, 12, 14 they give 19 and 21.
* **Stian Aaltvedt, NTNU specialization project, 2012.** The [program for three exchangers](https://skoge.folk.ntnu.no/diplom/prosjekt12/aaltvedt/Specialization_project_fall2011_SAaltvedt.pdf#page=102) (printed p. 95) uses the same correct formula.
* **Jäschke and Skogestad, 2014.** One and two exchangers, with proof, and the first line of (A.12) for three.

**Others had seen that the rule and the optimum differ a little.**

* **Jäschke and Skogestad, 2014, Appendix B:** splits 0.7141 and 0.7152 for four against one. They write: "The reasons for this discrepancy are the flatness of the optimum and numerical round-off errors".
* **Aaltvedt, NTNU master thesis, 2013,** [Table 6.3](https://skoge.folk.ntnu.no/diplom/diplom13/aaltvedt/masteroppgave_merged_1.pdf#page=41): 64.15% and 70.66% for four against one, again put down to a flat optimum. We could not reproduce these two values from the data in the thesis, and we do not use them as evidence.
* **Daniela Pakšiová, diploma thesis, Bratislava, 2015,** [Table 5.6](https://www.uiam.sk/assets/fileAccess.php?id=1597&type=1#page=44): 0.7530 and 0.8232 for four membrane units against two.

**Added here, as far as we found:** the recursion for any number of exchangers with a proof, the exact counterexample to the conjecture, and the place where the printed general rule departs from the correct one. The search had gaps, and we do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

The rule itself, the idea of using only temperatures, and the discovery that it works are due to Jäschke and Skogestad: [*Optimal operation of heat exchanger networks with stream split: Only temperature measurements are required*](https://doi.org/10.1016/j.compchemeng.2014.03.020), *Computers & Chemical Engineering* 70 (2014), 35–49 ([open copy](https://skoge.folk.ntnu.no/publications/2014/jaschke-hen-paper-cce-morari-issue/impress.pdf)).

## What Lean proves and what it does not

Lean 4 with Mathlib checks, in [Split.lean](lean/Split.lean):

* the heat balances give the temperatures used here,
* the corrected terms give the derivative of heat and cost, for any number of exchangers and any prices,
* both examples above: equal printed sums, nonzero derivative, and heat flowing the right way in every exchanger near the split,
* from the third exchanger on, the printed term is too large,
* the three identities behind the section on three exchangers: the patent formula, the first line of (A.12), and the size of the lost term.

The theorem on the three-against-one example was written by the AI referee and checked line by line by the AI session that built this page. That session wrote the feasibility statement for it and the three identities.

**Not in Lean:** that the formulas are copied correctly from the paper and the patent application, the uniqueness of the best split (§5), equal branch lengths (end of §4), the numbers for Table B.6 (§6), and everything about other means (§7 and the [remark](logarithmic-mean.md)).

## Limits

* The model is the paper's: no phase change of the cold stream, constant heat capacities and conductances, branches that do not influence each other. With the logarithmic mean, neither rule is exact in general.
* We do not know how large the loss can get. Random samples by two AI referees are described in the [open questions](CONJECTURES.md). They are samples, not bounds.
* Both rules describe a best split inside the range where every exchanger has positive temperature differences at both ends. If the best split lies at the edge of that range, neither rule finds it.
* We do not know why Table B.7 lists 0.7152. The printed formulas give 0.7167 with the printed data. We did not see the authors' programs.
* Several later papers could be read only as abstracts. They are listed in [PRIOR_WORK.md](PRIOR_WORK.md#limits-of-the-search).

## Running the checks

From this folder, run `bash verify.sh`. It takes less than a minute and uses no network. It needs Python 3. The second program also needs sympy, and the Lean step needs Lean 4 and a built copy of the Formal Conjectures repository (set `FC` to its folder). Missing parts are skipped with a message.

| Command | What it checks |
|---|---|
| `python3 checks/check.py` | Both examples, the two split intervals for Table B.6 and the first line of (A.12), in exact fractions, from [certificate.json](checks/certificate.json). |
| `python3 checks/mutate.py` | That `check.py` rejects 14 damaged inputs. |
| `python3 checks/independent.py` | A second program that shares no code with the first. It solves the raw heat balances and checks both rules, both examples, (A.12), the patent formula and Table B.6. Its last three parts are in floating point. They cover the losses, the logarithmic mean and the data of the 2013 thesis. |
| `bash lean/run.sh` | The Lean file. |
