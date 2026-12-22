# Emergency inventory orders: when to stop the search

> **Checking status (22 December 2026): AI-generated, read by two AI referees, no human review.** The first counterexample was written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude). The referee found the counterexample correct and asked for corrections, all applied since. **Re-checked on our other machine by a separate AI session** (also Claude): it read this version, reproduced the counterexamples with its own programs, and found no error. It worked offline and did not compare the quotations with the paper. **Who wrote what:** the seven counterexamples from the paper's tables, the unbounded loss, the always-correct rule and the case with lead time were written by the first referee, checked by the AI agent that built this page, also Claude, and then read by the second referee. That agent also wrote the proof for the other 273 table rows. The second referee read that program, reran it, and reproduced all 280 first stops with a separate floating-point program. **Lean checks only the small second example,** see [below](#what-lean-proves-and-what-it-does-not).

**A shop looks for its best stock level by trying 1, 2, 3, … and stopping when the cost first rises. For a model with emergency orders, two researchers conjectured that this finds the optimum. It does not always.** A row of their own Table 7 is a counterexample: the search stops at level 9 with cost 49.3993, while level 23 costs 49.2682. The tables in the paper are not at fault. They print the correct optimum in this row, and the correct lowest cost wherever we checked. The problem is the stopping rule, not their numbers.

**Links:** [proofs](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proof](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

A shop sells one product. Customers come at random and buy one unit each. If the shelf is empty, the sale is lost. The regular supplier breaks down at random and recovers at random. At the moment it breaks down, the shop may place one emergency order elsewhere, at a higher price.

The shop follows four numbers:

* **Regular orders:** when stock falls to $`s_1`$, fill up to $`S_1`$.
* **Emergency orders:** when the supplier breaks down and stock is at most $`s_2`$, fill up to $`S_2`$.

For each $`S_1`$, let $`F(S_1)`$ be the lowest long-run cost over the other three numbers. The rule raises $`S_1`$ step by step and stops at the first $`S_1`$ with $`F(S_1+1)\ge F(S_1)`$.

**What goes wrong.** The curve $`F`$ can have two valleys. With a small $`S_1`$ the shop leans on emergency orders and fills up well beyond $`S_1`$ each time. With a large $`S_1`$ the regular orders carry the load. The search can settle in the first valley while the second is deeper.

## Exact statements

The source is Saeed Poormoaied and Ece Zeliha Demirci, [*Analysis of an inventory system with emergency ordering option at the time of supply disruption*](https://doi.org/10.1007/s00291-021-00636-x), *OR Spectrum* 43 (2021), 1007–1045, §3.4, Conjecture 1 (p. 1020). Orders arrive at once in this part. The model is written out in [proof.md, §1](proof.md#1-model-and-rule).

### The headline example

Customers come at rate $`\lambda=5`$. The supplier fails at rate $`\mu=1/2`$ and recovers at rate $`\nu=1`$. Holding costs $`h=1`$, a lost sale $`b=100`$. The fixed fees are $`K_o=10`$ (regular) and $`K_e=30`$ (emergency), and a unit costs 5 from either source.

| Search | Stops at $`S_1`$ | Cost | Policy $`(s_1,S_1,s_2,S_2)`$ |
|---|---|---|---|
| all policies together | 9 | 49.399324 | (0,9,13,25) |
| only $`S_2\le S_1`$ | 24 | 49.294199 | (0,24,12,24) |
| only $`S_2>S_1`$ | 9 | 49.399324 | (0,9,13,25) |
| **true optimum** | | **49.268242** | **(0,23,12,25)** |

The paper says that the cases $`S_2\le S_1`$ and $`S_2>S_1`$ need to be optimized separately. So one could read the rule as two searches. In this row two searches miss the optimum as well, though only by 0.05%. The optimum is the policy that the paper's Table 7 prints, at 49.27.

### How often in the paper's own tables

Tables 5 to 8 cover 280 parameter sets. **The joint search stops wrongly in exactly 7 of them,** with losses from 0.27% to 8.52%. In the other 273 it finds the optimum. [All seven are listed here.](proof.md#3-counterexamples-in-the-papers-own-table-7) Two separate searches still fail in three of the seven, by 0.002%, 0.05% and 0.21%.

### A small example, checked in Lean

Take $`\lambda=h=c_o=1`$, $`\mu=\nu=1/10`$, $`b=50`$, $`K_o=4`$, $`K_e=29`$, $`c_e=8`$, where $`c_o`$ and $`c_e`$ are the prices per unit. The search stops at 5, with

```math
F(5)=\frac{22515179154640530415}{1258596749354422621}\approx17.889113 .
```

The policy $`(0,11,7,13)`$ costs about 17.804574, and the optimum is 17.765296 at $`(0,13,7,13)`$. **This example does not cover separate searches:** the one over $`S_2\le S_1`$ stops at 13, which is optimal.

The authors also conjecture that $`F`$ is convex. Both examples refute that too.

### Which reading each example covers

| Reading of the rule | Headline row | Small example |
|---|---|---|
| All policies of the paper's problem (P) together | fails, stops at 9 | fails, stops at 5 |
| The two cases searched separately, better one kept | **fails** | finds the optimum |
| Also requiring $`s_2\le S_1`$ | fails, stops at 12 | fails, stops at 6 |
| Also requiring $`s_1\ge1`$ | fails, stops at 10 | fails, stops at 6 |

### How bad it can get

**There is no upper limit on the loss** of the joint search. For suitable parameters the cost at the stop is as many times the optimum as you like ([theorem and proof](proof.md#5-the-loss-has-no-upper-limit)). These parameters are extreme: cheap storage, very costly lost sales. In a less extreme example the stop costs 4.2596 and the optimum 1.6226. We have no such theorem for two separate searches.

### A rule that is always right

Compare the best cost so far with the least cost of an easier problem that covers *all* larger values of $`S_1`$ at once. Stop when the easier problem is no cheaper. ([Definition and proof](proof.md#6-a-stopping-rule-that-is-always-right).)

* **Proved:** when this rule stops, it has the optimum. This holds even if only a lower bound for the easier problem is known.
* **Proved:** it does stop, if the easier problem is solved exactly.
* **Not proved:** that our program always stops. It uses a rounded bound. It stopped in every case we ran, at most two levels past the best $`S_1`$ in the seven rows.

### Regular orders that take time

Conjecture 1 is stated for orders that arrive at once. In §4 the authors repeat the convexity conjecture for regular orders that take an exponential time. **That fails as well,** at a row of their Table 10: $`F(35)<F(36)`$, but their printed optimum $`(22,41)`$ costs 60.0197 and every $`F(1),\dots,F(35)`$ is above 60.18 ([proof](proof.md#7-regular-orders-that-take-time)). Constant lead times were not studied.

## Why it works

To show that a policy is cheaper, one computes its cost. The harder part is to show that *no* policy with $`S_1=9`$ or $`10`$ does better than claimed, although $`S_2`$ has no upper limit.

For this we attach a number to every state (stock level, supplier on or off). Averaged over the long run, these numbers cancel. So if "cost rate plus expected change of the number" is at least $`g`$ in every state and for every emergency decision, every policy costs at least $`g`$. The numbers are chosen constant above some stock level, so a finite check covers all $`S_2`$. The check uses whole numbers only, with no rounding error.

## What Lean proves and what it does not

Lean 4.33.1 with Mathlib proves that in the **small example** the first stop is 5 and is not optimal, for problem (P) with all policies together. It uses only the three standard axioms. The model there is the set of balance equations for the long-run fractions of time. That these describe the random process is argued [on paper](proof.md#2-how-one-bound-covers-all-policies).

Lean does not cover the headline row, the 280 table rows, the optimum of the small example, the unbounded loss, the always-correct rule or the lead-time case. Those rest on exact Python programs and written proofs.

## Credit

* **The model, the formulas, the tables and the conjecture** are Poormoaied and Demirci's. For their computations they describe an enumeration up to a cap that is raised until it no longer matters. Our result is consistent with that and with their printed optima.
* **That inventory costs can have several valleys is not new.** Arts, Basten and van Houtum (2016) show it for repairable parts with the expediting optimized. Czerniak and coauthors (2021, 2023) saw it in simulations with supply disruptions. Schmitt and Snyder (2012) report a cost that is not always convex.
* **What we did not find earlier:** a failure of this stopping rule in this model.
* **The referee** found the headline row, the unbounded loss, the always-correct rule and the lead-time example.

We do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* We do not say when the authors' rule is safe. In their 280 parameter sets it fails only for $`b=100`$, $`K_o=10`$, $`\nu=1`$ and $`\mu\ge1/4`$.
* The result about the other 273 rows concerns the joint search, not two separate searches.
* For exponential lead times we proved one row only. That none of the other 34 rows of Table 10 fails is the referee's numerical finding.
* The always-correct rule is stated only for orders that arrive at once.

## Running the checks

Lean must be on the path. **Put `$HOME/.elan/bin` on PATH first** if you installed it with elan:

```sh
export PATH="$HOME/.elan/bin:$PATH"
bash verify.sh
```

The Python programs need only Python 3.9 or newer. The Lean step also needs a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. Without Lean the script says that this step was skipped.

| Command | What it checks |
|---|---|
| `python3 checks/check.py` | The certificate of the small example, in whole numbers. |
| `python3 checks/mutate.py` | That seven damaged certificates are rejected. |
| `python3 checks/check_zero_lead.py` | The seven table rows, the optimum of the small example, the readings, the large losses and the always-correct rule, exactly. |
| `python3 checks/check_lead_time.py` | The lead-time example, with bounds in whole numbers. |
| `bash lean/check.sh` | Compiles the Lean files, compares the axioms, and confirms that two altered inputs fail. |
| `bash verify.sh` | All of the above, in a few minutes. |

`checks/prove_tables.py` proves the statement about all 280 parameter sets. It takes several minutes more and is not part of `verify.sh`. Its output is in [tables.log](checks/tables.log). `check.py`, `mutate.py`, `make_certificate.py` and the Lean files are the writer's. The other programs in `checks/` are the page builder's. The referee's programs are in `audit-opus/`; some need numpy or a C++ compiler, and they are not part of `verify.sh`.
