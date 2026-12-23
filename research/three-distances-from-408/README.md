# One circle of plots balanced at distances 1, 2 and 3, for every number of treatments from 408

> **Checking status (23 December 2026): AI-generated, read by two AI referees, no human review.** The proofs and the original programs were written by an AI agent (Anthropic Claude, Opus). One fresh AI referee (also Claude Opus, in a separate session) read them, wrote its own checkers and built all the explicit circles again. It found no error in the mathematics and asked for corrections to the text, which have been applied. A separate AI audit looked for prior work. That referee has not read the corrected text, nor the checkers as rearranged for this page. A second fresh AI referee (also Claude Opus), working on our other machine, has read both. It checked all rows, joins and plans with its own programs, turned each of the 51 plans into a full circle and counted it, and built 22 of the 4138 explicit circles again. It ran the default checks, not the full ones. **Nothing here is proved in Lean.**

**Such a circle exists for every number of treatments n ≥ 408.** [Our earlier bound](../circular-designs-every-distance/README.md) was 1,700,000. From 17 on, exactly 306 numbers remain open for us: 40, 42, 44 to 242, 244 to 272, 274 to 288, 291 to 305, 308 to 322, 327 to 339, 382 to 390, and 399 to 407. The proof depends on a computer in an essential way: on listed rows, on one listed circle of order 243, on 51 finite "plans", and on 4138 circles that were built and counted. The result is about **one** circle. Collections of circles with the same balance have long been known (perfect Mendelsohn designs).

**Links:** [proof](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [referee report](audit/AUDIT.md) · [companion page: every distance](../circular-designs-every-distance/README.md) · [companion page: small orders](../three-distance-circular-designs/README.md)

## In plain words

You want to compare $`n`$ treatments on plots that lie in a circle. A plot may be affected by the treatment on the plot next to it. So a fair plan lets every treatment follow every other treatment equally often. If effects reach further, the same should hold for second and third neighbours.

The shortest circle of this kind that never pairs a treatment with itself has $`n(n-1)`$ plots. Then each ordered pair of different treatments occurs exactly **once** as (plot, next plot), exactly once as (plot, second plot along), and exactly once as (plot, third plot along).

**Example (17 treatments, from the source paper).** Name the treatments $`*,0,1,\ldots,15`$. Start with these 17 plots:

```text
* 0 2 11 12 9 15 6 11 14 12 0 11 5 1 9 8
```

Append the same row with 1 added to every number, then with 2 added, and so on up to 15. Count modulo 16 and leave $`*`$ alone. The result is a circle of 272 plots. A script checks all three distances (`checks/check_rows.py`).

Aldred, Bailey, McKay and Wanless published this example in 2014. They asked which other numbers of treatments allow it.

## Exact statement

A *circle of order $`n`$* is a circular word of length $`n(n-1)`$ on $`n`$ letters in which every ordered pair of different letters occurs exactly once at distance 1, exactly once at distance 2 and exactly once at distance 3.

**Theorem 1.** For every integer $`n\ge408`$ there is a circle of order $`n`$. ([proof](proof.md))

The source is Aldred, Bailey, McKay and Wanless, [*Circular designs balanced for neighbours at distances one and two*](https://doi.org/10.1093/biomet/asu036), *Biometrika* 101 (2014), 943–956 ([open copy](https://users.cecs.anu.edu.au/~bdm/papers/CircularDesigns.pdf)). After the example of order 17 they write on p. 949:

> It remains an open question as to what other examples of this type exist.

| order | one circle for distances 1, 2, 3? | source |
|---|---|---|
| 2 to 5 | impossible, already for two distances | exhaustive search by Aldred, Bailey, McKay and Wanless |
| 6, 7, 8 | impossible | our exhaustive computer searches, [companion page](../circular-designs-every-distance/README.md#what-is-known-and-what-is-not) |
| 9 to 16 | open, not studied here | |
| 17 | yes | Aldred, Bailey, McKay and Wanless |
| 18 | yes | follows from public tables, see [prior work](PRIOR_WORK.md) |
| 19 to 33, 243 | yes | our [earlier page](../three-distance-circular-designs/README.md) |
| 34 to 39, 41, 43 | yes | rows found by computer, this page |
| 273, 289, 290, 306, 307, 323 to 326, 340 to 381, 391 to 398 | yes | circles built by computer, this page |
| the 306 orders listed above, all below 408 | open as far as we know | |
| every order from 408 | yes | Theorem 1 |

## Why it works

* **Start with many small circles.** Divide the treatments into groups. A classical design splits the pairs from different groups into small blocks, so that each pair lies in exactly one block. Each block gets a small circle of 17 to 39 treatments.
* **Cut and reconnect.** Cut many circles at the same time and join the ends in another order. If the cuts are chosen well, the pairs lost at one cut come back at another, at all three distances at once. So the balance is kept.
* **Attach the groups.** The pairs inside a group still need their own circle, and these circles must be joined to the rest. Twelve cuts, given by one small table, attach one or two of them. A *plan* is a finite list of such cuts that attaches all of them. The point is that one plan serves infinitely many group sizes, because it lives in a small part of the design that looks the same every time.
* **Climb.** Out of known circles for group sizes up to $`t`$, a plan makes circles for about $`17t`$ to $`36t`$ treatments. These ranges overlap from 23,697 on. Below that, a program goes through all orders one by one, starting from 4138 circles that were built directly.

## What is computed, not proved on paper

Each item is checked by a program in `checks/`, and [proof.md](proof.md) names the place where it is used.

* **Rows:** 282 rows of orders 17 to 39, 41 and 43, and one circle of order 243.
* **Joins:** 67 permutations, one for each of 67 field sizes.
* **Plans:** 51 files in `checks/plans/`. These are exactly the 51 plans of the table in proof.md.
* **Explicit circles:** `checks/logs/` lists 4138 orders with their parameters, in 4633 lines, because 495 orders were built twice. These are records of circles that were built and counted, **not the circles themselves**. One circle for each order makes about 30 billion plots, too many to store here. `verify.sh full` builds and counts a circle for every one of the 4138 orders again.
* **The list:** a program computes which orders up to 60,000 are reached, and tests the steps for all larger orders.

## Credit

* **The question, the case of two distances, the development of one row and the example of order 17** are due to R. E. L. Aldred, R. A. Bailey, B. D. McKay and I. M. Wanless.
* **The general plan** of putting a cycle on every block of a group divisible design, joining these cycles into one and filling the groups by recursion was used by Y. M. Chee, S. Ling, Y. Tan and X. Zhang for universal cycles of coverings by triples ([*Math. Comp.* 81 (2012), 585–603](https://doi.org/10.1090/S0025-5718-2011-02473-7)). Our switch does this for ordered pairs at three distances.
* **Transversal designs, their truncation and recursion over groups** are standard and go back to R. M. Wilson's work.
* **The cutting rule, the join and the counter** are from our [earlier page](../circular-designs-every-distance/three-distances-explicit.md). They are proved again here.
* **What this page adds:** the switch with 12 cuts, the plans, the induction, the rows of orders 34 to 39, 41 and 43, the explicit circles, and with them the bound 408.

We found no earlier proof. One related paper, by [Xiande Zhang](https://doi.org/10.1002/jcd.21711) (2020), treats "k-difference sequences". We could not read it, so we cannot exclude an overlap. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* "Open" means that our constructions and the sources we know do not reach the order. It does not mean that a circle is unlikely there.
* We say nothing about orders 9 to 16.
* No part of this page is in Lean.
* The circles are long. For $`n=408`$ there are 166,056 plots, and for $`n=17`$ there are 272.
* We make no statistical claim. We do not say that these circles are good designs for a real trial, and we give no advice about patients.

## Running the checks

From this folder, run `bash verify.sh`. It needs Python 3 with numpy, bash and a C++17 compiler, and no network. It took about two minutes on four cores of our machine, with less than 1 GB of memory. `bash verify.sh full` also builds and counts all 4138 explicit circles again. That took 30 minutes on the same four cores (1.8 hours of processor time), again with less than 1 GB, and all 4138 circles passed. Variables: `PYTHON`, `CXX`, and `JOBS` for the number of circles built side by side.

| Command | What it checks |
|---|---|
| `python3 checks/check_rows.py` | Develops all 282 rows and counts every pair at the three distances. |
| `python3 checks/check_joins.py` | The 67 joins and the table of the 12-cut switch. |
| `python3 checks/check_plans.py` | Conditions 1 to 5 for the 51 plans. With `--self-test`: that 30 damaged plans are rejected. With `--no-reverses`: that 23 of the 51 plans need reversed circles. |
| `python3 checks/ranges.py` | The exact list of 306 open orders and all steps for larger orders. With `--without 408`: that the list is rejected if this explicit order is missing. |
| `python3 checks/ranges_naive.py` | The list again, up to 24,000, in another way. |
| `python3 checks/tail_check.py` | The intervals for large orders, up to $`10^{15}`$. |
| `checks/count.cpp` | Counts a finished circle from the definition. It shares no code with the builders. |
| `checks/explicit/explicit.sh` | Builds the explicit circles, one order or all, and passes each one to `count`. |
| `python3 checks/sample.py` | Builds one full circle exactly as in the proof of Proposition 2. |
| `bash verify.sh` | All of the above, with nine explicit circles, three circles by Proposition 2 (orders 4486, 7509 and 8126), and damaged inputs. |

The builder uses a random shuffle from the C++ standard library. With another library it may find other circles. That does no harm, because each circle is counted.

`search/` has the programs that found the rows and the plans. The proof does not use them.

`audit/programs/` has the referee's own programs, and `audit/logs/` their output. Their file paths were changed to fit this page and nothing else. The logs were made with the draft, which had three more plans that are not used. `planref.py`, `joins67.py`, `switch_table.py` and `reach.py ../logs/ref_*.txt` run from that folder. `counter3.py` also needs the companion page next to this one. `plant.py` was written for the earlier version of `check_plans.py`.
