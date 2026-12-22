# Three page types and two shared slots give a ratio of 5

> **AI-generated, read by two AI referees, no human review.** 22 December 2026. Claude Opus checked an earlier draft of the main proof and the Lean files. **Re-checked on our other machine by a separate AI session** (also Claude): it read this version of the proofs, wrote its own programs, and found no error. It had no network access and did not check sources or quotations. The [bypassing extension](bypassing.md) was written by the referee and checked by one more AI session. The [stronger two-type calculation](two-types.md) is by that second session. The referee on the other machine recomputed both of its bounds with separate programs.

A computer has five places to keep pages close at hand. Three are reserved, one each for red, blue and green pages. The other two slots can hold any colour. Each colour has at least two possible pages. Every missing page must be stored, and pages already in memory cannot move to another slot. How much does it cost to make replacement decisions without knowing what comes next?

**For three types and two shared slots ($`n=2`$), the best deterministic guarantee is 5.** A rule that sees requests one at a time can keep its number of misses within five times the minimum possible with foresight, plus five. No smaller factor works, even with any fixed head start. [Epstein and van Stee](https://math.haifa.ac.il/lea/calcache.pdf#page=4) reported bounds of **4.35 to 6**. With two types and one shared slot ($`n=1`$), the answer **3** was already known from [Brehob, Enbody, Torng and Wagner (2003)](https://doi.org/10.1023/A:1022989909868).

[Proof](proof.md) · [Prior work and credit](PRIOR_WORK.md) · [Open questions](CONJECTURES.md) · [Lean scope](lean/faithfulness.md) · [Referee report](audit-opus/AUDIT.md)

## The rules

* A **dedicated slot** holds one page of its own type. The **companion cache** is the pool of shared slots, each able to hold one page of any type.
* Both players start empty. A page already present gives a free hit. A missing page costs one fault. Load it into one compatible slot, replacing whatever is there.
* **Bypassing** means paying for a miss and using the page without storing it. **Rearranging** means moving resident pages between slots for free. Both are forbidden for both players in the main result.
* An online rule is deterministic if the history fixes its next action. A factor $`r`$ works if the rule always incurs at most $`r`$ times the fewest faults possible with full knowledge of the future, plus a fixed constant. The **competitive ratio** is the best such factor, taking the limit if necessary. The player with foresight is called offline.

## One sequence

Use a mark to protect each slot just loaded. Ignore hits. On a miss, take an unmarked dedicated slot first, then an unmarked shared slot. If neither exists, clear all marks and start again. Here R1 and R2 are different red pages. A dash means empty.

| Request | Red | Blue | Green | Shared 1 | Shared 2 | Action |
|---|---|---|---|---|---|---|
| R1 | R1 | — | — | — | — | Mark red |
| B1 | R1 | B1 | — | — | — | Mark blue |
| R2 | R1 | B1 | — | R2 | — | Mark shared 1 |
| G1 | R1 | B1 | G1 | R2 | — | Mark green |
| R2 | R1 | B1 | G1 | R2 | — | Hit |
| B2 | R1 | B1 | G1 | R2 | B2 | Mark shared 2 |
| G2 | R1 | B1 | G2 | R2 | B2 | Clear marks, replace G1, mark green |
| G1 | R1 | B1 | G2 | G1 | B2 | Replace R2, mark shared 1 |

That makes seven faults. Offline can use green for G1, then replace R2 with G2 in shared slot 1. G1 is still there at the end. Six faults are optimal because six distinct pages occur.

## The general answer

In [§4 of their 2007 paper](https://math.haifa.ac.il/lea/calcache.pdf#page=12), Leah Epstein and Rob van Stee ask whether $`2n+1`$ is a tight lower bound. **Yes, for every $`n\ge1`$.** With $`n+1`$ types, one dedicated slot and at least two possible pages per type, and $`n`$ shared slots, the optimal ratio is exactly $`2n+1`$.

For general $`n`$ the published bounds were $`n+1`$ and $`2n+2`$ ([Fiat, Mendel and Seiden, Table 1](https://www.cs.tau.ac.il/~fiat/comp_caching.pdf#page=3) and [Mendel and Seiden, Table 1](https://arxiv.org/pdf/cs/0406036#page=3), citing Brehob et al.). The latter paper, arXiv:cs/0406036, also gives an exact formula with **free rearrangement**. That freedom helps the offline optimum too. Removing it can raise the cost of the very offline runs used to prove a lower bound. The earlier equality alone therefore leaves this question open.

The [two-slot FIFO page](../two-slot-costs-fifo/README.md) answers another question from the same section, about two different replacement costs.

## Why the bounds meet

**Upper bound.** Between two clearings the rule marks at most $`2n+1`$ slots. When it gets stuck, the relevant marked pages and the incoming page cannot all fit, even if some unrelated slots are empty. Each clearing forces a separate offline fault.

**Lower bound.** Use two pages of each type. Pick a type absent from the shared slots and ask for a missing page of that type. Keep one imaginary offline cache for each online slot. Each omits just one page. For a shared slot we only specify the *type* of the omitted page. All the caches can serve the request, and only one needs a change afterwards. A real offline player can follow the cheapest of these paths, paying at most one extra fault per slot to start.

## Extensions and limits

* [Unequal capacities](proof.md#5-extension-to-unequal-capacities-and-more-types) have a paper proof. Count types with more pages than dedicated slots. If there are at least $`n+1`$, add the largest $`n+1`$ dedicated capacities among them to $`n`$. Call the sum $`L`$. The answer is $`L`$.
* [With bypassing](bypassing.md) the answer under that hypothesis is $`L+1`$, even if only offline can rearrange. For unit capacities Brehob and coauthors already gave the lower bound, claimed the matching upper bound with rearrangement and settled the two-type case with one shared slot. The contribution here is the sharp rule that leaves residents in place, including for unequal capacities.
* With fewer types, five usable slots need not give a ratio of 5. For two types with dedicated capacities 2 and 1, two shared slots and three pages of each type, the [computer-assisted result](two-types.md) is $`89/18<5`$ without bypassing. We do not know a formula for all such smaller families.

## What Lean checks

Lean 4.33.1 checks both bounds for one dedicated slot per type and $`n+1`$ types. It includes arbitrary deterministic memory, empty starts, legal service and rational factors with denominators cleared. The lower bound needs two page names. The step to real factors, unequal capacities, the potential formula, bypassing and the smaller families are outside Lean.

## Running the checks

Run `bash verify.sh` here with Python 3.10 or later and a C++17 compiler. It builds the finite checks in temporary storage, tests three damaged certificates and runs the two-type and bypassing checks. NumPy enables one optional referee comparison. For Lean, install the pinned toolchain and set `FC` to a formal-conjectures checkout with built Mathlib. Missing optional steps print a skip message. See [check details](checks/README.md).
