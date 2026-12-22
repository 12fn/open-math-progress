# When should a two-slot cache stop using FIFO?

> **AI-generated, read by two AI referees, no human review.** 22 December 2026. The first referee read the FIFO proof and checked it with separate programs. **Re-checked on our other machine by a separate AI session** (also Claude): it read this version of both proofs, wrote its own checker for all nine tables, and found no error. The [four-phase result](four-phase.md) was written by an AI referee and checked by two more AI sessions. Lean covers the FIFO boundary and the five-miss rule only.

A computer can keep two pages close at hand. Replacing one costs 1. Replacing the other costs $`w\ge1`$. The simplest rule always throws out the page that came in earlier. How expensive can the second slot get before this rule costs too much?

**First in, first out (FIFO) is optimal exactly for $`1\le w\le3`$.** The threshold is 3, and at w = 3 FIFO still attains the optimal ratio 3. **From 3 through $`18/5`$ the best possible ratio is $`(3+w)/2`$.** A rule that remembers which page it just threw out attains it.

[Proof of the boundary](proof.md) · [The rule beyond 3](four-phase.md) · [Prior work and credit](PRIOR_WORK.md) · [Open questions](CONJECTURES.md) · [Lean scope](lean/faithfulness.md) · [Referee report](audit-opus/AUDIT.md)

## In plain words

Pages are needed one at a time. If the page is already in the cache, the request is a *hit* and costs nothing. Otherwise it is a *miss*. You must load the page into one slot and pay that slot's price. You cannot swap pages for free.

You know the prices but cannot see the future. Someone who knows the whole list can choose the cheapest way to serve it. A *competitive ratio* of 3 means you can guarantee to spend at most three times that minimum, plus a fixed allowance that does not grow with the list. Smaller is better. We compare deterministic rules, which can remember as much of the past as they like.

**A short example.** Suppose $`w=7/2`$. Start with A in the cheap slot and B in the expensive slot. A arrived first. Ask for C, A, C in that order. Each pair below shows the cheap slot first.

| Request | FIFO after service | Cost | Four-phase rule after service | Cost |
|---|---|---:|---|---:|
| C | C, B | 1 | C, B | 1 |
| A | C, A | 7/2 | A, B | 1 |
| C | C, A | 0 | C, B | 1 |

FIFO pays $`9/2`$. The four-phase rule misses more often but spends only 3. On the second request it puts A back in the cheap slot, keeping B in the expensive one. The [full rule](four-phase.md#remember-the-last-eviction) counts through four phases to decide when to pay for the expensive slot.

The fixed allowance means a short list cannot decide a worst-case guarantee. At this weight the exact ratios over all lists are $`27/8`$ for FIFO and $`13/4`$ for the four-phase rule. No deterministic rule can do better than $`13/4`$.

## The question and the answer

For one slot of each price ($`\kappa=1`$), Leah Epstein and Rob van Stee asked where FIFO stops being best and whether it could become best again. In [Section 4 of the 2007 paper, p. 12 of the author version](https://math.haifa.ac.il/lea/calcache.pdf#page=12) they wrote

> We conjecture that the lowest such value for w is 3.

This confirms the conjecture: FIFO stops being optimal at w = 3. FIFO is still optimal at w = 3 itself and is beaten for every w > 3, so 3 is the infimum of the losing weights and is not itself one of them. FIFO never becomes optimal again.

**Exact ratios.** Assume at least three possible pages. Start with any two distinct pages. Both orders for FIFO work. The best deterministic ratio is as follows.

| Price of the expensive slot | Best ratio | A rule attaining it |
|---|---|---|
| $`1\le w\le5/3`$ | $`2`$ | FIFO |
| $`5/3\le w\le3`$ | $`3(1+w)/4`$ | FIFO |
| $`3\le w\le18/5`$ | $`(3+w)/2`$ | Four-phase rule |

For $`w>18/5`$ the optimum remains open here. The four-phase rule still has ratio $`(3+w)/2`$. A simpler rule cycles through **cheap, cheap, expensive, cheap, expensive** on misses and ignores hits. For every $`w\ge3`$ its ratio is exactly $`1+2w/3`$. That alone beats FIFO by $`(w-3)/12`$ whenever $`w>3`$.

## Why it works

To force losses, use just three pages. Always ask for the one missing from the online cache. Every step costs at least 1. A table tracks several ways someone who knows the future might serve the same list. Follow the online choices forward, then trace a cheap legal path backwards from the last row. Both choices are covered at every step, however much history the rule remembers.

To prove a guarantee, compare one step of the rule with one step of any rival who knows the future. A small table assigns a number to each way the two caches can overlap. An excess cost has to be paid for by a drop in that number. Over a whole list the drops cancel except at the ends. Checking two numbers per entry proves inequalities for entire intervals of real prices.

## Credit

* [Leah Epstein, Csanád Imreh and Rob van Stee (2003)](https://doi.org/10.1016/S0304-3975%2803%2900287-1) gave FIFO's exact ratio $`\max\{2,3(1+w)/4\}`$ and optimality through 2.2. Their earlier report describes a search reaching 2.206. The five-miss pattern is a rotation of their BALANCE rule run with its internal price fixed at $`3/2`$.
* [Epstein and van Stee (2007)](https://doi.org/10.1007/s00607-007-0230-6) proved optimality through **2.97 inclusive**. The missing page and the idea of tracking several offline runs are already in their work.
* [Marek Chrobak and Jiří Sgall (2004)](https://doi.org/10.1016/j.tcs.2004.05.020) gave a uniform guarantee of 5, which also implies eventual loss. Epstein and van Stee credit the fact that FIFO is not optimal for sufficiently large w to the 2003 paper. The guarantee of 5 already beats FIFO for $`w>17/3`$.
* **What we add, as far as the [search](PRIOR_WORK.md) found**, is optimality for $`2.97<w\le3`$, strict loss for $`3<w\le17/3`$, the exact five-miss ratio and the four-phase result. An earlier AI search for this project suggested pruning the offline paths, checking endpoints and using the five-miss pattern. The four-phase rule and its two tables are the referee's.

## What Lean checks

Lean 4.33.1 with Mathlib verifies the seven tables in the [boundary proof](proof.md), the real inequalities and the arguments for lists of arbitrary length. It proves the FIFO ratio, optimality exactly through 3 and the exact five-miss ratio from 3 on. It uses natural-number pages and starts with two distinct pages in each cache. Replacements occur only on misses. It also checks how to change the offline start and delete requests.

The arguments for other page sets, empty starts and paid extra moves are on paper. The entire [four-phase proof](four-phase.md) is outside Lean. We make no claim for random choices, bypassing the cache or free rearrangement.

## Running the checks

From this folder run `bash verify.sh`. No network is needed. Python 3 with its standard library suffices for all finite proof checks. The script prints what it skips if NumPy or Lean is missing. Set `PYTHON` to choose the interpreter. For Lean, set `FC` to a [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) checkout with a matching built Mathlib.

| Check | What it does |
|---|---|
| [check.py](checks/check.py) and [mutate.py](checks/mutate.py) | Verify the seven tables and reject 18 damaged versions. |
| [four_phase.py](checks/four_phase.py) | Independently verify both extension tables, four mutations and the repeating example. |
| [myverify.py](audit-opus/myverify.py) | Recheck the seven tables using exact quadratics. |
| [cycle.py](audit-opus/cycle.py) | Solve the three-page game with only misses at $`7/2`$ with NumPy. This experiment is optional. |
| [build.py](checks/build.py) and [tolean.py](checks/tolean.py) | Regenerate the seven tables and Lean data in temporary storage and compare them byte for byte. |
| [lean/test.sh](lean/test.sh) | Compile the proofs, check seven mutations and print the axioms. |

The [referee's programs](audit-opus/) include further experiments. Run those in a copy of that folder. `ext_lower.py 18/5` and `rule_check.py` regenerate the four-phase tables and overwrite their copies. The proof checks read the tables directly. The sample ratios from `rule_check.py` use rounding. The upper certificate uses exact fractions. The optional game searches in `game.py` and `four.py` stop at a cost limit. A failed search there does not prove a lower bound.
