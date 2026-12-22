# How evenly can a weekend league space its rematches?

> **Checking status (22 December 2026): AI-generated, read by two AI referees, no human review.** Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no mathematical error and asked for corrections to disclosure, wording and one script, all applied. **Re-checked on our other machine by a separate AI session** (also Claude): it went through every proof by hand, confirmed both computed minima with its own search program, and found two wrong sentences on this page, now corrected. It had no access to the paper by Hoshino. The results for small leagues came later and have [their own status](extension.md).

**Short answer.** In a season of weekend double-headers, every two teams meet twice. Ideally all these rematches come exactly half a season after the first game. Richard Hoshino showed in 2018 that this cannot be done, and asked how small the total deviation can be. We show that for $`n`$ teams it is always at least $`n^2/4-1`$, which answers Problem 3 of that paper in the negative. We also show that this is the right size: the smallest possible total is $`n^2/4`$ plus an error that grows only like $`n`$.

**This gives no usable schedule for a real league.** The construction behind the second statement needs, as written, about 8.6 billion teams. For real sizes Hoshino's schedules remain the general method. For 8 to 16 teams, and for 128, 130, 256 and 258 teams, we list better ones, found by computer.

**Links:** [proof](proof.md) · [small leagues and a cap on single pairs](extension.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [Lean file](lean/Weekend.lean) · [what the Lean theorem says](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md) · [paper by Hoshino](https://doi.org/10.1609/aaai.v32i1.12076)

## In plain words

Think of a league with 8 teams that plays only on weekends. Each team plays on Saturday and on Sunday, once at home and once away. In the first half of the season everybody meets everybody once, and in the second half once more with home and away exchanged. That takes 14 days of play.

It would be fair if every rematch came exactly 7 playing days after the first game. The obvious way is to repeat the first half in the same order. The weekend rule spoils this. Each half has 7 days, an odd number, so one weekend contains the last day of the first half and the first day of the second. Repeating the order shifts all weekends by one day, and home and away no longer balance. Some rematches must come early or late.

For each pair, count by how many days the rematch misses the ideal gap. Add this up over all pairs. This is the *total deviation*. How small can it be?

* For 8 teams Hoshino gives a schedule with total 32. The smallest possible total is **20**. For 10 teams Hoshino's schedule has 164, and the smallest is **36**. These two minima come from computer searches.
* For large leagues the total must grow like the square of the number of teams. The number of pairs grows like that too. So the *average* deviation per pair cannot go to zero. The best possible average comes closer and closer to half a day.
* Hoshino's schedules have an average deviation of less than four days.

Here is a best possible schedule for 8 teams. Each row is a team and each column a day. A plus sign means a home game against that team, a minus sign an away game. The bar separates the halves.

```
team 1:  +5 -7 +4 -3 -2 +6 +8 | -5 +3 -4 -6 +2 +7 -8
team 2:  +6 -5 +3 -4 +1 -8 +7 | -6 +5 -3 +4 -1 +8 -7
team 3:  +7 -8 -2 +1 +4 -5 +6 | -7 -1 +2 +8 -4 +5 -6
team 4:  +8 -6 -1 +2 -3 +7 +5 | -8 -7 +1 -2 +3 +6 -5
team 5:  -1 +2 -8 +7 -6 +3 -4 | +1 -2 +8 -7 +6 -3 +4
team 6:  -2 +4 -7 +8 +5 -1 -3 | +2 -8 +7 +1 -5 -4 +3
team 7:  -3 +1 +6 -5 +8 -4 -2 | +3 +4 -6 +5 -8 -1 +2
team 8:  -4 +3 +5 -6 -7 +2 -1 | +4 +6 -5 -3 +7 -2 +1
```

Of the 28 pairs, 21 have the ideal gap of 7 days. Teams 1 and 3 are one of the other seven: they meet on day 4 and again on day 9, two days early.

## Exact statements

**Schedules.** There are $`n`$ teams and $`2(n-1)`$ slots, numbered from 1. Slots 1 and 2 form a weekend, slots 3 and 4 the next, and so on. The rules are those of Hoshino (p. 6196):

* every team plays exactly once in every slot, which forces $`n`$ to be even
* every two teams meet once in the first $`n-1`$ slots and once in the last $`n-1`$, at opposite venues
* no two teams meet in two consecutive slots
* no team plays two away games on one weekend, so every team has one home and one away game

Hoshino shows that such schedules exist for every even $`n\ge8`$ and for no smaller $`n`$.

**Total deviation.** If teams $`i`$ and $`j`$ meet in slots $`h`$ and $`r`$, their gap is $`|h-r|`$ and the ideal gap is $`n-1`$. The total deviation, written $`\|S_n\|_1`$ in the paper, is

```math
\|S_n\|_1=\sum_{i<j}\big|\,|h-r|-(n-1)\,\big| .
```

Let $`M(n)`$ be its minimum over all schedules on $`n`$ teams.

**The question** (Problem #3, p. 6201):

> Determine whether there exists a function f(n) = c · n^r, with r < 2, for which some valid schedule S_n satisfies ||S_n||_1 < f(n) for all n ≥ 8.

We read "all $`n\ge8`$" as all even $`n\ge8`$, since there are no schedules for odd $`n`$.

**Theorem 1.** Every schedule on $`n`$ teams has $`\|S_n\|_1\ge n(n-2)/4`$. Hence there is no such function $`f`$.

**Theorem 2.** $`M(n)\ge n^2/4-1`$ for every even $`n\ge8`$, and $`M(n)\ge n^2/4`$ if $`n`$ is divisible by 4.

**Theorem 3.** $`M(n)=n^2/4+O(n)`$. In particular $`M(n)`$ divided by the number of pairs tends to $`1/2`$.

The proof of Theorem 3 is purely asymptotic. As written it needs about $`n\ge8.6\cdot10^9`$ teams, and its error term is about $`49{,}307\,n`$. For smaller sizes the best general upper bound here is Hoshino's $`7n^2/4`$.

**Computed values.** $`M(8)=20`$ and $`M(10)=36`$. See [extension.md](extension.md) for the method and for who checked what. The value for 10 teams was found by one program and confirmed by a second one, written separately by another AI referee.

**Why Theorem 1 holds.** Look at the last day of the first half. Half of the teams play at home and half away. Take two teams of the same kind. If all rematches had the ideal gap, every team would have to alternate strictly between home and away through each half. Two teams of the same kind would then always be at home on the same days, and could never play each other. Each such pair must therefore break the pattern of one of its two teams, and each break moves rematches. A signed sum over all games adds this up, and there are about $`n^2/4`$ such pairs.

## What Lean proves and what it does not

Lean 4 with Mathlib checks Theorem 1: the bound $`n(n-2)/4`$ for every schedule, and the negative answer to Problem 3 for all real $`c`$ and all $`r<2`$. Two numerical inequalities from the proof of Theorem 3 are checked as well.

Everything else is on paper or by computer: Theorems 2 and 3, Hoshino's upper bound, the exact values for 8 and 10 teams, and the match between the Lean definitions and the paper, which is explained in [lean/faithfulness.md](lean/faithfulness.md).

## Credit

* **Richard Hoshino**, [*A Recursive Algorithm to Generate Balanced Weekend Tournaments*](https://doi.org/10.1609/aaai.v32i1.12076), AAAI 2018, posed the problem and introduced the rules and the measure. The paper proves that total deviation zero is impossible. It constructs schedules for all even $`n\ge8`$ with total deviation below $`7n^2/4`$. Its schedules for 8, 10 and 12 teams have totals 32, 164 and 248. We recomputed these from its Tables 4, 10 and 11.
* The paper gives no positive numerical lower bound. It suggests one direction, though: on p. 6196 the author calls the upper bounds ones "that we conjecture are close to optimal". For the total deviation the quadratic order is right. The constant $`7/4`$ can be lowered to $`1/4+o(1)`$ and no further, a factor of 7.
* A December 2026 [Zenodo archive by Bahar Milani](https://doi.org/10.5281/zenodo.25007970) on partially mirrored tournaments uses a different measure. It counts how many pairs change their place in the order, whatever the distance, and has no weekend rule.
* **What we add** is the lower bound with the answer to Problem 3, the sharp constant $`1/4`$, the exact values for 8 and 10 teams, and the statement on single pairs.

We found no earlier answer. The search was limited, and we do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* The results are about the sum over all pairs. A small total can hide a few pairs with a large deviation. In the best schedule for 8 teams above, three pairs miss by 4 days. [extension.md](extension.md) shows that in every schedule some pair misses by at least 2 days, and that 2 is enough for 8 to 16 teams. The proof of the first part was read by one more AI session and by nobody else.
* We know no exact minimum for 12 teams and more, and have no practical method that comes near $`n^2/4`$.
* The measure ignores travel, venues that are not available, and everything else that a league has to consider.
* For Hoshino's other measures, which add up $`p`$-th powers with $`p\ge2`$, we do not know whether the upper bounds have the right order.

## Running the checks

From this folder, run `bash verify.sh`. The Python programs need only the standard library. The search needs a C++ compiler. The Lean step needs a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1. A step whose tools are missing is skipped with a message.

| Command | What it checks |
|---|---|
| `python3 checks/check.py` | Hoshino's schedules for 8, 10 and 12 teams and four larger examples: all rules, and the totals. With file names as arguments it checks other schedules. |
| `python3 checks/mutate.py` | That damaged schedules are rejected. |
| `python3 checks/replay.py` | That the four larger examples can be generated again with `construct.py`. |
| `python3 checks/small_sizes.py` | The best schedules for 8 and 10 teams, and schedules in which no pair deviates by more than 2. |
| `bash checks/search.sh` | Compiles `layers.cpp`, runs its self-test, and shows that 20 is the minimum for 8 teams. Takes seconds. |
| `bash checks/search.sh ten` | Shows in addition that no schedule for 10 teams has a total of 34 or less. Takes several minutes and up to 3 GB of memory. Not part of `verify.sh`. Our output is in [checks/logs/search_ten.txt](checks/logs/search_ten.txt). |
| `bash lean/check.sh` | Compiles the Lean file and compares the axioms used. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. |
| `bash verify.sh` | All of the above except the search for 10 teams. |

The four larger examples have 128, 130, 256 and 258 teams and totals 4864, 5376, 18176 and 19456. They illustrate the idea behind Theorem 3 with a simpler method that is not guaranteed to work for other sizes. We do not claim that they are optimal.

`checks/solver.py` found the schedules with deviations of at most 2 and those in `checks/random/`, which serve as test data. It needs [OR-Tools](https://developers.google.com/optimization). The referee's programs in `audit-opus/` are separate and not part of `verify.sh`.
