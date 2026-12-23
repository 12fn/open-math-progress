# Whom should you connect if there are too few group calls to tell everybody everything?

> **Checking status (23 December 2026): AI-generated, main theorem checked in Lean, no human review.** An AI agent (Claude) wrote the [proofs](proof.md). Two AI referees in separate sessions of the same model family read them line by line. One of them worked on our other machine. Each wrote programs of its own before opening ours. Neither found a mathematical gap; the corrections they asked for are included. A third AI session read the proofs again in their present wording, with [equality.md](equality.md), and found no gap. A separate AI audit looked for prior work. Later another AI session proved the theorem in [Lean](lean/README.md), for all $`n`$, $`k`$ and $`m`$ that it covers, and also the formula for the largest total, the gap, the statement on smaller calls and the counterexamples. One known fact quoted below is not proved in Lean: fewer than $`2g-2`$ calls never inform everybody.

There are $`n`$ people, and each knows one piece of news. In a group call of $`k`$ people everybody shares everything they know. Only $`m`$ calls are possible. Whom should you connect?

**As long as $`m`$ calls are too few to tell everybody everything, the greedy rule is best: always make a call that spreads the most news right now.** No plan with the same number of calls ends with more knowledge in total. If several calls spread equally much, take any of them. Kada K. Williams proved this for calls between two people and conjectured it for groups. We prove it for every group size.

"Best" means the most knowledge in total after $`m`$ calls. It does not mean the fewest calls until everybody knows everything. For that aim the greedy rule can lose, see [the limits](#the-limits).

**Links:** [proofs](proof.md) · [Lean proof](lean/README.md) · [how the best plans end at one length](equality.md) · [prior work and credit](PRIOR_WORK.md) · [open points](CONJECTURES.md) · [first referee report](audit/AUDIT.md) · [second reading, in short](audit/SECOND-READING.md)

## An example: nine people, calls of three

Count the known items of all nine people together. At the start this is 9, since everybody knows one item. If everybody knew everything, it would be $`9\cdot9=81`$. Call the people 0 to 8 and compare two plans.

* **The tidy plan.** First three separate groups: 012, 345, 678. Then one person from each group: 036, 147, 258.
* **The greedy plan.** Every call spreads as much as it can at that moment: 012, 034, 056, 078, and then 012, 034, 056. Person 0 is always there.

| Calls made | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| Tidy plan | 9 | 15 | 21 | 27 | 45 | 63 | **81** | |
| Greedy plan | 9 | 15 | 25 | 39 | 57 | **69** | 77 | 81 |

With five calls nobody can inform everybody. So the theorem applies: 69 is the largest total that five calls can reach, and the tidy plan has only 63.

With six calls the tidy plan informs everybody, and the greedy plan does not. Here the theorem says nothing, because six calls are enough.

A plan that is not greedy can tie. Take five people and calls of two: 01, 23, 04, 02, 43. Its second call is not greedy, but it ends with 22 of 25 items, as many as greedy.

## The statement

A *greedy* sequence of calls is one in which every call brings the largest possible amount of new knowledge at its moment.

> **Theorem.** Let $`2\le k\le n`$, let every call have exactly $`k`$ people, and let $`m`$ be such that no schedule of $`m`$ calls informs everybody of everything. Then every greedy sequence of $`m`$ calls has the largest total knowledge possible after $`m`$ calls.

**The largest total.** Put

```math
q=k-1,\qquad g=\Bigl\lceil\frac{n-1}{q}\Bigr\rceil,\qquad r=n-1-(g-1)q .
```

Under the condition of the theorem the largest total is

```math
n+q\sum_{t=1}^{m}(1+tq)\quad\text{if }m\lt g,\qquad\qquad n^2-\sum_{i=1}^{M}\Bigl(r+q\Bigl\lfloor\frac{i-1}{q}\Bigr\rfloor\Bigr)\quad\text{if }m\ge g,
```

where $`M=n-1-(m-g+1)q`$ is the number of people who do not know everything. In the example $`q=2`$, $`g=4`$, $`r=2`$, and for $`m=5`$ we get $`M=4`$ and $`81-(2+2+4+4)=69`$.

**Ties never matter.** All greedy sequences with $`m\le2g-1`$ calls have the total given by these formulas (for $`m=2g-1`$ with $`M=0`$: everybody knows everything). This holds with or without the condition on $`m`$.

**When does the condition hold?** The least number of calls that informs everybody has long been known: $`2g-2`$ if $`g\ge r+2`$, and $`2g-1`$ otherwise (Lebensold 1973; Kleitman and Shearer 1980; written here in our letters). The theorem is about every smaller $`m`$.

**A gap.** Let $`m=2g-2`$ and $`g\ge r+2`$. Then $`m`$ calls can inform everybody. A schedule of $`m`$ calls either does so, or at least $`r^2`$ pairs (person, item) are missing. Greedy misses exactly $`r^2`$. The gap stays the same if smaller calls are allowed. In the example these are the $`4=81-77`$ missing pairs after six calls.

**Calls of at most $`k`$ people.** The theorem stays true, for all $`m`$ that are too small to inform everybody, if smaller calls are allowed too. The largest total is the same, and every greedy call then has exactly $`k`$ people.

## Why it is true

* **Few calls ($`m\lt g`$).** Call number $`t`$ can bring together at most $`1+tq`$ items. Greedy reaches this every time. This part is due to Williams.
* **More calls, up to $`2g-4`$.** If news can travel from a person back to the same person, this person can be taken out of the plan with two free places left over, and not too much is lost. After enough such steps nobody hears the own item any more, or few people are left. Then a double count bounds the total. The count also has to follow the free places, which appear only for $`k\ge3`$.
* **The last two lengths, $`2g-3`$ and $`2g-2`$.** This count is too weak here. We look at the missing pairs instead. If one pair is missing, the structure of the calls forces many more, at least as many as greedy misses.

The full proof is in [proof.md](proof.md), with a plan and a table of notation at the top.

## Who proved what

* **Williams:** the problem, the conjecture, the case $`k=2`$, and every $`k`$ as long as $`m(k-1)\le n-1`$. The conjecture is Conjecture 3.2 in *Greedy gossiping* ([Congressus Numerantium 238 (2026), 113–121](https://doi.org/10.61091/cn238-05)), and Conjecture 8 in the preprint ([arXiv:2506.17804](https://arxiv.org/abs/2506.17804)).
* **Lebensold; Kleitman and Shearer:** the least number of calls that informs everybody.
* **This page:** the theorem for every $`k`$, the formula, the gap, and the addition on smaller calls. The second referee found that addition, and the first referee found it independently. The first referee found the statement in [equality.md](equality.md).
* **A neighbouring claim:** for calls between two people, Zixuan He ([doi:10.5281/zenodo.25216045](https://doi.org/10.5281/zenodo.25216045)) claims a description of all best schedules. We read only the abstract and have not checked the claim.

Details, and what we could not read, are in [PRIOR_WORK.md](PRIOR_WORK.md).

## The limits

* **The condition on $`m`$ is needed.** If $`m`$ calls can inform everybody, greedy may fail to do so:

| People $`n`$ | Per call $`k`$ | Calls $`m`$ | Best total | Greedy total |
|---|---|---|---|---|
| 4 | 2 | 4 | 16 | 15 |
| 5 | 2 | 6 | 25 | 24 |
| 6 | 3 | 4 | 36 | 35 |

  This happens whenever $`g\ge r+2`$: then $`2g-2`$ calls can inform everybody, and no greedy plan with $`2g-2`$ calls does.

* **The total is only one possible aim.** How many people know everything, or how much the worst informed person knows, are different questions.
* **It is a model.** Everybody can call everybody, one call after the other, and in a call everything is shared. The page says nothing about real communication networks.
* **No human has read the proof.** Lean checks that the proof is correct. Whether the statement in Lean is the one that Williams meant is for a reader to judge; the definitions are short.

## Running the checks

You need Python 3.10 or newer and g++ with C++17 on a 64-bit system. No other packages and no network are used.

```
bash verify.sh          # about one minute, below 3 GB
bash verify.sh full     # the longer exhaustive runs as well, some minutes
```

The short run

* computes the best total over *all* schedules for small cases and compares it with greedy, with every tie followed, and with the formula;
* tests every step of the proof on simulated schedules;
* runs programs of both referees;
* changes statements on purpose, for example "greedy is best for every $`m`$", and requires that the programs reject them.

For the Lean proof run `FC=/path/to/project ./check.sh` in [lean/](lean/README.md) (Lean 4.33.1 with Mathlib, about one minute, up to 6 GB).

The runs of `verify.sh` support the proof. They do not replace it. What each program does is written at its top; ours are in [checks/](checks), those of the referees in [audit/](audit).
