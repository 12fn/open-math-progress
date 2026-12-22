# With six teams, the full library of 295 line-optimal schedules can miss the best tour by 9/193, and no more

> **Checking status (22 December 2026): AI-generated, read by two AI referees, no human review.** Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), who recounted all schedules with their own programs, rechecked every certificate and found no error in the mathematics. Their corrections to the scope and the credit are applied. **Re-checked on our other machine by a separate AI session** (also Claude): it counted the schedules again with its own program, checked every certificate exactly and found no error. It did not read either 2012 paper. **Lean checks only part of the proof**, see below.

**The number 9/193 is the worst loss of the full library: all 295 schedules, each tried under all 720 relabelings of the teams, as in Section 7 of Hoshino and Kawarabayashi's 2012 paper. It is not a guarantee for the line heuristic of their Section 6, which can lose more.** Take every schedule that is optimal for some six cities on a line with positive gaps, relabel its teams in every way, and keep the one with the least actual travel. On every six-city metric that travel is at most **202/193** times the optimum, a loss of at most about 4.6632%. The bound is reached, by only one metric up to relabeling and scaling. This answers the case $`n=6`$ of the paper's Problem 1.

**It has no practical scheduling use.** Six-team instances can already be solved exactly by integer and constraint programming, as the paper notes.

**Links:** [proof](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proofs](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

Six teams play a double round robin: one game a day for ten days, every pair meeting once in each city. No pair meets on two successive days, and nobody has more than three home games or three away games in a row. Teams start and end at home and travel straight from one game to the next. The *traveling tournament problem* asks for the schedule with the least total travel.

If the six cities lie on a line, the best schedules are known. Hoshino and Kawarabayashi showed that only 295 schedules can be optimal there, whatever the positive gaps between the cities. They then asked what happens if you use only those 295 for cities that are *not* on a line. For every way of assigning the teams to the schedule, compute the real travel and keep the best. How much worse than the true optimum can this be?

Their example loses 1/43, about 2.3%, and they asked whether the loss can be larger. It can be 9/193, about 4.7%, and never more.

## A small example: three pairs of cities

Take three pairs of cities. The two cities of a pair are at distance 2, and all other distances are 1. The best schedule costs **44**, and the best of the library costs **46**, a loss of 1/22, about 4.5%. That is already close to the worst case.

Here is a schedule with travel 44. The pairs are {0, 1}, {2, 3} and {4, 5}. Each row shows the city where that team plays on each day, and its own number means a home game.

| Team | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 5 | 0 | 0 | 3 | 1 | 2 | 0 | 0 | 4 | 0 |
| 1 | 2 | 5 | 1 | 1 | 1 | 3 | 0 | 4 | 1 | 1 |
| 2 | 2 | 2 | 4 | 1 | 2 | 2 | 2 | 5 | 3 | 0 |
| 3 | 4 | 2 | 1 | 3 | 3 | 3 | 5 | 0 | 3 | 3 |
| 4 | 4 | 0 | 4 | 4 | 3 | 5 | 2 | 4 | 4 | 1 |
| 5 | 5 | 5 | 0 | 4 | 2 | 5 | 5 | 5 | 1 | 3 |

The teams make 44 trips in all, and none of them is between the two cities of a pair. No legal schedule does better, and none of the 295 schedules gets below 46 under any relabeling. Both statements come from an exhaustive computation. Up to relabeling there are 156 six-city metrics that use only the distances 1 and 2, and this one has the largest loss among them.

*The referee found this example. It was checked by one AI referee and by the page builder, also an AI, with separate programs. It is an illustration, and the proof of 9/193 does not use it.*

## The worst metric

Here are the distances for which the loss is exactly 9/193.

| | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| **0** | 0 | 30 | 30 | 39 | 42 | 69 |
| **1** | 30 | 0 | 42 | 69 | 30 | 39 |
| **2** | 30 | 42 | 0 | 33 | 72 | 39 |
| **3** | 39 | 69 | 33 | 0 | 39 | 34 |
| **4** | 42 | 30 | 72 | 39 | 0 | 33 |
| **5** | 69 | 39 | 39 | 34 | 33 | 0 |

The optimum is 1544, reached by the schedule in [witness.txt](witness.txt). The best library schedule travels 1616, and (1616 − 1544)/1544 = 9/193.

Eight triangles in this metric are degenerate: one side equals the sum of the other two. For example, 69 = 30 + 39. The paper allows this. If every triangle inequality has to be strict, 9/193 is a supremum that is approached as closely as you like and never attained.

## Exact statement

For a symmetric distance matrix $`D`$ on six cities with $`D_{ij}\le D_{ik}+D_{kj}`$, not all zero, let $`X`$ be the least total travel of any legal schedule. Let $`X^*`$ be the least total travel, measured in $`D`$, among the paper's 295 schedules under all 720 relabelings. Then

```math
\frac{X^*-X}{X}\le\frac{9}{193},
```

with equality exactly for the metric above, its relabelings and its positive multiples. In the paper's notation, $`OG_6=9/193`$.

**The gaps of the line must be strictly positive.** The 295 schedules are exactly those optimal for some order of the cities and some positive gaps. If even one gap could be zero, more schedules would tie for optimal and the quantity would change.

## What this does not say

* **Nothing about the faster procedure of Section 6.** That heuristic fixes one order of the teams and uses only the schedules optimal for the line distances in that order. It can lose more. On the paper's own 43-trip example, the order t1, t3, t2, t5, t4, t6 leads it to 46, a loss of 3/43, about 7%. We do not know its worst case.
* **Nothing about larger leagues.** For eight or more teams the question is open.
* **Nothing about typical distances.** The paper's five six-team benchmarks all have zero loss.
* **Nothing about real scheduling constraints,** such as venue availability and broadcasting.

## How the proof works

A schedule's travel depends only on how often each of the 15 pairs of cities is traveled between. With the first day fixed by symmetry there are 54,427,728 schedules, a count already published by Loyen, Bart, Richoux and van den Berg. Up to relabeling they give 287,774 lists of 15 counts. For each list, a certificate with whole-number weights combines library schedules and triangle inequalities and shows $`193X^*\le202`$ times its travel, for all metrics at once. Only one list needs equality. There, 15 tight conditions fix the metric up to scale. The [proof](proof.md) gives the details.

**Trust.** This is a computer-assisted proof. Floating point is used only to find the weights, and a separate program checks them in exact integers. You have to trust the written argument, that program, the compiler and the machine.

## What Lean proves and what it does not

Lean 4.33.1 checks that the schedule in witness.txt, copied into Witness.lean, is legal and travels 1544, the matrix identities behind uniqueness, and the general inequality with the certificates as hypotheses. It does **not** check the enumeration, the library, the value 1616, the 287,774 certificates, or the statement $`OG_6=9/193`$. See [faithfulness.md](lean/faithfulness.md).

## Credit

* **Richard Hoshino and Ken-ichi Kawarabayashi** asked the question ([AAAI 2012, Problem 3](https://doi.org/10.1609/aaai.v26i1.8358), and [JAIR 45, 2012, Problem 1](https://doi.org/10.1613/jair.3713), also [arXiv:1401.6049](https://arxiv.org/abs/1401.6049)). The seven travel profiles, the 295 schedules and the 1/43 example are theirs. So is the averaging method: their Theorem 4 uses it to prove zero loss for four teams, and our certificates extend it.
* **Bas Loyen, Duncan Bart, Florian Richoux and Daan van den Berg** ([IJCCI 2025](https://doi.org/10.1007/978-3-032-15635-8_30)) published the count of 54,427,728 six-team schedules with the first round fixed.

New here, as far as we could find: the value 9/193, the upper bound for all metrics, and the uniqueness of the worst metric. [PRIOR_WORK.md](PRIOR_WORK.md) says how we searched. Not finding an earlier answer does not prove there is none.

## Running the checks

```sh
./verify.sh
```

This needs bash, g++ with C++17 and 128-bit integers, and Python 3. It takes about five minutes and 1.1 GB of memory, needs no network and works in a temporary folder. For the Lean step, put `lean` (elan) on your PATH and set `FC` to a built checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at Lean 4.33.1. Without them the step says `LEAN SKIPPED`.

| File | What it does |
|---|---|
| [small_metrics.cpp](small_metrics.cpp), [three-pairs.txt](three-pairs.txt) | the three-pairs example, all 156 metrics with distances 1 and 2, the paper's 43 against 44, and the loss of 3/43 for Section 6 |
| [rebuild_packing.sh](rebuild_packing.sh), [search.cpp](search.cpp), [pack.cpp](pack.cpp) | rebuild the certificate file |
| [check.cpp](check.cpp), [witness.txt](witness.txt) | the main check: lists all schedules, recovers the library, tests every certificate |
| [sharp.py](sharp.py), [sharp-row.txt](sharp-row.txt) | the one tight certificate and its determinant, in exact fractions |
| [mutate.py](mutate.py) | damages the input in four ways and confirms that check.cpp rejects each |
| [lean/](lean/faithfulness.md) | the Lean files |
| [audit-opus/](audit-opus/AUDIT.md) | the referee's report and programs |

**The certificate file is not included.** It is 30 MB, or 12.5 MB compressed, so verify.sh rebuilds it and then checks every line. The rebuilt file can use other weights than the one the referee read. That does no harm, because any file that check.cpp accepts proves the bound. The tight row is always the one in sharp-row.txt. To keep a copy, run `./rebuild_packing.sh DIR`. The referee's audit_cert.py expects that file compressed with gzip, in one folder with witness.txt.
