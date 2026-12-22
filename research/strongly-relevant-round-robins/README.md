# Can every match in a round robin matter to both players?

In a round robin each pair plays once. A win earns one point, a loss earns none, and players can tie in the final standings. A **schedule** is a rule for choosing the next pair. An adaptive schedule can use the results so far. Can it keep both players in every match interested in winning, however the results go?

Marco Faella and Luigi Sauro reached eight players. In [§6.2, just after Theorem 13](https://doi.org/10.1007/s10458-020-09483-6), they ask whether this can be done for arbitrarily many players.

**Verdict — partial.** Strongly relevant schedules exist for **9, 10 and 11 players**. Whether they exist for arbitrarily large numbers of players, the question asked in the paper, is **still open**. We do not know the answer for 12: our searches there were incomplete. We also prove a general restriction on what schedules for large fields could look like.

> **Checking status (22 December 2026). AI-generated, read by two AI referees, no human review.** The [referee report](audit-opus/AUDIT.md) concerns an earlier draft. The wording corrections are applied. The referee wrote the [two refinements](refinements.md). A further AI session checked them separately and replaced a numerical step with exact enumeration. **Re-checked on our other machine by a separate AI session** (also Claude): it accepted all three schedules with its own checker, confirmed the maximum by exhaustive search up to eight players and rebuilt Lean. Its one correction, about byes in odd fields, is applied.

[Schedule proof](proof.md) · [Maximum count](extremal.md) · [Fixed and adaptive orders](formats.md) · [Prior work](PRIOR_WORK.md) · [Open questions](CONJECTURES.md)

## What counts as a stake?

A player has a **stake** if winning instead of losing could improve that player's final standing relative to someone, with all other results held fixed. Moving into or out of a tie counts. Every rank counts, not only first place. A schedule is **strongly relevant** if both participants have a stake before every match on every possible path.

Faella and Sauro give a simple test. A player with 3 wins and 2 games left can finish anywhere from 3 to 5. Count the match about to start. The player has a stake exactly when this interval overlaps someone else's, even at one point. A finished player's score counts as a one-point interval.

**Five players, one match left.** Suppose A has beaten B, C and D, and E has lost to all three. B beat C and D, and C beat D. Only A against E remains.

| Player | Possible final points |
|---|---|
| A | 3 or 4 |
| B | 3 |
| C | 2 |
| D | 1 |
| E | 0 or 1 |

A plays for sole first place instead of a tie with B. E plays to tie D instead of finishing alone in last place. Both have a stake even though A is certain to finish above E. If B, C and D had beaten one another in a cycle, all three would have 2. Then **neither** A nor E would have a stake.

## The schedules for 9, 10 and 11

The schedules are branching sets of instructions. Each record names the next pair and gives two instructions for what to do next, one for each winner. Histories can share a record when all scores and remaining pairs agree after renaming the players. The last column counts records where both players rely on comparisons with third parties, as in the example.

| Players | Decision records | Branches ending play | Opponents with disjoint intervals |
|---:|---:|---:|---:|
| 9 | 77,541 | 13,600 | 11,231 |
| 10 | 481,484 | 58,762 | 79,002 |
| 11 | 3,208,256 | 251,626 | 627,990 |

The [proof](proof.md) explains why checking both branches of each record covers every possible history. At eleven players there are 55 games and $`2^{55}`$ complete paths.

## How many matches can lack a stake?

Count a match **once** if either player lacks a stake. Over all orders and all results in a complete tournament, the exact maximum from six players on is

```math
\begin{cases}
n-4 & \text{for even }n,\\
n-5 & \text{for odd }n.
\end{cases}
```

Through four players the maximum is zero. At five it is one. Counting individual appearances without a stake gives two at five and three at seven. From six on, the two maxima agree at every size except seven. The key to the [upper bound](extremal.md) is that once someone's interval meets no other interval it stays isolated. These players use up disjoint ranges of scores. The [small cases](refinements.md) include an exact computer check.

## What does adaptivity buy?

Faella and Sauro showed that every order fixed in advance can fail from five players on. Their last-match construction is the cyclic version of the example above. They also introduced the idea of holding one player back until everyone else has played everyone else.

* With that restriction, an [adaptive rule](formats.md) guarantees at most $`\lfloor n/2\rfloor-2`$ counted matches for $`n\ge15`$. Only the reserved player can lack a stake. The guarantee is sharp within this class.
* For $`n\ge150`$, **every fixed order** admits results with at least $`0.52n-5`$ counted matches. So for $`n>150`$ adaptivity saves at least $`0.02n-3`$ matches in the worst case. This [referee result](refinements.md) counts each match once. At 1,000 players the bounds are 498 against 515.

**Knowing the future is different.** With five players, play `da ea bd eb cd ce de`, winner first. Only ab, ac and bc remain. For each of the eight possible completions there is an order that keeps both stakes at every step. Yet whichever pair goes next, some results defeat every adaptive continuation from here. For example, try ab, let a win, then let c win its next match. Now c has 3 and nobody else can exceed 2. The [five-player proof](hindsight.md) covers the other choices. A successful schedule can avoid this history.

## Two supporting results

* **Large fields.** At some point on some path, every strongly relevant schedule for sufficiently large $`n`$ must already have played at least $`cn^2`$ matches between players who **both still have games left**. The [proof](obstruction.md) gives no explicit positive constant or starting size.
* **Hindsight.** Starting from scratch, every full set of results has an [order](hindsight.md) in which even the two opponents' own intervals meet at every match. Ordinary hindsight safety through eight already follows from the authors' adaptive results.

## Credit and limits

[Faella and Sauro](PRIOR_WORK.md) introduced the model, proved the fixed and balanced obstructions and gave a rule guaranteeing at least one stake per match at every size. Their bound on the earliest failure and Bas Gieling's work on early title decisions already give bounds on the count. The sharp maximum here includes every rank. Gieling and Xiajie Yi studied title suspense with known results. The reserve lower bound follows readily from Faella and Sauro's examples. The matching rule and the growing fixed-order gap go further.

An earlier AI search in this project found the 9- and 10-player schedules and the idea of starting with players who have few games left. The certificates here were generated afresh. The [prior-work search](PRIOR_WORK.md) was incomplete.

**Lean 4.33.1** checks a witness for each unit score segment, the local length bound for adaptive trees on fixture lists, score comparison arithmetic and a finite dominance implication. The accompanying `lean/faithfulness.md` maps these results to the paper. The [formalization](lean/faithfulness.md) leaves the full preference-model argument, schedule certificates, large-field argument, counting, order comparisons and hindsight proofs outside Lean.

## Running the checks

Run `bash verify.sh` offline from this folder. Use Bash, Python 3.9 or later, GNU C++17 with 128-bit integers, and `sha256sum`. Allow about 2 GB of memory and 150 MB of temporary disk space. A test run took about a minute and a half. The script skips Lean if the pinned version is absent. Lean needs only Init. The optional referee experiments outside the script include a NumPy simulation in `audit-opus/match_bound.py`.

* The page contains deterministic generators and [checksums](checks/SHA256SUMS). The script rebuilds **all three** schedules, checks the hashes and replays every branch with two independent checkers. It also tries damaged records, verifies the small odd cases, tests the order constructions and solves both five-player examples.
* To keep the generated files, run `KEEP_DAGS=games bash verify.sh` with a fresh directory name. Then run `python3 checks/play.py games/11.dag` and enter each winner by number.
* The page omits the large record files, the incomplete searches at 12, the separate direct-opponent schedules through eight and the earlier draft's auxiliary tables. The checks cannot replay those experiments or settle the general question. The proofs for unbounded ranges require reading the arguments.
