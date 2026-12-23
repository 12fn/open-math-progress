# Adversarial audit: RobinX MinCost24 (Opus, 2026-12-19)

[Note added on 23 December 2026: `RESULT.md`, named below, is now `README.md`.]

**Verdict: SOUND** (with minor, already-disclosed scope caveats).

Claim audited: feasible schedule `certificates/MinCost24.xml` with cost 9,837 (< listed 12,494), and lower bound OPT >= 8,873 via `certificates/lower.dual`.

## What I did (independent code, none of theirs reused)

- `audit_check.py`: parses `sources/MinCost24.xml` with `xml.etree`, builds the cost table, checks structure/constraints, then checks each schedule for count, self-games, pair coverage, team-round coverage, slot range, and scores it.
- `audit_bound.py`: re-implements the odd-set weighted-counting certificate check over all 24*23*23 = 12,696 directed games.

## Findings on the instance (hint check)

- Same shape as MinCost26: **all six constraint groups are empty** (Basic, Capacity, Game, Break, Fairness, Separation). No AdditionalGames, no Distances and no COEWeights. The objective is `CR`, with 1 round robin and compactness `C`.
- 13,248 cost entries = 24*24*23, with no duplicates and no negatives (range 0 to 575). **Only slots 0 to 22 are priced**, and the table is complete on that domain.
- 46 slot resources are declared (0 to 45). Compact single RR on 24 teams forces exactly 23 slots, so slots 23 to 45 cannot be used by any compact schedule anyway. The file is internally inconsistent, but the inconsistency does not open a loophole.

## Results

| Check | Result |
|---|---|
| Witness: 276 games, all 276 pairs once, all 552 (team, slot) once, slots in 0..22, no self-games | PASS |
| Witness cost (cost[team1=home, team2=away, slot]) | **9,837**, matches the claim. Per-round vector matches proof.md exactly. |
| Incumbent `sources/incumbent.xml` feasibility and cost | PASS, **12,494** |
| Optional `certificates/first.xml` | feasible, 12,414 |
| Orientation convention check | Under the swapped convention the totals are 58,512 (witness) and 61,073 (incumbent). Only home=team1 reproduces the published 12,494, so the convention is pinned. Both schedules already use the cheaper orientation in every game. |
| Lower certificate | D = 10^6, 265 sets, all multipliers <= 0, all sets odd, distinct and in range. **0 violations** over 12,696 directed games (min slack 0, so it is tight somewhere). RHS = 8,872,601,668, which gives ceil = **8,873**. |
| Validity of the bound argument (proof.md, section "Lower bound") | Checked by hand. A legal schedule partitions the 828 rows, a game counted for an odd set S uses >= 2 rows of S, so the count is <= floor(\|S\|/2). The w <= 0 multipliers flip correctly. The argument is correct. |

8,873 <= 9,040 (Trick's reported IP bound) <= 9,837 < 12,494, so everything is mutually consistent.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | Instance `<Slots>` vs. compactness C | Low | 46 slots are declared but only 23 are priced or usable. RESULT/proof disclose this and take the 23 priced slots as the domain. The upper bound is robust to this. The lower bound is scoped to the 23-slot problem, which is the only compact one. |
| 2 | RESULT.md "Global optimality remains open" | Info | The certified LB of 8,873 is weaker than the reported 9,040, and the gap to 9,837 is 9.8%. This is honestly stated. |
| 3 | No official validator run (offline) | Low | My scorer and theirs agree, and the incumbent reproduces the published value exactly, so the scoring semantics are confirmed empirically. A submission to the RobinX validator is still the definitive check before claiming a record. |
| 4 | PRIOR.md novelty | Low | Novelty and priority can't be verified offline. The improvement is large (21%) for a 2020 ALNS incumbent, which is plausible given the weak old heuristics, but someone may hold an unpublished better solution. This does not affect the math. |
| 5 | sources/ provenance | Info | I checked the bytes locally only (sha256 b9b3f5f3... instance, 75e821eb... incumbent). I could not compare them against the live repository because there was no network. |

No fake passes found: the witness, incumbent and certificate all check out under fully independent code.
