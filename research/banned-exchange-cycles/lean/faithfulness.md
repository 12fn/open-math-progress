# What the Lean file states, and how it maps to the paper

| Lean | Meaning | In the paper |
|---|---|---|
| `Profile n` | `L a` = the objects agent `a` strictly prefers to its own, best first | strict preferences; objects below the agent's own object are "unacceptable" and their order plays no role in the strong core |
| `rank L a o` | position of `o` for `a`: list, own object, then `n+1` for everything unacceptable | the ranking, smaller is better |
| `Uses w c` | the trade `w` contains the cycle `c` | a trading cycle of an allocation |
| `Legal F w` | `w` contains no cycle of the list `F` | our restriction: the paper only says "exclude specific cyclical exchanges" |
| `Alloc F L z` | `z` is injective (so a permutation), individually rational and legal | allocation |
| `Blocks F L z S w` | group `S` permutes its own objects by the legal trade `w`, nobody in `S` is worse off and someone is better off | weak blocking by a coalition |
| `InCore` | an allocation no group blocks | strong core |
| `Improves L L' i` | in the lists of other agents object `i` moves up or in, all else unchanged; `i`'s list unchanged | improvement for `i` |
| `NeverWorse F` | no core allotment of `i` after the improvement is worse than any core allotment before it | implies RI for the best and for the worst allotment (nonempty cores), see below |
| `SharpFailure` | both cores are single allocations and `i` is strictly worse off | — |

Points to check by eye:

* A banned cycle is written as a list from any starting point, `[0,1,2]` meaning 0 gets 1, 1 gets 2, 2 gets 0. The reverse cycle `[0,2,1]` is a different one.
* Blocking is required to use legal cycles only, in the same way as allocations.
* `NeverWorse` compares every pair of core allocations. "The best and the worst allotment never fall" (called strong RI in [README.md](../README.md) and [proof.md](../proof.md)) is weaker in general: `NeverWorse` says that the best allotment before is no better than the worst one after. For `three_agents` this stronger statement is what is proved, so it implies the paper's version. For the failure, `SharpFailure` has single cores, where all versions coincide.

Theorems: `four_agents_one_ban` (the example), `P1` and `P2` (Lemmas 1 and 2 of `proof.md`, for every status of the other long cycles that occur in the profiles), `three_agents` (minimality), `four_agents_not_neverWorse`.
Not formalised: every statement for general n, everything about a banned swap, the strong core of a market with a hub, all of [every-n.md](../every-n.md), and all of [other-readings.md](../other-readings.md).
