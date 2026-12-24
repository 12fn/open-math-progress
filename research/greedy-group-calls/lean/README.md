# The Lean proof

[GreedyCalls.lean](GreedyCalls.lean) proves the theorem of the [page](../README.md) in Lean 4 with Mathlib, for every number of people $`n`$, every group size $`2\le k\le n`$ and every $`m`$. It also proves the formula for the total and the other statements in the second table.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

| Theorem | Statement |
|---|---|
| `GG.greedy_optimal` | Let `V` be a finite set with at least `k` elements, `2 ≤ k`, and suppose that no list of `m` calls informs everybody of everything. Let `A` be a greedy list of `m` calls, with ties broken in any way, and `L` any list of `m` calls. Then the total after `L` is at most the total after `A`. |
| `GG.mainStatement` | The same, for the proposition `MainStatement` written out next to the definitions. |
| `GG.exists_greedy` | For `k ≤ n` there is a greedy list of every length. So the theorem is not empty. |
| `GG.example_four` | Three calls of two people cannot inform all of four people. So its last condition can be met. |

Further theorems, always for $`2\le k\le n`$. Here `gOf n k` is $`g=\lceil(n-1)/(k-1)\rceil`$, `rOf n k` is $`r=n-1-(g-1)(k-1)`$, and `closedForm n k m` is the formula of the page.

| Theorem | Statement |
|---|---|
| `GG.greedy_total` | Every greedy list of `m` calls has the total `closedForm n k m`, for every `m`, also if `m` calls can inform everybody. |
| `GG.greedy_ties` | Two greedy lists of the same length have the same total. |
| `GG.best_total` | If `m` calls cannot inform everybody, `closedForm n k m` is the largest total, and it is reached. |
| `GG.greedyLe_optimal` | The theorem for calls of at most `k` people. Every greedy call then has exactly `k` people, and the total is the same. |
| `GG.canCompleteLe_iff` | `m` calls of at most `k` people can inform everybody if and only if `m` calls of exactly `k` people can. |
| `GG.gap` | For $`g\ge2`$ and `m = 2g − 2` calls of at most `k` people: nothing is missing, or at least $`r^2`$ pairs (person, item) are missing. |
| `GG.end_state` | [Proposition 12](../equality.md): if exactly $`r^2`$ pairs are missing, then `r` people miss the same `r` items, and everybody else knows everything. |
| `GG.canComplete_iff` | For $`g\ge2`$: `2g − 2` calls can inform everybody if and only if $`g\ge r+2`$. |
| `GG.not_canComplete` | Fewer than `2g − 2` calls never inform everybody. |
| `GG.canComplete_iff_minCalls` | `m` calls can inform everybody if and only if `m ≥ minCalls n k`. Here `minCalls n k` is `2g − 2` if $`g\ge r+2`$, and `2g − 1` otherwise. |
| `GG.not_canCompleteLe`, `GG.canCompleteLe_iff_minCalls` | The same two statements for calls of at most `k` people. |
| `GG.greedy_optimal_explicit`, `GG.greedyLe_optimal_explicit` | The theorem with the condition written as `m < minCalls n k`, for exactly `k` and for at most `k` people. |
| `GG.greedy_fails` | For $`g\ge r+2`$: some list of `2g − 2` calls informs everybody, and no greedy list of that length does. So the condition on `m` is needed. |
| `GG.counterexample_4_2_4`, `_5_2_6`, `_6_3_4` | The three rows of the table on the page. |

## Definitions

They are in the first two parts of the file, before the first proof, except `minCalls`, which stands near the end. Whoever wants to know what is proved has to read only these and the statements.

* An item is named after the person who knows it at the start. A state gives for every person the set of known items.
* `start`: everybody knows only the own item. `call K c`: everybody in `c` now knows what the people in `c` knew together. `run L`: the state after the calls of the list `L`.
* `total`: the sum of the numbers of known items over all people.
* `IsValid k L`: every call in `L` has exactly `k` people.
* `IsGreedy k L`: moreover, no other call of `k` people in the same place would give a larger total right after it.
* `IsValidLe`, `IsGreedyLe`, `CanCompleteLe`: the same three notions with "at most `k`" in place of "exactly `k`". A greedy call is then compared with all calls of at most `k` people.
* `CanComplete V k m`: some valid list of `m` calls ends with everybody knowing everything.
  The conjecture speaks of `m` less than the minimal number of calls needed. For `2 <= k <= n` that is the same as
  `¬ CanComplete V k m`, because a complete list stays complete when more calls are added. `canComplete_iff_minCalls` confirms this.

The least number of calls is a known result (Lebensold 1973; Kleitman and Shearer 1980). We did not read those two papers. The proof in the file uses the counting of missing pairs from this page.

The proof follows [proof.md](../proof.md), with other arguments in some places. No step of proof.md or equality.md turned out to be wrong or to need a further condition.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib v4.33.1 (commit `0df444a360eaa60ab8c11dca51a86af692955474`). The check takes one to two minutes, needs up to 8 GB, and ends with `LEAN CHECK PASSED`.

The Lean proof was written by a Claude model (Anthropic). The supervising AI session compared the definitions with the conjecture as Williams states it. So did another AI session on our other machine, which also compiled the file and compared the statements in the tables with this page; it did not read the Lean proofs line by line. The theorems on the least number of calls (`not_canComplete` and the three rows after it) were added later; the supervising session read their statements and `minCalls`, and compiled the file again. No human expert has checked it.
