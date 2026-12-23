# The Lean proof

[GreedyCalls.lean](GreedyCalls.lean) proves the theorem of the [page](../README.md) in Lean 4 with Mathlib, for every number of people $`n`$, every group size $`2\le k\le n`$ and every $`m`$.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

| Theorem | Statement |
|---|---|
| `GG.greedy_optimal` | Let `V` be a finite set with at least `k` elements, `2 ≤ k`, and suppose that no list of `m` calls informs everybody of everything. Let `A` be a greedy list of `m` calls, with ties broken in any way, and `L` any list of `m` calls. Then the total after `L` is at most the total after `A`. |
| `GG.mainStatement` | The same, for the proposition `MainStatement` written out next to the definitions. |
| `GG.exists_greedy` | For `k ≤ n` there is a greedy list of every length. So the theorem is not empty. |
| `GG.example_four` | Three calls of two people cannot inform all of four people. So its last condition can be met. |

## Definitions

They are the first lines of the file. Whoever wants to know what is proved has to read only these.

* An item is named after the person who knows it at the start. A state gives for every person the set of known items.
* `start`: everybody knows only the own item. `call K c`: everybody in `c` now knows what the people in `c` knew together. `run L`: the state after the calls of the list `L`.
* `total`: the sum of the numbers of known items over all people.
* `IsValid k L`: every call in `L` has exactly `k` people.
* `IsGreedy k L`: moreover, no other call of `k` people in the same place would give a larger total right after it.
* `CanComplete V k m`: some valid list of `m` calls ends with everybody knowing everything.
  The conjecture speaks of `m` less than the minimal number of calls needed. For `2 <= k <= n` that is the same as
  `¬ CanComplete V k m`, because a complete list stays complete when more calls are added. (This remark is not a Lean theorem here.)

## Not in the file as theorems

* the formula for the largest total;
* the statement on calls of at most `k` people;
* which `m` are too small to inform everybody;
* the gap at `2g − 2` calls, and [equality.md](../equality.md);
* the counterexamples for larger `m`.

The proof follows [proof.md](../proof.md), with simpler arguments in some places. No step of proof.md turned out to be wrong or to need a further condition.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib v4.33.1 (commit `0df444a360eaa60ab8c11dca51a86af692955474`). The check takes about one minute, needs up to 6 GB, and ends with `LEAN CHECK PASSED`.

The Lean proof was written by a Claude model (Anthropic). The supervising AI session compared the definitions with the conjecture as Williams states it. No human expert has checked it.
