# The Lean proof

[FairChoice.lean](FairChoice.lean) proves in Lean 4 with Mathlib that Conjectures 10 and 16 of Keith and Grindatti are false. The expected totals are defined by the game itself, as averages over all rankings. The recursion is proved, not assumed.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. The two finite checks for Conjecture 16 are done by `decide +kernel`, that is by the Lean kernel.

| Theorem | Statement |
|---|---|
| `lemma4_luis_first`, `lemma4_rita_first` | Lemma 4 of the paper, for all policies of any length. |
| `adv_difference` | The formula (2) of [PROOF.md](../PROOF.md#2-conjecture-10-is-false-for-72-items-and-for-every-larger-even-number) for all n ≥ 8. |
| `adv_difference_36` | For 72 items the difference is −1/2640. |
| `not_conjecture10At` | Conjecture 10 is false for 2n items, for every n ≥ 36. |
| `not_conjecture10` | Conjecture 10 is false. |
| `fairest18_worse` | 18 items: in every fairest policy of the Boolean set the smaller total is below the one of LRLRLRLRLRRLLRRLRL. |
| `not_conjecture16At_9` | 18 items: no fairest policy of the Boolean set is min-max optimal. |
| `not_optimal_in_set_9` | The same if only policies of the Boolean set compete. |
| `boolean26_worse`, `no_optimal_in_set_13` | 26 items: no policy of the Boolean set is min-max optimal. |
| `not_conjecture16` | Conjecture 16 is false. |

## Definitions

* `play` is the game: at each turn the player takes the item with the largest own value among those left. It has separate arguments for the values that decide the choice and for the values that are counted. In the game they are the same; the proof of the recursion needs the general form.
* `outcome w π` has the two totals for the policy `w` and the ranking `π`. `luis w` and `rita w` are the averages over all permutations `π`, and `adv w` is the difference.
* `rows w` is the partition of the word, `rank w` its size, and `Dominates` compares the sums of the first k rows. The three partitions in the example on page 18 of the paper are checked.
* `Conjecture10At n` is Conjecture 10 for 2n items, for two different policies. `Conjecture10` says it for all n.
* `InBooleanSet`, `FairestInBooleanSet` and `MinMaxOptimal` are the notions in Conjecture 16. There are always at least two fairest policies, since the players can be exchanged. `Conjecture16At n` asks only that **one** of them is min-max optimal. So its negation is the strong one.

## Not in the file

Conjecture 10 for up to 70 items, Theorem 11 of the paper, the example with 76 items, the min-max optimal policies among all words, and that the policy `F18` is a fairest one (no theorem needs this). These are in [PROOF.md](../PROOF.md) and [check.py](../check.py).

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib v4.33.1. The check takes about five seconds and ends with `LEAN CHECK PASSED`.

The Lean proof was written by a Claude model (Anthropic). Another AI session compared all definitions and statements with the paper. No human expert has checked it.
