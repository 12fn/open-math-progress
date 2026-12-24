# The Lean proofs

Two files prove the finite case of the [page](../README.md) in Lean 4 with Mathlib. No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

* [Feldman.lean](Feldman.lean): exactly one special arm, good or bad. This contains both halves of the conjecture of Nouiehed and Ross, for every number of arms, every $`n`$ and every $`k`$.
* [FeldmanOdds.lean](FeldmanOdds.lean): several good arms.

| Theorem | Statement in words |
|---|---|
| `Feldman.one_good_arm` | One arm wins with chance `α`, all others with chance `β`, and `0 ≤ β ≤ α ≤ 1`. Arm `j` is the good one with weight `w j`. If a strategy always plays an arm with the largest posterior weight, then no strategy has a larger chance of at least `k` wins in `n` plays. |
| `Feldman.one_bad_arm` | The same with `0 ≤ α ≤ β ≤ 1`. Now `w j` is the weight of "arm `j` is the bad one", and the strategy always plays an arm with the smallest posterior weight. |
| `Feldman.greedy_optimal` | Any finite set of results, any utility with condition (C) of [proof.md](../proof.md) (`s = 1`) or with the reverse inequality (`s = -1`), and one special arm. |
| `FeldmanOdds.greedy_optimal` | Several good arms with a prior of type (P), odds `w j ≥ 0`, a finite set of results, (C), and `g > 0` for every result. |

## Definitions

Whoever wants to know what is proved has to read only these definitions and the four statements. We think this is the point where a human reader is needed most.

**In `Feldman.lean`** (`ι` is the finite set of arms, `X` the finite set of results)

| Definition | Meaning in words |
|---|---|
| `EU v φ law n π u` | Expected utility of the strategy `π` over `n` plays from the fund `u`, if arm `i` has the law `law i`. The strategy is a function: it takes the list of all earlier results, oldest first, and names the next arm. The result `x` adds `v x` to the fund. At the end the utility `φ` of the fund counts. |
| `BV f g h v φ n π w z u` | The average of `EU` over the prior. With weight `w j` arm `j` has the law `f` and all others the law `g`. With weight `z k` no arm is special and all have the law `h k`; the theorems on the conjecture use no such term. |
| `upd p q i w` | New weights after a play of arm `i`: the weight of "arm `i` is special" is multiplied by `p`, every other weight by `q`. Here `p` and `q` are the chances of the result under `f` and `g`. This is Bayes' rule without dividing by the total. |
| `post f g π w l` | The weights after the list of results `l`, if `π` is used. |
| `Greedy s f g n π w` | After every list of fewer than `n` results, `π` plays an arm whose weight is largest (`s = 1`) or smallest (`s = -1`). Ties may be broken in any way. |
| `bern p` | A win with chance `p`, a loss with chance `1 - p`. |
| `pWins α β k n π w` | The chance of at least `k` wins in `n` plays with `π`: each win adds 1, and the utility is 1 if the sum is at least `k`, otherwise 0. |

**In `FeldmanOdds.lean`** `EU` is the same. The others are:

| Definition | Meaning in words |
|---|---|
| `BV c f g v φ n π w u` | The average of `EU` over all sets `S` of arms. The arms in `S` have the law `f`, the others `g`. The weight of `S` is `c` of its size times the product of `w j` over `S`. |
| `upd ρ i w` | The odds of arm `i` are multiplied by `ρ`; the other odds stay. |
| `post f g π w l` | The odds after the list of results `l`. The factor for the result `x` is `f x / g x`. |
| `Greedy f g n π w` | After every list of fewer than `n` results, `π` plays an arm with the largest odds. |

Notes for the reader:

* The weights need not sum to 1, because both sides of the inequality are multiplied by the same total.
* The past arms are not part of the list, since the strategy and the past results determine them.
* A strategy with `Greedy` always exists: play an arm that is largest at that moment. The files do not state this.
* `FeldmanOdds` speaks of the largest odds. That the rule "most likely to be good" is also best in the tie cases is shown on paper only ([proof.md](../proof.md), section 1).

## What Lean does not cover

Continuous pay-off laws, section 3 of proof.md (the limit argument, which for several good arms also covers results with `g = 0` and arms that are surely good), the corollary on discounting, randomised strategies, the failures in section 4, the need for (C), and the addition in [CONJECTURES.md](../CONJECTURES.md).

## Check it yourself

```sh
FC=/path/to/project bash check.sh            # about 15 seconds
FC=/path/to/project bash check.sh altered    # also: four altered copies must be rejected
```

`FC` is a Lean 4.33.1 project with a built Mathlib v4.33.1 (commit `0df444a360eaa60ab8c11dca51a86af692955474`). The check needs up to 6 GB, prints the axioms of the four theorems and ends with `LEAN CHECK PASSED`. Lean also prints a few style warnings, which the script does not show.

The Lean proofs were written by an AI agent (Claude). The AI referee compiled both files, read the definitions and the statements, and wrote down what they say ([report](../audit/AUDIT.md), section 1). No human has checked them.
