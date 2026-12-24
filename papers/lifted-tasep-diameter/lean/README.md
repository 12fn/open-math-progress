# The Lean proof

[LiftedTasep.lean](LiftedTasep.lean) proves in Lean 4 with Mathlib the whole theorem of the paper: Conjecture 1 of X. Zhang and W. Krauth is true for all 3 ≤ N < L.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

These definitions are in Section 1 of the file. Whoever wants to know what is proved has to read only them.

| Definition | Meaning |
|---|---|
| `State L` | A set of occupied sites of the ring `ZMod L`, and the site of the pointer |
| `Valid N s` | `N` sites are occupied, and the pointer is on one of them |
| `State.advance s` | First part of a step: the active particle advances if the next site is free, otherwise nothing moves. The pointer is then on the next site |
| `Precedes S q p` | `q` is the first occupied site behind `p` |
| `Step s t` | One step: `t` is `advance s`, or `advance s` with the pointer on the preceding particle |
| `Path s n t`, `IsDist s t d` | A path with `n` steps; `d` is the least number of steps |
| `A N L`, `B N L` | The two packed states of the conjecture, with the pointers on the sites 1 and L − 1 |
| `State.shift c s` | The state `s`, translated by `c` |
| `Conjecture1 N L` | All distances are finite; the largest one is N(L − N) + 2N − 3; and `X`, `Y` have this distance exactly if `X = A + c` and `Y = B + c` for some `c` |

The probability α does not occur. Both kinds of steps are allowed, as for every 0 < α < 1.

## The theorems

| Theorem | Statement |
|---|---|
| `conjecture1` | `Conjecture1 N L` for all 3 ≤ N < L |
| `lower_AB` | Every path from `A` to `B` has at least N(L − N) + 2N − 3 steps, for 2 ≤ N < L. This is the lower bound of X. Zhang and W. Krauth |
| `upper_ring` | Every other pair has a shorter path (N ≥ 3) |
| `upper` | The same for labelled particles on the unrolled ring. This is the main part of the paper |
| `blockA`, `blockB`, `chain`, `turn`, `turn_wall`, `turn_loose`, `directA`, `directB` | The lemmas of Section 3 of the paper |
| `step_iff` | The steps on the ring are exactly the steps of the labelled particles |

The proof follows the paper. One thing is different: the sums over blocks in Section 2 of the paper are replaced by bounds for the displacements of one or two particles, for a ring that is cut at one or two places (`cut1`, `cut2`).

## Not in the file

- The cases N = 1 and N = 2, where the conjecture fails, and the formula for all distances for N = L − 1. These are results of Zixuan He.
- The time reversal and the bound for the mixing time (Section 5 of the paper). There are no probabilities in the file.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
