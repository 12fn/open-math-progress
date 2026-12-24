# The Lean proof: two nodes

[GaussLegendreTwo.lean](GaussLegendreTwo.lean) proves in Lean 4 with Mathlib that both upper bounds fail for n = 2. This is Section 2 of [PROOF.md](../PROOF.md).

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

| Theorem | Statement |
|---|---|
| `legendre_two_zeros` | The numbers −1/√3 and 1/√3 are exactly the zeros of (3t² − 1)/2, the Legendre polynomial P₂. |
| `isGaussLegendre_two` | The nodes −1/√3, 1/√3 with the weights 1, 1 are exact for all polynomials of degree below 4. |
| `unique_two` | There is no other rule with two increasing nodes and this property. |
| `bound_two` | For n = 2 the bound π²/(12κ²) is π²/75, and π²/75 < 2/√3 − 1. |
| `quotient3_two`, `quotient7_two` | Both quotients are 2/√3. |
| `not_upperBound3` | The upper bound in Conjecture 3 is false for n = 2. |
| `not_upperBound7` | The upper bound in Conjecture 7 is false for n = 2. |

## Definitions

* `IsGaussLegendre n x w`: the nodes increase, and Σ w_i p(x_i) is the integral of p over [−1, 1] for every real polynomial p of degree below 2n.
* `zbar`, `z`, `alpha`, `kappa` are z̄_i, z_i, α_i and κ of the paper. Nodes, weights and `z` are numbered from 0 in Lean, `zbar` and `alpha` as in the paper.
* `UpperBound3 n` and `UpperBound7 n` are the two upper bounds for one n. The node 0 is left out in the first one, and i = 0 and i = n in the second one.

## Not in the file

The theorem for every even n, the case n = 3, the expansion, and everything that is computed.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib v4.33.1. The check takes a few seconds and ends with `LEAN CHECK PASSED`.

The Lean proof was written by a Claude model (Anthropic). No human expert has checked it.
