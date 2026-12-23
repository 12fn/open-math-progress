# The Lean proof

[CoinResonance.lean](CoinResonance.lean) proves in Lean 4 with Mathlib the core of the [page](../README.md). The definitions are at the top of the file, before any proof.

Source of the problem: Shilun Li, *Dynamics and Probability in the Toss of a Coin with Symmetric Inhomogeneous Density*, arXiv 2310.02662v1, page 8.

## What is taken from paper and pencil

With a = 1/I_x, b = 1/I_y, c = 1/I_z and the energy e < b, the advances in one period are h = ±2π and g = 2πW(e). **This is not derived in Lean.** The file starts from these two formulas: `hT` is h, and `W` is the integral. They are derived in Steps 1 and 2 of the page and tested by its program.

## What is proved

No `sorry`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
Notation: q(φ) = a cos²φ + b sin²φ, and `energy a b c φ₀ θ₀` is c + sin²θ₀ (q(φ₀) − c).

| Theorem | Statement |
|---|---|
| `strictMonoOn_W` | If b ≤ a and c > 0, then W is strictly increasing on (c, b). |
| `resonant_iff` | Let h = 2π or h = −2π. Then m₁h + m₂·2πw = 0 for some (m₁, m₂) ≠ 0 in (1/2π)ℤ² if and only if w is rational. |
| `countable_resonant_phi` | Let a > b > c > 0 and sin θ₀ ≠ 0. Only countably many real φ₀ have energy below b and a resonance. |
| `volume_resonant_phi` | So the resonant φ₀ in [0, 2π) have Lebesgue measure 0. |
| `volume_resonant_plane` | Let a > b > c > 0. The resonant pairs (φ₀, θ₀) with 0 < θ₀ < π and energy below b have area 0. |
| `volume_resonant_five` | The resonant (φ₀, θ₀, I_x, I_y, I_z) with 0 < I_x < I_y < I_z, 0 < θ₀ < π and energy below b have Lebesgue measure 0 in ℝ⁵. |
| `energy_lt_iff` | "Energy below b" is the condition c₁ > 0 of the source, with c₁ from its formula (15). |
| `strictAntiOn_Wt` | In the tumbling case the integral (1/2π) ∫ p/√((a − p)(e − p)) dχ, with p = b cos²χ + c sin²χ, is strictly decreasing for e > b. |
| `countable_exceptional_phi` | Let a > b > c > 0 and sin θ₀ ≠ 0. For all but countably many φ₀ the energy is not b, and the integral that belongs to the case is irrational. |

## Notes

* φ₀ runs through all real numbers in the plane and in ℝ⁵. This is more than [0, 2π).
* In Lean 1/0 = 0 and the root of a negative number is 0. This does no harm: for c < e < b, and for b < e in the tumbling case, the product under the root is positive.

## What is not proved

* The formulas for h and g, see above. In the tumbling case, that the rotation number differs from the integral by an integer.
* The continuity of W, its limits, and that resonant angles exist in every open set.
* What follows for the probability of heads. Nothing is said about whether the result is new.

## How to check it

The file was compiled with Lean 4.33.1 and Mathlib v4.33.1 (commit `0df444a360eaa60ab8c11dca51a86af692955474`):

```sh
export FC=/path/to/project   # a Lean 4.33.1 project with a built Mathlib in .lake/packages
./check.sh                   # a few seconds, should end with LEAN CHECK PASSED
```

The Lean proof was written by a Claude model (Anthropic). Two other AI sessions compiled it and read its statements. No human expert has checked it.
