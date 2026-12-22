# How the Lean statements match the paper

Source: Olson, Goluskin, Schultz, Doering, Physica D 415 (2020) 132748, arXiv 2004.07204v2. Equation numbers are those of arXiv v2.

| Lean | Paper |
|---|---|
| `State`, order ψ11, ψ01, ψ12, θ11, θ02, θ12, ψ03, θ04 | the eight HK8 variables |
| `lin`, `nonlin`, `field` | right-hand side of Eq. (10), split into linear and quadratic parts |
| `Phi` | Φ = 1 + (2θ02 + 4θ04)/R, whose time average is N |
| `quad c b a` | an arbitrary real polynomial of degree at most 2. No symmetry or form is assumed. `a` need not be symmetric |
| `S` | S = U − Φ − f·∇V, with the derivative taken by Mathlib's `fderiv` |
| `IsSOS` | equal, as a function, to a finite sum of squares of real polynomials in 8 variables |
| `sosBounds`, `nonnegBounds` | all U certified by some quadratic V, with S a sum of squares, or only S ≥ 0 |
| `RL1`, `RL2` | R_{L1}, R_{L2} |
| `Rprime` | Eq. (39), case k > k′ |
| `mu`, `reducedU` | Eqs. (D.7) and (D.6). The set {reducedU : c5 ≥ 0, c8 > 0} is the feasible set of (D.5) without c8 = 0. There the formula (D.6) divides by zero. That case is infeasible for the full problem, see section 6 of `proof.md` |
| `rr`, `rho`, `quartic`, `value` | r, ρ, q and 1+2g of `proof.md` |

## What is proved

- `HK8.main`: for k > 0, σ > 0, (5k²+11)R_{L1} < (5k²−4)R_{L2} and R > R′(k), the quartic has a root in (0,1), and for every root m in (0,1) the number `value` is the least element of `sosBounds`, of `nonnegBounds` and of the reduced problem's values.
- `HK8.regime_iff`: the hypothesis on k is the polynomial inequality 30k⁶+144k⁴+90k²−267 > 0. The paper defines k′ by equality in this condition.
- `HK8.third_regime`: for all k > 0 and R > (R_{L1}+R_{L2})/2, no quadratic V certifies a value below the paper's bound (49).

## What is not in Lean

- Uniqueness of the root in (0,1). `main` holds at any root, so the optimal value does not depend on this.
- That 30x³+144x²+90x−267 has one positive root, k′² ≈ 1.0064 (immediate, since it is increasing for x > 0).
- The parametric form, the remarks on (D.1), the large-R expansion, the hand proof that (49) is attained, the statement about square-root formulas, the two regimes with R ≤ R′ (section 8(e)), and the remark on symmetry (section 9). These are in `proof.md`.
- The link from U to time averages of trajectories. That is the standard argument in the paper.

`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for all three theorems. The file has no `sorry`, `native_decide` or added axioms. Built with Lean 4.33.1 and Mathlib.
