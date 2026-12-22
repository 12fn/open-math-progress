# What the Lean files prove

Two theorems, both with axioms `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, `native_decide` or added axioms.
**Lean does not contain the differential equation.** The link from the equation to the hypotheses below is the paper proof in `../proof.md`, sections 1 and 2.

## `Split.tie_of_better` (the cutoff argument)

For any real function `e` of `N` real variables, differentiable at a minimizer `a` over the feasible set:

| Lean | Source |
|---|---|
| `Feasible c tot` | (5) and (6), in amounts: `0 ≤ D_i ≤ Dmax`, `Σ D_i ≤ Dtot`, with `c = Dmax`, `tot = Dtot` |
| `tot = m * c` | `m = Dtot/Dmax` is a natural number |
| `OnOff c a` | every amount is 0 or `Dmax` ("bang-bang") |
| `e' (Pi.single i 1)` | partial derivative in the amount `D_i`, which is `1/(2ω)` times the derivative in the rate `a_i` |
| `∃ i ∈ I, ∃ j ∉ I, e'_j ≤ e'_i` for every `I` of size `m` | no strict gap after the `m`-th smallest derivative, which is case (ii) |

Hypotheses: all partial derivatives at `a` are negative, and one feasible point `x` beats every feasible on/off point.
Conclusion: `a` is not on/off, and there is no strict gap at the cutoff.
The lemma `onOff_of_gap` is a formal proof of Theorem 2.7(i) under the stated negativity.

## `Split.even_beats_onOff` (the thirty-day comparison)

`Φ true`, `Φ false` and `Ψ` stand for the maps from the state at the start of one window to the state one day later, for amounts 3, 0 and 2. The structure `DayMaps Φ Ψ` lists what is assumed about them:

* they keep both populations positive and the total at most 1 (`inv`, `inv'`);
* they preserve the componentwise order (`mono`, `mono'`);
* on rational states, `Φ` lies above the explicit rational map `low`, and `Ψ` lies below the explicit rational map `high` (`lower`, `upper`).

These are proved on paper for the model with the coefficients of Theorem 1 and any window length in (0, 1/50]. The rational constants in `Table.lean` are bounds for exponentials. `../checks/verify30.py` computes them with proven rational bounds, and Lean takes them as given. `make_table.py` prints the table from `../checks/certificate30.json`.

Conclusion: thirty days of amount 2 from (1/2, 1/2) end with a strictly smaller total than any sequence of thirty amounts 0 or 3 with at most twenty 3s. The finite table (1020 states) is checked by `decide +kernel`.

`run.py` compiles both files in a temporary folder, checks the list of axioms, and checks that five altered tables are rejected.

## Not covered by Lean

The differential equation, its order preservation, the sign of the dose derivatives, the four comparison bounds, the exponential bounds, existence of a minimizer, the N=2 case of Theorem 1, all of Theorem 2, and everything in sections 6 to 8 of the proofs (Theorems A+ and A, the interval computations, Propositions B, C and D).
