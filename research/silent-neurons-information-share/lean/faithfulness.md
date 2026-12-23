# What the Lean file says

[Silence.lean](Silence.lean) was written by the AI agent that wrote the proof. The AI referee compared its definitions and statements with [proof.md](../proof.md). This note was written by the AI session that built the page.

Lean 4.33.1 with Mathlib v4.33.1 (commit 0df444a360ea). No `sorry`, no `native_decide`. The five theorems below use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Theorem | Statement, for every ρ with 0 < ρ < 1 |
|---|---|
| `measure_share_bounds` | Any measurable space, probability measures Q0 ≠ Q1: both divergences are finite, the total is positive, and the share lies strictly between the two limits and above ρ/2. |
| `share_bounds` | The same limits for finite stimulus sets, with sums written out. |
| `half_lt_share` | The conjecture ρ/2 < share for finite stimulus sets. |
| `lower_sharp` | For every ε > 0 there are two different laws on two stimuli whose share is less than the lower limit + ε. |
| `upper_sharp` | The same for the upper limit − ε. |

**Dictionary.** `Q1`, `Q0`: stimulus laws given a spike and given silence. `mix`, `mixM`: P = ρQ₁ + (1−ρ)Q₀. `silence`: (1−ρ)D(Q₀‖P). `spike`: ρD(Q₁‖P). `share`: silence / (silence + spike). For measures, D is Mathlib's `klDiv`. Logarithms are natural; the share does not depend on the base.

**Points to check**

* `klDiv` can be infinite and `toReal` turns that into 0. The theorem therefore states separately that both divergences are finite.
* In the finite case a stimulus with P = 0 has Q₀ = Q₁ = 0, so Lean's 0/0 = 0 does no harm.
* The constants are written out in the statements: `1 + ρ / log (1 - ρ)` and `(1 - ρ) / (-log ρ)`.

**Not in Lean:** that every value in between occurs, the entropy bound on the total, the second-order expansion, [bounded-rates.md](../bounded-rates.md), and the remarks on several spikes per bin.

**Run it:** `FC=/path/to/a/project/with/Mathlib bash run.sh`. The script compiles the file, checks the axioms and replays the result with `leanchecker`. It then changes one constant in `share_bounds`, and Lean must reject that version. The rejection only shows that this proof does not fit the altered statement. That the altered statement is false follows from `lower_sharp`.
