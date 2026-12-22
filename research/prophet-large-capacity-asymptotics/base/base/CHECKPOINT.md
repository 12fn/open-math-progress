# Checkpoint, 2026-12-20 local time

**DONE for the stated general target.** No earlier checkpoint was present. Read [README.md](README.md) for the formula, commands, scope and verification status. PRIOR.md (unpublished note) records the initial check. No matching settlement was found. Access to some dynamic catalogs was incomplete. All new material is outside the supplied base directory.

## Current state

* [proof.md](proof.md) §§1–7 prove the exact minimum for all capacities and both inequalities, including finite realizations. The high-block argument uses the conditional first success to form the mixture, then unconditional suffix couplings to bound deficits. The total price drop is at most one for each mixture member. The polynomial perturbation works already with more than $k-s$ distinct negative roots.
* Sampling the shifts gives a first-failure time, and an independent second copy evaluates the denominator. The resulting bound on the ratio allows a uniform collision estimate on the first $k$ Poisson points in total. Equation (9) is a certified stopping rule. Thus the success criterion is fully reached at the paper-proof level. The grid is finite but expensive.
* [lean/Jackpot.lean](lean/Jackpot.lean) passed Lean 4.33.1 with Mathlib. See [scope](lean/README.md). The proof outside those lemmas has not been kernel checked or externally refereed.
* The additional §8 calculation proves $`0.72\le\rho_4<0.721596`$. The search generated [four.tree](four.tree) in about 36 seconds. A separate [verifier](check_four.py) checked all 323,557 leaves with tighter independent arithmetic. [verify.py](verify.py) rejected four corrupted trees and checked the 6,149-offer list directly. The general small-grid, path and direct finite tests all passed. No background jobs remain from this work.

## Trials and limitations

* An initial branch search using total log failure and ordered individual contributions to it subdivided broad, unimportant regions. Altering the split priority still got stuck resolving nearly saturated blocks. Those prototypes were stopped. They are superseded by the proof of monotonicity of matched Poisson means via real roots and log concavity. The surviving [search](boxes.py) covers just six coordinates at $k=4$. Its choice of branch is immaterial to verification.
* The direct exhaustive grid is a worst-case termination proof. Only small instances of that grid were run. The extra lower bound has its own certificate and does not rely on convergence of the relaxed search. A short exploratory large-denominator Fraction comparison was stopped and replaced by scaled integer calculations under the memory scope. The small-grid enumerator was changed to stream choices to avoid materializing the parameter pool.
* No reduction to pure Poissons in all blocks has been proved. The broader unrestricted-law problem remains separate. See [CONJECTURES.md](CONJECTURES.md).

## Next steps if extending

No remaining step is required by TARGET.md. For further audit, reconstruct the linear cell equations in §2 and independently check the first-$`k`$ collision coupling in §7. For a stronger result, study whether equal matched means within a block optimize the §8 relaxation, starting with derivative comparisons for adjacent means on the ordered domain. The last block is immediate, earlier blocks affect later ties. There is numerical evidence but no general proof of this stronger statement. For more formal coverage, the next Lean goal would be the survival-time representation and the two-copy continuity estimate (8).
