# Checkpoint · 2026-12-20 · DONE

## Current state

First session. The quick prior check (unpublished note) found no matching earlier theorem within its coverage. [README.md](README.md) summarizes the all-m theorem and commands. [proof.md](proof.md) proves the requested bound, a sharper bound requiring an ordinary horizon at most 16m/ε², and an alternative optimization giving both prefix length and period length ceil(2m/ε). This meets the success rule for every positive integer m. No exact generic algorithm or polynomial running-time guarantee is claimed.

## Methods and obstacles

* Appending residual jobs in place can violate size order. The target's re-sort and loss allowance can be avoided. Raise the small prefix entries to d = (m − prefix mass)/(H + m − 1), keep the larger jobs in their bins and insert d-jobs greedily through rank H. Before any insertion at least md space remains. This includes ties, empty input and d = 0.
* Keeping the suffix frequency in the error allows the uniform test to improve the dependence on m. Ceiling caps, integral at the block end, make repetition safe. Repeating the old suffix in arbitrary order would not itself certify these caps.
* Optimizing the residual shares directly reduces the number of explicit test ranks. Rationality alone supplies no short period bound in the argument. Rounding the shares by a finite cap pass and rebuilding the block gives the stated length guarantee. The sharper rate for this alternate objective cannot simply be substituted for the plain finite-horizon rate.
* Diagonal selection gives existence only. It does not identify an effective exact optimizer. No failed line of attack remains relevant to completing the requested approximation theorem.

## Checks and next steps

A clean Lean 4.33.1 rebuild using the installed Mathlib passed. All eight printed reports list only propext, Classical.choice and Quot.sound. [The formalization map](lean/README.md) explains scope and model. The complete [check script](check.sh) passed with 11 certificates, six rejected mutations, agreement on 24 vertex sets and 84 additional verified plans. The rational search and Python implementation are paper justified, separate from the Lean proofs. Build outputs were removed. All required sources and small examples remain here. The supplied base was read only.

No additional work is needed for the stated success rule. To reproduce, run the command in README.md. For a separate follow-up on exact optimality one could first test whether a fixed finite-prefix residual optimum admits a continuation satisfying the exact ratio without the rounding allowance. No general implication of this kind has been proved here. The approximation problem is complete. The distance to a computable exact optimizer for every m is unknown.
