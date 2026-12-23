# The Lean proof

[WaningVaccination.lean](WaningVaccination.lean) proves the theorem of the page and Conjecture 4.3 in Lean 4 with Mathlib: at most one endemic equilibrium, and existence exactly above the threshold. It has no `sorry`, and it uses only the three standard axioms of Mathlib (`propext`, `Classical.choice`, `Quot.sound`). The last lines of the file print them.

**Definitions to read first** (Part 2 of the file)

| name in the file | meaning |
|---|---|
| `IsEquilibrium` | the equations (4.7) of the paper with the derivatives set to zero, all shares ≥ 0, total 1 |
| `IsEndemic` | an equilibrium with infected share i > 0 |
| `Bk`, `Ak`, `sHat`, `rHat` | the formulas (4.8) and (4.9) of the paper for the disease-free equilibrium |
| `Reta` | the effective reproduction number (4.11), with R0 = β/(γ + μ) |

**Theorems.** Assumptions everywhere: k ≥ 1; β, γ, μ > 0; the waning rates `c 1`, …, `c k` > 0; the vaccination rates `ηs`, `η 1`, …, `η (k-1)` ≥ 0; the susceptibilities `σ 1` ≤ … ≤ `σ (k-1)` in [0, 1]. Each of them is written out in the statements.

| name in the file | statement |
|---|---|
| `endemic_unique` | two endemic equilibria are equal |
| `endemic_exists_iff` | there is an endemic equilibrium if and only if `Reta` > 1 |
| `endemic_equilibrium` | `Reta` > 1: exactly one endemic equilibrium. `Reta` ≤ 1: none |
| `conjecture_4_3` | k > 2 and σ j = j/k: there is a unique endemic equilibrium if and only if `Reta` > 1 |
| `disease_free_unique`, `disease_free_formula` | there is exactly one disease-free equilibrium, and it is given by (4.8) and (4.9) (the second theorem needs no assumption on σ) |
| `Reta_no_vaccination` | without vaccination `Reta` is R0. With `endemic_equilibrium` this gives Proposition 4.1 of the paper |

**How the statements were read.**

- The shares $`r_0,\dots,r_{k-1}`$ are the first k entries of a sequence `r : ℕ → ℝ`. The other entries are set to 0 by the last clause of `IsEquilibrium`. Otherwise "exactly one" would make no sense for sequences.
- The paper asks for a condition (4.1) on the waning rates, which ties them to a number ω > 0. For given rates it only says what ω is. So it does not restrict the rates, and it is not in the file.
- The paper allows vaccination rates ≥ 0 for all groups. The same is assumed here.

**What is not in the file:** that all shares of the endemic equilibrium are positive (the file has ≥ 0, and i > 0; the rest follows directly from the equations, see Lemma 1 in [PROOF.md](../PROOF.md)), stability, the example with three equilibria, and the remark on the concavity in the supplement.

**How to check it.** The file was compiled with Lean 4.33.1 and Mathlib v4.33.1. In a project with this version of Mathlib:

```sh
lake env lean WaningVaccination.lean
```

It takes a few seconds and prints the lists of axioms. `check.sh` of the page does not run Lean.

The Lean proof was written by a Claude model (Anthropic). A second, separate AI session compiled it with the same versions on 23 December 2026 (no errors, no warnings, the three axioms above) and compared the definitions with the equations (4.7) to (4.11) of the paper. No human expert has checked it.
