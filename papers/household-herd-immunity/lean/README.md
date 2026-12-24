# The Lean proof

[HouseholdHerdImmunity.lean](HouseholdHerdImmunity.lean) proves two conjectures in Lean 4 with Mathlib, for every common household size n ≥ 2 and every law of the infectious period with finite mean:

1. The approximate disease-induced herd immunity level is larger than the vaccine-induced level. This is Conjecture 4.12 of F. Ball, L. Critcher, P. Neal and D. Sirl (J. Math. Biol. 87, 2023, 83).
2. The level is higher still if contacts outside are replaced by contacts inside the household during the first epidemic. This is Conjecture 6.2 of the thesis of L. Critcher (Nottingham, 2025).

Both are proved **as statements about the formulas of the 2023 paper**. The file also proves that the two main formulas, (2.2) and (2.5), describe an epidemic in one household. The other links to the population are not in Lean, see [below](#not-in-the-file).

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The definitions

The numbers in brackets are formulas of the 2023 paper. All definitions are for one household size n.

| Definition | Meaning |
|---|---|
| `phi Pr T lamL k` | φ_k = E e^(−λ_L k T), for a random variable T on a probability space |
| `beta φ k`, `mu φ n` | β_k and the mean size μ_n of an outbreak in a household, (2.2) |
| `P φ p n v` | the chance that v of n persons are infected, if everybody escapes infection from outside with probability p: the solution of the system (2.5) |
| `infected φ n p` | the mean of v / n for this law, (2.4) |
| `RU φ c n z` | the threshold parameter R_U(z) after vaccination of a fraction z, (3.1), with c = λ_G E[T] |
| `RDI φ c n p` | the threshold parameter R_DI after the first epidemic (proof of Theorem 4.11 there) |
| `IsVaccineLevel φ c n z` | 0 ≤ z ≤ 1 and R_U(z) = 1 |
| `IsDiseaseLevel φ c n h` | for some factor 0 < κ ≤ 1 of the global rate, the first epidemic infects the fraction h > 0, with p = e^(−κch), and then R_DI = 1 |
| `outbreak E i s F` | an epidemic in one household, one infected person after the other: `i` infected persons whose contacts are not yet counted, `s` susceptible ones. Each infected person misses each susceptible one with the same random probability y = e^(−λT). The value is the mean of F(number of persons who are still going to be infected). `E` is the mean over y |
| `household E p n F` | the mean of F(number of infected persons) in a household of n persons who escape infection from outside with probability p |
| `Rnext φ ψ c n p` | the threshold parameter for the next epidemic, with the ordinary local rate (φ), after a first epidemic with another local rate (ψ). For ψ = φ it is `RDI` |
| `IsLevelAfter φ ψ c n κ z` | a first epidemic with the local rate of ψ and the global rate κ λ_G infects the fraction z > 0, and then `Rnext` = 1 |
| `IsThesisLevel Pr T lamL lamG n z` | the level of the thesis: `IsLevelAfter` for some factor α of the global rate, 0 < α < 1, and the local rate (1 + λ_G (1 − α) / (λ_L (n − 1))) λ_L |

`beta` and `P` are defined by recursion. The theorems `beta_eq` and `P_eq` say that they solve the equations as they stand in the 2023 paper.

## The theorems

| Theorem | Statement |
|---|---|
| `herd_immunity` | **The first conjecture.** Let T ≥ 0 be a random variable that is not almost surely 0, λ_L > 0, λ_G > 0 and n ≥ 2. Then every vaccine-induced level is smaller than every disease-induced level |
| `levels_exist` | If also E[T] is finite and R_* = λ_G E[T] μ_n > 1, then both levels exist, and the disease-induced one is unique |
| `more_infection_inside` | **The second conjecture.** Under the same conditions, and if E[T] is finite, every disease-induced level is smaller than every level of the thesis. So it holds for every solution α |
| `level_after_gt` | The same for every local rate λ' > λ_L and every factor of the global rate during the first epidemic |
| `RDI_add_gap_le_Rnext` | If the first epidemic with the larger local rate (escape probability p') infects at most as many persons as the ordinary one (p), then p < p', and `Rnext` − R_DI is at least (c/n) · β_n · (p'ⁿ − pⁿ) |
| `household_choose` | The formula with the change of measure for the infectious periods, (10) in the paper |
| `formulas_describe_epidemic` | The solution of (2.5) is the law of the number of infected persons in the epidemic `household`, and μ_n in (2.2) is the mean size of an `outbreak` that one person starts |
| `one_sign_change` | The inequality for sequences behind the proof. It needs no probability |
| `RU_add_gap_le_RDI` | If at least as many persons are vaccinated at random as the first epidemic infects, then R_U < R_DI, and the difference is at least (c/n) · β_n · (pⁿ − (1 − z)ⁿ) |
| `beta_pos` | β_k > 0 for k ≥ 1, if φ₀ = 1 and φ decreases strictly |
| `admissible_phi` | The numbers φ_k of an infectious period have all properties that the proof uses |

If E[T] is infinite, Lean gives the integral the value 0. Then there is no vaccine-induced level in the sense above, and `herd_immunity` says nothing. The 2023 paper assumes a finite mean.

## Where the proof differs from the paper by hand

* The paper gets the common weights from a random graph. Here they come from the formulas (2.2) and (2.5) by algebra.
* The paper sees that the weights are positive because they are probabilities. Here β_k is written as a sum of products of differences φ_i − φ_j with i < j.
* The paper describes the epidemic in a household by a random graph. Lean counts the contacts of one infected person after the other. The formula with the change of measure is then an induction over the number of persons. That fewer persons, or shorter infectious periods, give fewer infections is also proved by induction, without a coupling.
* The function G is convex because its derivative m²/(1 − p e^(−m)), up to a constant factor, increases in m. The second derivative is not needed.

## Not in the file

* That R_U, R_DI and `Rnext` are the threshold parameters, and the limit of many households. Here the paper follows the 2023 paper and the thesis.
* That the epidemic in the file, one infected person after the other, has the same law as the epidemic in continuous time or the random graph of the paper. This is a standard fact: the order in which contacts are counted does not matter.
* That a level in the sense of `IsThesisLevel` exists. The paper has a proof by hand. Nobody has proved here that it is unique.
* That there is only one vaccine-induced level. The theorem holds for each one.
* The gap between the levels (Remark 2 of the paper), the exact disease-induced level, households of unequal size, the figure and the numbers.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes a few seconds and ends with `LEAN CHECK PASSED`.
