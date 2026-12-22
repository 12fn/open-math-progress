# Patterns and open questions

## Proved

* **Final interval and superadditivity.** Section 1 of [proof.md](proof.md) proves $\Delta(s+t)\ge\Delta(s)+\Delta(t)$, with $\Delta(t)=\binom t2-b(t)$. It follows that the failure set is exactly the integers from $t_0$ onward.
* **Weighted pair assignments.** Rounded incidence thresholds first permit savings at 37, unrounded at 40. These are thresholds for assignments with a weight certificate. Whether a pair assignment without one can save below 37 is open. The sharpness proofs cover nonuniform graphs, nonuniform weights and arbitrary correlated deletion patterns. Sections 2–3 use 26,014 local profiles. The extra marked term is needed by the certificate at two profiles.
* **Unrestricted designs.** Moving labels into cores gives an additional source of savings. The constructions in §§4, 7 and 8 certify costs at 30, 33, 34, 35, 36, 37 and 40. These are individual examples, and taking sums uses §1. No inference that the resulting costs are minimal is justified.
* **Sampling.** When sampling low-cost representatives it suffices to pay for points of multiplicity at least two and a controlled number of exceptional cores. The coefficient in (6) comes from the largest Poisson probability of at least two occurrences divided by the mean. The proof uses the actual finite distribution.
* **Small profiles.** All profiles giving strict savings through 5 have been excluded. At six all profiles of cost at most 13 are excluded. A prefix whose costs begin with $0,1,\ldots,p-1$ is closed through $p$. The five further closed profiles in §6 were checked individually.

## Conjectured or unresolved

* **$`b(6)=15`$ is plausible.** Evidence is equality through 5, the lower bound 14 and six impossible profiles among thirteen at 14. Capped searches through the remaining seven have no evidentiary force for impossibility. A feasible profile at cost 14 would instead give $`t_0=6`$.
* **The least unrestricted failure is unknown in $[6,30]$.** The known example at 30 could be improved. There is no reason from our lower bounds to treat 30 as a conjectural minimum. In the design of §8 the configuration with six full and four mixed exceptions cost 434. Relaxing the rule at vertex 11 gives the certified cost 433. Local tests of some cheaper sets produced short covers. These tests do not optimize the design.
* **Possible direction for the leading coefficient.** Equality in the pointwise sampling estimate would prefer multiplicities near $um/r$ with $`u`$ the positive root in §5. For one pool the multiplicities are fixed when $`r`$ varies. This suggests integrating the finite kernel over several sample sizes before maximizing. There is no claimed improvement from this observation here.
* **Closure beyond the listed profiles should not be assumed.** In exploratory runs on tight profiles 01333 and 02233 with a forced outside point, the search reached states with no further ordinary query. This is a warning against assuming closure for all tight prefixes, not a certified construction. A full example would require explicit checks on the returned edges.
