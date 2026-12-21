# Pattern ledger

No open conjecture is needed for the target. All patterns used in the algorithm have general proofs in [proof.md](proof.md). The evidence below distinguishes those proofs from finite checks.

| Pattern | Status and evidence |
|---|---|
| Allowing the gray neighbor contributes \(uD_u(S,j-1)\) for \(j>1\). A common black and gray neighbor is forbidden at total size above one. | Proved by the reversible contraction in §1. Full matching types were compared to insertion through seven. |
| The chromosome variable acts by adding \(u\sum_i\partial_i\) and multiplying the degree-one functional by \(u\). | Proved in §2 and checked coefficientwise by Lean conditional on the matching recurrence. The §6 insertion identity gives a second derivation. |
| The three-variable functional computes all chromosome and residue counts with a shared integer denominator \(2^n n!(n-1)!\). | Proved in §§1–3 and 7. The whole-cycle version is covered by Lean under the matching assumptions. Every coefficient division in the generator is checked. |
| Periodic marks permit the recurrence of order at most \(q\) in (14), even when started at an arbitrary fixed polynomial. | Proved by formal differentiation and linearity in §5. Direct whole-cycle sums checked all 31,744 stored cells without using periodicity. |
| Maximum packing uses the residue-one singletons and can omit residue zero when \(q>1\). Minimal good groups then have length at most \(q-1\). | Proved by deletion and distinct partial sums in §4. The independent search through \(n=20\) allowed all submultisets of actual lengths. |
| For \(k=2,3,4\), the scores are the cycle count, the odd count, and \(b_1+\lfloor b_2/2\rfloor\), respectively, at their corresponding moduli. | Consequences of (12). At modulus 3 the only remaining residue is 2 and its minimal groups are pairs. The one-chromosome regressions include the supplied 3- and 4-break tables at 64. |
| The distance is \(\lceil(n-s)/(k-1)\rceil\). | Published duality, proved for the precise move convention in §4. Breadth-first search checked every matching through seven at \(2\le k\le n+1\). |
| The chromosome marginal is \(\prod_{i=0}^{n-1}(u+2i)\) and the mass is \((2n-1)!!\). | Proved by deletion of a gene in §5. Both totals are checked during inventory computation. |
| Every occupied cell satisfies \(h\le 1+(k-1)d\). The row \(h=n\) has one matching at the maximum distance \(\lceil(n-1)/(k-1)\rceil\). | Proved by counting affected chromosomes and using the constructive upper bound, §§4 and 8. |

## Discarded variants

* Preserving both connectivity conditions forces \(h=1\). The closed gray component must instead be counted, with the common-edge exception above.
* Marking the new derivative alone would already give the wrong value at \(n=1\). The base functional supplies the first factor of \(u\).
* Weight \(2j\) per distinguished occurrence is inconsistent with (4) at \(j=2\). The correct weight is \(j\).
* The old full-type recurrence remains exact. Enumerating those types does not establish the desired bit bound. It is used only for small checks.

The search in [PRIOR_WORK.md](PRIOR_WORK.md) cannot settle attribution beyond the accessible sources. No assertion of priority or of a polynomial exponent independent of \(k\) is made.
