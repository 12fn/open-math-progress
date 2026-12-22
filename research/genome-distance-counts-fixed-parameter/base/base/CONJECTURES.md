# Patterns, evidence and status

All statements below concern signed circular genomes with the [target move convention](TARGET.md).

| Statement | Status and evidence |
|---|---|
| Products of \(R_j=x^j+y^j-2z^j\) admit a common operator giving every size-weighted contraction. | **Proved.** [§2](proof.md) and Lean `T_vals` on arbitrary lists. The charges \(1,1,-2\) add to zero, and each satisfies \(h^2+h=2\). These two identities remove the split endpoints and give exactly the diagonal term. |
| The negative \(z\) coefficient after \(n-1\) steps is \(2n!D(p)\). | **Proved.** Equation (6), with the table computation and normalization formalized conditional on the weighted matching recurrence. The matching proof supplies the recurrence. Equation (7) matches all 28,628 signed type counts through 30. |
| Both signed rows and the joint odd and residue histogram have polynomial bit complexity. | **Proved.** Equations (8)–(12) and the bounds in §5. The rows match 1,845 signed entries through 64. The full histogram matches aggregated cycle counts through 30 and literal genomes through 8. |
| More generally any fixed number of additive marks with nonnegative part contributions bounded by a fixed polynomial in the part size can be handled in polynomial time, if those contributions are computable in polynomial time in that size. | **Proved corollary.** Use the corresponding monomials in (8)–(11). At most \(n\) parts each contribute a polynomially bounded exponent, so the fixed-dimensional exponent box is polynomial in size. All norm bounds of §5 are unchanged. |
| The last possible signed distances are \(\lfloor n/2\rfloor\) and \(\lfloor(n+1)/3\rfloor\), with positive counts. | **Proved.** The type \((n)\) has positive count and attains the two upper bounds in §4. Small minimum distances were also checked by breadth-first search through 6. |

No unproved pattern is required for the result. The Pieri route in [TARGET.md](TARGET.md) remains an unused suggestion. No claim is made about optimal time, publication priority or further break sizes.
