# Larger numbers of sites, and one entry of a published table

> The referee for the four-by-three page wrote this note. The four-by-three proof does not depend on it. The [companion proof, Section 7](../binding-polynomials-every-size/proof.md#7-the-original-and-reduced-mixed-volumes) gives a separate derivation of the factorization below. The [second report](../binding-polynomials-every-size/audit/AUDIT-strict-loss.md) checks that derivation.

Figure 8 of [Ren, Martini and Torres](https://doi.org/10.1007/s00285-018-1295-x) lists the mixed volume of their system for several pairs $`(n_1,n_2)`$. With the single-site constants fixed, the mixed volume is an upper bound for the generic number of decoupled molecules up to relabeling. (There are as many unknowns as coefficients, so for generic coefficients all solutions are isolated.) Fixing the margins, as in [proof.md](proof.md), splits off a factor.

**Proposition.** Let $`n_1,n_2\ge2`$. Fix the row and column products of the interactions and let $`M(n_1,n_2)`$ be the mixed volume of the remaining system, which has $`(n_1-1)(n_2-1)`$ equations in as many unknowns. Then the mixed volume of the system in the paper, with the single-site constants fixed, equals $`n_1!\,n_2!\,M(n_1,n_2)`$.

**Proof.** The system has $`n_1n_2`$ unknowns $`w_{ij}`$. Call the $`n_1+n_2-1`$ equations of degree $`(a,n_2)`$ or $`(n_1,b)`$ with $`a,b\ge1`$ the edge equations. They involve only the row products and column products of the interactions, so their exponents lie in the lattice spanned by the row sums and column sums. This lattice has rank $`n_1+n_2-1`$. It is saturated, because the chart in [proof.md](proof.md), section 1, works for all sizes. So there are as many edge equations as the rank, and the mixed volume factors. One factor is the mixed volume of the edge equations. The other is the mixed volume of the images of the interior supports in the quotient lattice, which is $`M(n_1,n_2)`$.

It remains to show that the first factor is $`n_1!\,n_2!`$. With their special coefficients and generic targets the edge equations have $`n_1!\,n_2!`$ simple solutions, one for each way to assign the factors of the two edges. So by Bernstein's bound the factor is at least that number. For the other direction take generic coefficients. The $`n_1`$ equations of degrees $`1,\dots,n_1`$ in the row products have at most $`n_1!`$ isolated solutions by Bézout's theorem. Each solution fixes the product of all column products. Together with the $`n_2-1`$ remaining equations, this gives equations of degrees $`1,\dots,n_2`$ in the column products, with at most $`n_2!`$ isolated solutions. ∎

## Comparison with the table

The values of $`M`$ below were computed with gfan ([program](audit-opus/mv_gfan.py), [output for the larger sizes](audit-opus/mv_gfan.out)). For $`(4,3)`$, [check.py](check.py) also computes it exactly. The [determinant formula](../binding-polynomials-every-size/proof.md) gives all three entries with one size equal to three.

| Sites | $`M`$ | $`n_1!\,n_2!\,M`$ | Figure 8 |
|---|---:|---:|---:|
| (4,3) | 1,128 | 162,432 | 162,432 |
| (5,3) | 34,200 | 24,624,000 | 24,624,000 |
| (4,4) | 91,776 | 52,862,976 | 52,862,976 |
| (6,3) | 1,315,440 | 5,682,700,800 | 1,349,713,408 |

By the proposition, each mixed volume in the table with $`n_1,n_2\ge2`$ is a multiple of $`n_1!\,n_2!`$. The entry printed for $`(6,3)`$ leaves remainder 2,848 on division by $`6!\,3!=4320`$. The same entry appears in the [arXiv version](https://arxiv.org/pdf/1711.06865#page=14), in the journal and in the [report in Computeralgebra-Rundbrief 62](https://fachgruppe-computeralgebra.de/data/CA-Rundbrief/car62.pdf#page=11). The other nine entries with $`n_1,n_2\ge2`$ pass this test. [check_table.py](check_table.py) does the divisions.

The [companion proof](../binding-polynomials-every-size/proof.md) gives 1,315,440 simple solutions per assignment for six and three sites. Multiplication by 4,320 gives 5,682,700,800. This agrees with gfan in both orientations. [Integer elimination](../binding-polynomials-every-size/checks/check.py) and [direct expansion](../binding-polynomials-every-size/checks/independent.py) check the determinant sum separately. The cause of the discrepancy is unknown. No theorem in the paper uses the printed entry.

## Which bounds are attained?

The mixed volumes in the third column are attained for (4,3), (5,3) and (6,3). Attainment for (4,4) remains undecided here. The [strict-loss theorem](../binding-polynomials-every-size/strict-loss.md) proves that the mixed volume is too large whenever both sizes are multiples of five and at least 240 each.
