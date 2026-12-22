# Faithfulness of the Lean theorem

Read [Statement.lean](Statement.lean) and the definition of `mv` in [Volume.lean](Volume.lean) first. The theorem in namespace `Cel` is

```lean
theorem conjecture_one (n : ℕ) [NeZero n] :
    mv (paper (Fin n)) = (9 * (n:ℝ)^2 + n + 2) * 2^(n-1)
```

The only condition is $n\ne0$. There are no assumptions about a subdivision, the coefficients, a regularity test, or the correctness of a counting algorithm. In particular the left side is defined with Lebesgue measure. The correspondence of this formal statement to [Conjecture 1 on p. 10](https://arxiv.org/pdf/2106.11416#page=10) is the interpretive step for the reader.

## Rows and coordinates

For $I=\mathrm{Fin}\ n$, `Axes I` is $I\sqcup(I\sqcup I)$. An exponent vector belongs to $\mathbb R^{3n}$ with these coordinates. The three vectors `aVec i`, `bVec i`, and `wVec i` are coordinate unit vectors. Index $1$ from (11) becomes the greatest element of $I$. The other indices in increasing paper order occupy $0,\ldots,n-2$. Apply the same permutation to the variables in every row. This is an isometry preserving coordinate volume. The equations are ordered by the same disjoint union, with the force rows occupying the two pivot slots.

| Row in `paper I` | Exponents, writing $p=\top$ | Monomials in (11), after relabelling |
|---|---|---|
| first block, $p$ | $0,e_{a_p},e_{a_j}+3e_{w_j}$ for all $j$ | $1,a_p,a_jw_j^3$ |
| second block, $p$ | $0,e_{b_p},e_{b_j}+3e_{w_j}$ for all $j$ | $1,b_p,b_jw_j^3$ |
| first block, $i\ne p$ | $0,e_{a_p},e_{a_i}$ | $1,a_p,a_i$ |
| second block, $i\ne p$ | $0,e_{b_p},e_{b_i}$ | $1,b_p,b_i$ |
| third block, all $i$ | $0,2(e_{a_i}+e_{w_i}),2(e_{b_i}+e_{w_i})$ | $1,a_i^2 w_i^2,b_i^2 w_i^2$ |

The exponent sets are formal supports. For example, a constant in a difference equation represents the coefficient $x_1-x_i$, which can vanish under specialization. The theorem makes no claim that the volume stays the same after terms are deleted.

## Normalization

`mv S` is the real number
```math
\sum_{T\subseteq J}(-1)^{|J|-|T|}\,\operatorname{vol}
\left(\sum_{j\in T}\operatorname{conv}(S_j)\right),
\qquad J=\mathrm{Axes}\ I.
```
Mathlib's `Pointwise` scope makes addition of sets Minkowski addition, with the singleton zero as the empty sum. The measure `volume` on the function type is product Lebesgue measure. The code uses `volume.real`, the real value of the measure, on compact sets of finite volume. See `lift_cp`, `proj_cp` and the explicit use of `Real.volume_Icc_pi`. There is no division by $(3n)!$. The alternating sum is the usual polarization definition of BKK mixed volume. Equivalence to the square-free coefficient convention follows by cancellation of monomials missing any variable in the homogeneous volume polynomial, as explained in [the paper proof](../proof.md). Lean uses polarization directly.

## Proof dependencies

* [Lower](Lower.lean) proves the supporting hyperplane argument for interior coverage and the behavior of exposed faces under sums and convex hulls. [Dissect](Dissect.lean) proves finite dissection up to sets of Haar measure zero, simultaneously usable on every subset of rows.
* [Volume](Volume.lean) cancels cells with singleton rows in the polarization and evaluates a sum of segments by the linear image of a unit box. [Index](Index.lean) identifies the number of phase assignments killed by the integer edge matrix with its absolute determinant via its cokernel on the integer lattice. A finite kernel on the torus rules out a real null vector.
* [Rule](Rule.lean) combines these steps in `rule`. Each lifted term has an integer exponent and real height. The first component of its score is height plus a real linear functional of the exponent. The second is the corresponding linear combination of phases in $\mathbb R/\mathbb Z$. A `Tie` selects two distinct terms equal in both components and minimal in the first. At zero phases this is exactly an ordinary lower-face tie. `Sharp` requires strict inequality at all other terms. Once the pairs at a slope are fixed, the second components count the determinant by `phase_index`. The hypothesis that the total set of decorated ties is finite is proved in the application.
* [Basic](Basic.lean), [Forces](Forces.lean) and [Rows](Rows.lean) formalize the restrictions in part I of the proof. `Good` uses explicit disjunctions for the possible minimizing pairs. The pivot equalities in `link` identify the two auxiliary symbols $X,Y$ with $A_p,B_p$. [Cells](Cells.lean) constructs the four families. [Complete](Complete.lean) excludes any missing family, and [Count](Count.lean) proves injectivity and counts the labels. `Mu k` is the $k$-torsion subgroup as a subtype, equivalent to `Fin k`. The ordered pairs use the strict order on $I$.
* [Formula](Formula.lean) instantiates $n=m+1$, $h_i=i+1$ for zero-based $i$, $c_i=4n h_i$, $L=n$, $C=4n^2$, $T=10(C+L)$. [Strict](Strict.lean) rules out all extra ties. [Supports](Supports.lean) ties the scores of the literal lifted rows to `Good`. [Theorem](Theorem.lean) proves a bijection with the counted set and applies `rule`, including the factor $2^n$ from `scale`. Finally `paper_eq` in [Statement](Statement.lean) checks that forgetting the heights and applying the scales gives exactly the independent sets in the table.

The formal proof concerns the mixed volume. The alternative Bézout calculation and the application to physical equilibria are paper arguments. No data file participates in the Lean proof.

## Reproduction

From the workspace root with the user-specified built Mathlib installation, run

```bash
FC=~/lean/formal-conjectures systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 bash lean/verify.sh
```

The script removes only the generated local module objects in the build list, rebuilds them in dependency order, and checks the printed dependencies of the final theorem. It uses the toolchain selected by the given FC checkout and no Lake update. Lean 4.33.1 reported exactly `propext`, `Classical.choice`, and `Quot.sound`. No external checker or untrusted evaluation is used in these proofs.
