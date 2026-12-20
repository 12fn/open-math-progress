# Correspondence between Lean and the paper proof

Run `FC=~/lean/formal-conjectures ./lean/check.sh` at the repository root. The script builds each local module into a fresh directory with the prebuilt Mathlib and pinned toolchain from FC. It uses one Lean worker, prints dependency checks and removes the temporary build afterward. [The recorded output](checks.log) includes the definitions and the main theorem type. The large closed calculations use `decide +kernel`.

## Main statement

In [Codes.lean](Codes.lean), `Nine.weight x` is the number of nonzero coordinates of a vector. `Nine.exactCode K n d` requires a submodule of the functions from `Fin n` to the field K, of finrank four, with every nonzero word of weight at least d and some nonzero word of weight exactly d. The definition matches pp. 1–2 of Kumegawa, Okazaki and Maruta. Linearity identifies minimum distance with minimum nonzero weight. The definition of a submodule does not rule out zero coordinates or proportional coordinate maps.

[Exact.lean](Exact.lean) proves the following statement, with `K` an arbitrary field with a finite enumeration. Natural subtraction is truncated.

```lean
theorem exact_bounds :
    IsGreatest {d | exactCode K 29 d} 23 ∧ IsLeast {n | exactCode K n 24} 30
```

The only additional hypothesis is `Fintype.card K = 9`. Both `IsGreatest` and `IsLeast` include attainment. `Nine.no_29_4_24` is the requested exclusion as a negated existence statement. In particular there is **no external finite premise** in either of these theorems. The final dependency lists contain only `propext`, `Classical.choice` and `Quot.sound`.

## Sections 1–5 of proof.md

Lean works on message vectors. Projectively equivalent nonzero messages occur eight times. This accounts for all differences by a factor of eight.

* [Reduction.lean](Reduction.lean) uses `I = Fin 29`. A family `g` of 29 linear forms evaluates a message on the generator columns. `zeros g x` records the zero coordinates. The putative minimum distance condition, named `small`, bounds their number by five for every nonzero message. `vanish g s` is the common kernel for a set of coordinate indices. `triple_upper` bounds its dimension for a triple by averaging zeros over that kernel, counting the zero message separately. `lower` and `rank_small` give equality for sets of size up to three.
* [Moments.lean](Moments.lean) uses `slice g s` for nonzero messages vanishing on the selected coordinates, and `freq g s n` for those with n zeros. `by_eight` removes scalar orbits. `slice_moment` counts extra subsets of zero coordinates. For s empty these are Section 4's moments. For a singleton they are Section 2's moments, with n equal to j+1. For a pair the deficit count gives `pair_bound`, hence `local_bound`. In particular for a singleton the first two frequencies equal $8f$ and $8(28-k)$.
* [Affine.lean](Affine.lean) defines the eighth-power sum `powerSum`. In `row_poly` the coefficient of the j-th power of one variable has degree at most $8-j$ in the other. The empty rows make these coefficients zero for $j\ge t$ if t rows are occupied. This is equivalent to the factor argument of Section 3. The univariate root count in `grid` forces at most one occupied affine row when some row is empty and support size is at most 15.
* [Pencil.lean](Pencil.lean) proves the line sum identity `pencil`. The line at infinity is chosen through two independent positive points. Such points exist in the application of `large` because the vector positive count exceeds nine. The line contains at least three supported points by the line sum. `chart` and `decomp` count all vectors in the coordinates of this line and the affine complement. If the line is fully supported there are at most eight affine points, otherwise a direction without support forces a parallel class with an empty row. In `sparse_grid`, summing transversely from a positive point forces the unique occupied row to have nine negatives. That contradicts the bound of fewer than 72 negative vectors from the local counts in the small case. This form of the contradiction avoids needing to count the other nine signs.
* [Local.lean](Local.lean) identifies `good g i` with vanishing of the eighth-power sum on the coordinate kernel. This is exactly goodness of the corresponding projection. `bySize` and `sign_eq` translate between numbers of zero entries and the signs in Section 2. `dichotomy` uses `large` to prove $f=0$ or $f\ge7$. `five` sums the inequalities. `not_all` also follows from the global moments.
* [Invariant.lean](Invariant.lean) rules out translation invariance in a nonzero direction. If such a direction u existed, each good form would annihilate u, since otherwise its kernel meets every coset of the direction. The five or more good forms are therefore exactly the five zeros of u. The other 24 kernels have identical sign counts by the explicit projection along u. The resulting equations have no solution. This implements the arithmetic at the end of Section 5.
* [Mixed.lean](Mixed.lean) computes the fourth mixed difference of the eighth-power sum. It is the coordinate product times the six-term quartic of Section 5. When the first three basis evaluations correspond to good points, this difference is precisely the change in the polynomial along the last direction. [Sparse.lean](Sparse.lean) cancels the coordinate product by interpolation along affine lines and proves that vanishing under the additional linear constraint forces all six coefficients to vanish.
* [Frame.lean](Frame.lean) builds coordinates for three good points and combines the previous steps in `kill`. [Exclusion.lean](Exclusion.lean) first proves a fourth good point must be independent. It then chooses a basis adapted to four good points and derives a contradiction from a fifth. `Nine.upper_bound` says some nonzero message has at least six zeros.
* [Codes.lean](Codes.lean) derives characteristic three from cardinality and takes the code itself as the message space. `code_upper` uses the first 29 coordinate maps, padding by zeros if needed. It obtains a nonzero word of weight at most $23+\max(0,n-29)$ at any length n.

## Section 6

[Witness.lean](Witness.lean) lists the 30 columns of [the matrix](../cert/generator.txt) as quadruples. Digit n represents $n\bmod3+\lfloor n/3\rfloor i$ for $i^2=-1$. The predicate `hit` tests divisibility of both components of the dot product by three. `checked` combines nine kernel computations covering every four-tuple of digits. The all-zero message is exempt. [Field.lean](Field.lean) proves separation of components using the conjugate, and shows that the digits cover the field. [Distance.lean](Distance.lean) proves that `hit` detects exactly the zero entries, giving at most six such entries.

`Nine.root` in Codes.lean obtains i from a generator of the unit group. `Nine.encode` in Exact.lean is a linear map from four copies of the field. `attain` transfers the bound on the list to the selected columns, proves injectivity, obtains rank four for the image, and uses `code_upper` to show equality. The two applications use the 29-column prefix and the whole list. [mutation.py](mutation.py) matches the formal matrix to the text certificate and checks that replacing the first row by zeros breaks the first kernel decision.

## Separate computational theorem, Section 7

`Nine.Planar` in Reduction.lean expresses the 28-point property using linear forms on a three-dimensional message space and ignoring one index. Pairwise common kernel dimension one means distinct projective points. Nonzero messages define the lines in the dual plane. `Nine.exclusion` proves the implication from this property using the count of 29,232 message-triple incidences. The planar property itself is verified by the separate Python/C++ certificate replay. The final theorems in Exact.lean instead use `Nine.upper_bound` and require no proof of the stronger planar property.
