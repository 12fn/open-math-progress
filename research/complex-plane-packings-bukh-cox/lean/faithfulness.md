# What the Lean statements mean

Read [the paper proof](../proof.md) alongside these files. The formal
results cover the **attainment** part for both sizes. The universal
inequality and the passage from the normalized determinant to an angle
are proved in the paper proof.

## Statements

[Eight.lean](Eight.lean) and [Twelve.lean](Twelve.lean) end with

- $`\mathrm{Plane.eight\_bases}`$, with parameters $`4,\ \mathrm{Fin}\ 4\times\mathrm{Bool},\ 2`$.
- $`\mathrm{Plane.twelve\_bases}`$, with parameters $`5,\ \mathrm{Fin}\ 3\times\mathrm{Fin}\ 4,\ 3`$.

Their common predicate is Plane.Realized in [Bases.lean](Bases.lean).
For $`m,\alpha,r`$ it asserts the existence of $`d>0`$ and two ordered
complex columns $`A_i`$ of length $`m`$ for each $`i\in\alpha`$, with
```math
\det(A_i^* A_i)=d\,[r(1+\sqrt3)-1],\qquad
|\det(A_i^* A_j)|^2=d^2\quad(i\ne j).
```
Here dot is an explicit sum conjugating the first factor. crossDet
is the expanded two-by-two determinant of these dot products.
Complex.normSq is squared modulus. The positive self determinant gives
two independent columns. Orthonormalization divides the off-diagonal
modulus by the geometric mean of the two self determinants, here their
common value. Thus the normalized modulus is $`1/[r(1+\sqrt3)-1]`$,
strictly below one, so the planes are distinct. This normalization
argument is external to Lean.

## Proof map

- [Defs.lean](Defs.lean) uses lexicographic exterior coordinates starting
  at index zero. V4 and V5 have dimensions 6 and 10. simple4 and simple5
  are exactly the nonzero pivot and equations (1). prod4 and prod5 are
  the standard Hermitian products, with prod5 grouped by weight.
  Code asserts simplicity, diagonal $`L`$ and squared off-diagonal modulus
  $`d^2`$ for all distinct indices.
- [Bases.lean](Bases.lean) proves that columns4 and columns5 have precisely
  the prescribed minors, and proves the two exterior inner product
  identities by expanding finite sums.
- [Eight.lean](Eight.lean) proves existence of the positive radical
  parameters, checks row4 from the displayed four-row array with the
  two Boolean signs and uses $`d=2`$. Its arithmetic proof uses no
  decimal constants or input from the search.
- [Quad.lean](Quad.lean) uses index types I of size 82 and J of size 71.
  An integer triple $`(a,i,j)`$ represents $`a x_i y_j`$ in bil. A
  list sums these terms. The system evaluates this on the diagonal.
  Coordinate 0 is the homogenizing coordinate. All paper variable
  indices are shifted up by one. For example 1 represents $`s`$ and
  2, 22, 42, 62 are the real pivots. The analytic proof expands the
  substitution at the integer centre, proves a contraction on the
  closed unit ball of a finite real function space with the sup metric,
  and uses Mathlib's contraction theorem. Good bounds the directions,
  coefficient masses, constants and linear errors. The Lean bounds
  on the latter two are given in the certificate section of proof.md.
- [Witness.lean](Witness.lean) explicitly gives the polynomial system
  and integer data from [twelve.txt](../twelve.txt). An extra first row
  has centre $`10^{24}`$ and zero direction. The entry of a direction
  row at zero-based position $`k`$ is stored as a base-$`2^{36}`$ digit,
  least significant first, with bias $`2^{35}`$. The kernel checks
  the two finite predicates with decide +kernel.
  [Negative.lean](Negative.lean) proves two changed inputs are rejected.
  [Existence.lean](Existence.lean) rescales the solution and proves the
  exact system, positivity of $`s`$ and nonvanishing of all pivots.
- [Bridge.lean](Bridge.lean) reads successive pairs as real and imaginary
  parts. Its lemmas prove each retained Gram entry, each dependence
  and each pivot quadric from the explicit system. The labels gajk
  give weight $`a`$ and representatives $`j,k`$. The dep labels give
  weight and zero-based exterior coordinate. [Complete.lean](Complete.lean)
  recovers omitted entries by Hermitian symmetry and the column
  identities. [Model.lean](Model.lean) combines these facts to prove
  the existence of four simple representatives satisfying (2).
- [Orbit.lean](Orbit.lean) proves the powers with weight factors
  $`1,w,w^2`$ preserve simplicity. It takes $`w`$ among
  $`1,(-1+i\sqrt3)/2,(-1-i\sqrt3)/2`$, proves the Gram formula and
  checks the diagonal and both kinds of distinct pairs.
  [Twelve.lean](Twelve.lean) uses $`d=(\sqrt3-1)/2`$.

## Reproduction

From this directory run

~~~sh
FC=~/lean/formal-conjectures ./check.sh
~~~

The script reads the toolchain and existing Mathlib build in FC, writes
intermediate modules locally, and runs each invocation under the memory
scope. The checked-in Lean files suffice. Optional regeneration with
$`\texttt{python3 -B bridge.py}`$ runs generate.py on import and rewrites
Witness.lean and Bridge.lean. The generators supply proofs and data.
The final theorems are independent of the generators' correctness because
the kernel checks the proofs against the separate geometric definitions.
The two final theorems report only propext, Classical.choice and Quot.sound.
