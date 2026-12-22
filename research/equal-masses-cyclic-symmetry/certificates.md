# Small configurations with independent interval certificates

**Theorem 3.** Each line of [witnesses.txt](checks/witnesses.txt) gives an
equal-mass planar central configuration with full group $`C_k`$ for the
potential indicated. The first four integers are $`k`$, number of rings
$`m`$, exponent $`s`$ (1 for Newton, 0 for negative logarithm), and center
flag $`c`$ (one additional unit body if 1). The remaining numbers are
successive Cartesian pairs for the $`m`$ representatives, within
$`10^{-24}`$ in each component. [checks.txt](checks/checks.txt) lists the tests.

Highlights include two inequivalent 13-body examples with exact $`C_2`$
and a 19-body example with exact $`C_3`$, all with a central body.
The two 13-body examples have smallest positive squared radius respectively
below 1 and above 1 by direct substitution of the first two boxes.
The multiplier is 1, so a similarity between them would have unit scale.
The 20-body $`C_5`$ and 24-body $`C_6`$ examples use four rings without
a central body. The Newtonian list covers every order from 2 to 40 with
at most seven rings. Orders 2 through 10 have examples without a central body. All Newtonian examples here above order 10 have one unit central body. The logarithmic list covers 2 to 7 without a central body. These are upper
bounds on sizes.

## Reproduction

Run `bash verify.sh` from the page folder. To repeat just the full interval proof use

```sh
(cd checks && python3 check.py)
```

Only Python 3.10+ and its standard library are needed. The [checker](checks/check.py)
reads only the witness file. The search and interval method build on the
[earlier fourteen-body page](../equal-mass-central-configuration-half-turn/README.md).
The [starting points](checks/initial.txt) came from floating-point Newton searches.
To try the search for a 13-body seed and separately reconstruct all centers from the saved seeds, run

```sh
cd checks
g++ -std=c++17 -O3 search.cpp -o search
./search 2 6 1 1 15000
python3 -B refine.py | cmp - witnesses.txt
```

Search results may depend on the floating-point environment. Refinement
uses shared interval evaluation routines only to propose improved centers.
The proof does not rely on the refinement, its convergence or any bound
on the approximate inverse before checking.

## Verification argument

Let $`R_j`$ rotate through $`2\pi j/k`$. For each representative $`p_i`$ use
the two residuals
```math
 p_i-\sum_{a,j}' d\,|d|^{-s-2},\qquad d=p_i-R_j p_a,
```
omitting the self pair, and subtract $`c p_i |p_i|^{-s-2}`$. Replace
the first representative's second residual by its second coordinate.
Denote the resulting square map by $`F`$. The matrix subtracted in
a pair contribution is
```math
 |d|^{-s-2}\left(I-(s+2)dd^\top/|d|^2\right)
```
acting on the variation $`\Delta p_i-R_j\Delta p_a`$. For the center
term the second variation vector here is zero. This is exactly the
assembly in check.py, including when $`a=i`$.

The class I uses integer endpoints in units of $`10^{-70}`$, rounding out
by floor and ceiling. Inversion and square root require strict positivity.
Integer square root followed by adding one at the upper end encloses the
true root. To enclose $`\pi`$ the code uses
$`16\arctan(1/5)-4\arctan(1/239)`$ with alternating series remainders.
Indeed the tangent of $`4\arctan(1/5)`$ is $`120/119`$, and subtracting
$`\arctan(1/239)`$ gives tangent one with angle between zero and $`\pi/2`$.
The Taylor polynomials through degree 99 for sine and cosine have errors
at most $`7^{100}/100!`$ on the arguments used. Decimal input centers
are truncated toward zero on the grid (all saved centers fit it exactly).

For center $`p`$ and box $`X=p+[-r,r]^{2m}`$, $`r=10^{-24}`$, the program
evaluates $`F(p)`$ and $`DF(X)`$ by interval arithmetic. A rational point
matrix $`B`$ is proposed by inverting the midpoint matrix at $`p`$ with
rational elimination and truncating entries. The checker verifies
```math
 \|BF(p)\|_\infty<r/2,\qquad
 \|I-BDF(X)\|_\infty<1/2
```
using row sums of entrywise absolute upper bounds in the second test.
The map $`x\mapsto x-BF(x)`$ is consequently a strict contraction taking
$`X`$ into its interior by the mean-value inequality. Both $`B`$ and
$`DF`$ on the box are invertible since $`BDF`$ is within 1 of the identity.
The fixed point therefore solves $`F=0`$ and is nonsingular on the
gauge-fixed representative system.

Rotational covariance supplies all other bodies' equations once the
omitted residual is recovered. The central body, if present, has zero
residual by orbit sums. The total torque of the original residuals is
identically zero by pair cancellation. At a zero of $`F`$ that torque
is $`k`$ times the first representative's positive first coordinate
times the omitted residual, so this residual is zero. Orbit sums also
give centroid zero. Rotation acts transversely to the gauge because
the first coordinate is positive. The multiplier fixes scale and the
full derivative acts by $`s+2`$ in the scale direction. Nonsingularity
here refers to the symmetry-restricted square system.

All squared radii of representatives are strictly positive and pairwise
disjoint on the box. Hence the bodies are distinct and any symmetry must
fix the centroid and preserve each polygon. The rotations are precisely
the prescribed group. The first representative is on the positive
real axis at the root, so any reflection of its polygon has axis angle
$`j\pi/k`$. A further polygon on representative $`z`$ can have such an axis
only if $`\operatorname{Im}(z^k)=0`$. The checker verifies a nonzero
imaginary part on at least one whole representative box using repeated
complex interval multiplication. This rules out all reflections.
