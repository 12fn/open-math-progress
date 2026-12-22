# Lean scope and correspondence

The source is [Alanazi and Saikia, arXiv:2612.27900v1](https://arxiv.org/pdf/2612.27900v1#page=24), definition on pp. 1–2, equation (1.1) and Conjecture 7.2. Equation numbers below refer to [the proof](../proof.md).

Run `FC=~/lean/formal-conjectures bash lean/verify.sh` in the project root. The script uses the installed Lean 4.33.1 and Mathlib in FC, builds fresh local objects in a temporary directory inside `lean/`, prints dependencies, and tests a modified copy. The original source is untouched. The kernel proofs use only `propext`, `Classical.choice` and `Quot.sound` or subsets. The computation proofs use `decide +kernel`.

## What is proved

* `Tower.startBound` proves the divisibilities of every starting coefficient $7^a c_{a,i}$.
* `Tower.Packed.principal` is an unconditional polynomial coefficient theorem. It verifies the full finite principal-part computation in Section 7 after clearing the common unit, as detailed below.
* `Tower.forced` deduces support restrictions on a finite expansion from independence and a second representation modulo 7. `transitionDvd` combines the resulting restrictions with the Fricke scaling.
* `Tower.blockTower` proves the induction for any block and any number of extractions under `ModularInput`. `Tower.conjecture_of_modular_input` proves the stated divisibility for all $k,n$ under those same hypotheses.

The last theorem is **conditional**. Construction of the actual modular functions and the proof of `ModularInput` are in the paper. The kernel does not establish their existence or the modular interpretation of the polynomial comparison. In particular the transformation laws, Riemann–Roch argument, coordinate identities, polynomial span arguments for the reductions, and passage from principal parts to an analytic equality are outside the formalization. A full development of this modular-curve machinery was beyond the time budget.

## Count and indices

`Tower.P74 n` is the degree-$`n`$ coefficient of the integer polynomial multiplying the factors `factor n d` for $1\le d\le n$. Multiples of 7 contribute 1. Other sizes contribute the ordinary multiplicity sum from 0 through $n$, multiplied by $1+X^d$ if $4\nmid d$. A positive multiplicity of an allowed size therefore has the two possibilities for its first occurrence precisely when overlining is allowed. Terms from larger sizes or higher multiplicities cannot contribute in this degree. This realizes the paper's count, including the empty product at zero, by a finite generating function. The combinatorial identification is on paper.

`Idx` is a block $a\in\mathbb N$ and a row in `Fin 6`. The second index is shifted down by 1 from the paper. `Start` restricts $a$ to $0,\ldots,11$. The table `cRows` is the witness in Section 7 and in `certificate.json`. `weight` is $7^a c_{a,i}$. The 8 in the initial identity is canceled as a unit at 7. The hypothesis `1 ≤ k` and the indexing $4\cdot 7^k(n+1)-1$ prevent any truncation at zero by natural subtraction. Since `P74` takes values in the integers, divisibility is stated in $\mathbb Z$.

## Meaning of the hypotheses

For the concrete families take `B i n` to be $[q^n]B_{a,i}$ and `J i n` to be $[q^{-n}]J_{a,i}$ for $n>0$, with `J i 0` set to zero. The latter family represents **only** principal parts. `extract` takes index $7n$ and `dilatePole` inserts zeros away from multiples of 7.

| Field of `ModularInput` | Justification in the proof |
| --- | --- |
| `independentB` and `independentJ` | Independence of both reductions in Section 3. `Independent7` expresses zero modulo 7 of a combination implying zero modulo 7 of each scalar. |
| `lower` | The argument of (11) puts the extraction of one block modulo 7 in the span of strictly lower blocks. `Spanned` uses integer lifts. |
| `higher` | Equation (14) puts the dilated principal part modulo 7 in blocks $b\ge9+7a$. |
| `transition` | Equations (9) and (12). Multiply by a common integer $D$ prime to 7 to clear the finitely many denominators of both sets of coefficients. Such a $D$ exists by integrality in Section 4 and (13). The resulting two integer arrays $u,w$ satisfy $7^{a+1}u_j=7^b w_j$. The finite supports may be enlarged to their union with extra zero coefficients. |
| `initial` | Equation (16) at every positive coefficient, using (1). The paper proves this by the dimension and principal-part test. |

The kernel induction applies the transition to the first of the remaining extractions. With $d$ extractions its bound for an individual input block is $7^{\max(0,\lceil(d-a)/2\rceil)}$. Combining this with the starting weights at $d=k-1$ yields the same exponent as (17).

## Polynomial witness

For $\mathcal D$ as in the proof put
```math
H=(3,2,25,1,2,2,0,54),\qquad A(X)=\prod_{d\in\mathcal D}
\prod_{1\le j\le71/d}(1-X^{dj})^{H_d}.
```
At degrees below 72, larger indices have no effect. Multiply the difference of the two sides in the Section 7 comparison by $q^{80} A(q)$. Since $A$ has constant term 1 and the difference has no pole of order above 80, vanishing through degree 71 after multiplication is equivalent to equality at orders 80 down to 9. The unscaled comparison here uses $\sum c_{a,i}J_{a,i}$ versus $2q^{-77}-2q^{-49}$.

For each row, `cleared a i` uses the eight exponents
```math
H+\operatorname{reverse}(r_i+a\,r(Z)).
```
They are nonnegative throughout the indicated range. `single` includes $c_{a,i}$ and the shift $80-(-C'_1+6a)$. Thus `comparison.poly` is the cleared polynomial difference against $2(X^3-X^{31})A(X)$. This transcription can be compared directly with the rows in Section 3. `check.py` independently checks nonnegativity, the size bound, and the original Laurent comparison without packing.

`Bounds.lean` associates to each polynomial an evaluation modulo $(2^{1024})^{72}$ and a bound on how much multiplication by it increases the maximum coefficient magnitude. Each operation carries proofs of these facts. `vanishing` proves that an evaluation equal to zero modulo this modulus and a strict bound below $2^{1024}$ on coefficient magnitudes imply zero coefficients through degree 71, by successive division. `Witness.lean` applies these proofs to the specified polynomial. The mutation in `verify.sh` changes $-42$ to $-35$ in a copy, preserving the starting divisibility and breaking the packed equality.

