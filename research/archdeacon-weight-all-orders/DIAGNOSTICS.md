# Where weight three enters

Use the conventions of [proof.md](proof.md), §1. For odd $`n=2s+1`$, $`s\ge2`$, the original space $`S`$ consists of polynomials in four variables of degree at most $`s-2`$ separately, symmetric within the first and within the second pair. Its dimension is $`\binom{s}{2}^2=Z(n)`$, by choosing an unordered exponent pair for each edge. Take distinct real labels $`t_i`$ and let
```math
\omega_i=1/\prod_{j\ne i}(t_i-t_j),\qquad
\Delta(t)=\prod_{i<j}(t_i-t_j)
```
where the second product uses the four slots of the evaluation tuple. The coordinates are ordered pairs of disjoint edges with the endpoints increasing within each edge. The support consists of the coordinates with $`L\ne0`$.

The cycle identity in [Salazar, Theorems 13 and 16](https://arxiv.org/abs/2611.03515) equates the disjoint-edge contribution on balanced skew matrices to minus the local contribution at shared vertices. In particular, if $`p,q\in S`$, testing with $`pq\Delta`$ kills all shared-vertex terms and stays at degree at most $`2s-1=n-2`$. The resulting identity is
```math
\sum_{ab,cd} \mu_{ab,cd} p(t_a,t_b,t_c,t_d)q(t_a,t_b,t_c,t_d)=0,\qquad
\mu_{ab,cd}= -\tfrac14 L(ab,cd)\omega_a\omega_b\omega_c\omega_d
\Delta(t_a,t_b,t_c,t_d).
```
Salazar's Proposition 11 gives injectivity of evaluation on the support. Projection to just the positive coordinates is still injective, since a function zero there has a sum of nonpositive terms when $`p=q`$, forcing every evaluation on the support to vanish. This is the sign version of the dimension bound, also used by [Balko](https://arxiv.org/abs/2610.34444) for drawings. Swapping edges negates the coefficient, hence the number of positive coordinates is exactly $`C+3U`$. A crossing gives one positive and one negative coordinate and an odd set gives three of each. Small coefficient magnitude does not reduce the number of coordinates.

**Smallest coefficient without changing this argument.** The support count itself forces 3, even on a single odd four-set. For a fixed four-set, the three triangle-pair evaluations of any candidate disjoint-edge signs $`z`$ are $`z_3-z_2,z_1+z_3,z_1-z_2`$ by expanding the triangles through its first vertex. This map is invertible over the reals, so keeping the local rotation term in the cycle identity fixes all three signs. In the last dimension step, the diagonal form on the six coordinates of an odd set has three positive and three negative directions. A totally isotropic subspace of dimension three exists by taking equal coordinates in each reversed pair. Thus the unrestricted isotropic dimension lemma alone cannot charge less than three either. These obstructions apply to the unchanged intermediate steps. They do not rule out further structure of the specific evaluation space, or a smaller true coefficient.

## Experiments

Run `./run python3 diagnostics.py` to reproduce [diagnostics.txt](diagnostics.txt). The program checks the displayed identity at $`p=q`$ for each monomial-symmetrized basis member with consecutive integer labels starting at zero, clearing denominators by a common nonzero constant. It checks full column rank of the positive projection by elimination modulo 1000003, sufficient for full rational rank. For even orders it tests all odd one-vertex deletions, since the original proof uses deletion averaging. Each system is either a two-page example whose score is directly checked, a single cyclic adjacent transposition of one row of this example, or one of 40 independent pseudorandom row systems per order with fixed seed 89371.

As a diagnostic modification, retain just the first pairing on each odd set, in both orders, and all nonzero crossing coordinates. The last column below counts tests with at least one nonzero diagonal moment after this change. All positive projections retained full column rank in the tests, even after trimming. This is evidence only. The original moments all vanished.

|Original order|Sample|Odd-order systems tested|Range of $`C+3U-Z`$|Equality|With $`U>0`$|Modified identity fails|
|---:|---|---:|---:|---:|---:|---:|
|5|swap|20|5–6|0|20|0|
|5|random|40|4–12|0|37|0|
|6|swap|180|0–6|90|90|0|
|6|random|240|0–12|1|227|0|
|7|swap|42|10–12|0|42|42|
|7|random|40|43–72|0|40|40|
|8|swap|448|0–12|168|280|272|
|8|random|320|35–73|0|320|320|
|9|swap|72|15–17|0|72|72|
|9|random|40|173–225|0|40|40|

At order five the polynomial space consists of constants and each reversed pair cancels by itself. The unperturbed examples and their tested deletions always give equality with $`U=0`$. The columns of the raw output give original order, sample, test count, minimum and maximum gap, equality count, count with odd sets, trimmed rank failures, trimmed moment failures, and the maximum $`(Z-C)/U`$ on the **original** sample where defined. That last ratio never exceeds 1/2 here. Its behavior on this sample supplies no universal bound.

The repair in the main proof replaces the real sign identity with an actual drawing parity vector. The independent odd crossing theorem uses a different local detector over characteristic two, permitting arbitrary crossings of adjacent edges.
