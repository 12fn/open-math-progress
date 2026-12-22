# Exact counts for every pin arrangement, coincident pins included

> **Status: weaker than the main theorems.** Written by the AI referee (Anthropic Claude) and checked by one more AI session, the one that built this page, from the same vendor. No human has read it.
>
> *Note by the page builder.* The text below is the referee's. I went through the proof line by line and found no error. I also wrote my own exact test, [coincident_pins.py](../coincident_pins.py). It agrees with the count and with the number of `s` values for all 275 coincidence patterns with n = 3 to 6. An earlier version of the program also covered the 877 patterns with n = 7. The test has two limits. Its pins are random points modulo a prime, so it does not test three or more different pins on one line. Where `s` cannot tell assemblies apart, it checks the count with multiplicity only.
>
> *Prior work.* The [prior-work audit](../PRIOR_WORK.md) behind the main page dealt with one distinct pin per moving point. This extension was **not** in its scope. A short search on 22 December 2026 found no statement of the formula, but it is no substitute for an audit. Known cases are listed in [PRIOR_WORK.md](../PRIOR_WORK.md#the-extension-to-coincident-pins).
>
> *Two points of wording.* For n = 3, sites two apart are also adjacent, so in consequence 1 all three pins must differ. The "novelty" sentence at the end is overtaken by the search just mentioned.

Notation follows `../proof.md`: `D` is the bilinear squared distance, `X_i` lies on the circle of squared radius `r_i` about `C_i`, `D(X_i-X_{i+1})=t_i`, indices are cyclic, and `n>=3`. "Generic lengths" means `(r,t)` in a nonempty Zariski open set that may depend on the pins. Pins are real. More generally, all that is used is that two distinct pins differ in both isotropic coordinates.

## Theorem E

For pins `C_1,...,C_n` (coincidences allowed) put

* `m` = number of cyclic indices `i` with `C_i=C_{i+1}`,
* `S` = set of sites `j` with `C_{j-1}=C_{j+1}` and `C_j` different from them,
* `I` = number of subsets of `S`, including the empty one, containing no two cyclically adjacent sites.

For generic lengths all complex configurations are simple and their number is

    N(C) = 2^(n+1) - 2^(m+1) I - 2 [m=0].

Consequences.

1. `N(C)=2^(n+1)-4` if and only if `m<=1` and `S` is empty. So pins at cyclic distance two must differ and at most one adjacent pair may coincide. Pairwise distinct pins are not needed.
2. `N(C)=0` if and only if all pins coincide.

### Proof

Use the compactification in `(P^1)^n` and equations (2) of `../proof.md`, with `X_i=(a_i+z_i, b_i+r_i/z_i)`, `A_i=a_i-a_{i+1}`, `B_i=b_i-b_{i+1}`. The total degree is still `2^(n+1)`.

**Boundary points.** If `z_i=0`, an adjacent site `j` has `z_j=0` or first coordinate `a_j+z_j=a_i`. Infinity is the same after swapping the isotropic coordinates. Adjacent zero and infinity are impossible, because those corner coefficients are `-r_i,-r_j`. Consider a maximal run of `k` finite nonzero sites between boundary sites. If `k>=2`, both ends of the run are fixed, so its `k-1` inner lengths depend on `k-2` parameters; generic `t` excludes it. If `k=1` and the neighbours `h,l` are zero and infinity, then `r_j=(a_h-a_j)(b_l-b_j)`, excluded for generic `r`. If `k=1` and both neighbours are zero, then `a_j+z_j=a_{j-1}=a_{j+1}`, so `C_{j-1}=C_{j+1}`, and `z_j!=0` gives `C_j!=C_{j-1}`. Hence `j` is in `S`.

So the boundary points of zero type correspond to the subsets `J` of `S` with no two adjacent sites: `z_j=a_{j-1}-a_j` for `j` in `J`, all other `z_i=0`. The points of infinity type correspond to the same subsets.

**Local length at the point `J`.** By symmetry take zero type. Let `x_i=z_i` for `i` outside `J`, and `u_j=z_j-(a_{j-1}-a_j)` for `j` in `J`.

* *Edge between zero sites with different pins.* The initial form is `A_i(r_i x_{i+1}-r_{i+1}x_i)`, so on it `x_{i+1}=(r_{i+1}/r_i)x_i`.
* *Edge between zero sites with equal pins.* The equation is exactly `(x_i-x_{i+1})(r_i x_{i+1}-r_{i+1}x_i)-t_i x_i x_{i+1}=0`. With `x_{i+1}=k x_i` this is `r_i k^2-(r_i+r_{i+1}-t_i)k+r_{i+1}=0`. Both roots are nonzero, and each is a nonconstant algebraic function of `t_i`.
* *The two edges at `j` in `J`.* Neither has equal pins. Their linear parts give `u_j=x_{j-1}(1-t_{j-1}/r_{j-1})` and `u_j=x_{j+1}(1-t_j/r_{j+1})`. So `x_{j+1}/x_{j-1}` is a nonzero ratio, nonconstant in `t_{j-1}` and in `t_j`.

Thus `n-m` equations have linear initial forms and `m` have quadratic ones. In a common zero of the initial forms, one vanishing `x_i` forces all `x_i` and then all `u_j` to vanish. A nontrivial common zero therefore requires a choice of ratios whose product around the cycle is 1.

If `m>=1` or `J` is nonempty, some factor is a nonconstant function of a length `t_i` that enters no other factor (or, at `J`, of two such lengths). For generic `t` none of the finitely many products equals 1. The initial forms have only the trivial common zero, so the local length is the product of their degrees, `2^m`.

If `m=0` and `J` is empty, the ratios telescope to 1, and the computation (4) in `../proof.md` gives length 2. That computation uses only `A_i!=0` for all `i`.

**Total.** The zero-type points contribute `2^m I + [m=0]`, and the infinity-type points the same. Subtract both from `2^(n+1)`. The generic fiber on the torus is finite, and reduced by §3 of `../proof.md`. If the length map is not dominant the fiber is empty and the formula gives 0.

**Positivity.** If all pins agree then `m=n`, `I=1` and `N=0`. Otherwise let `q=n-m`, the number of cyclic blocks of equal consecutive pins. Then `q>=2`, and we need `I+[m=0]<2^q`. A site of `S` is a block of size one, and independent sites give independent blocks in the cycle of blocks. For `q=2` we have `m>=1`; the two blocks cannot both have size one, so `I<=2<4`. For `q>=3`, `I` is at most the Lucas number `L_q`, and `L_q+1<2^q` (`L_3=4`, `L_4=7`, and `L_{q+1}<=2L_q`). QED

Consequence 1 is read off. For `m=0` the formula gives `2I+2=4` iff `I=1`; for `m=1`, `4I=4` iff `I=1`; for `m>=2` at least 8 is subtracted.

## Values of the scalar `s=D(X_1-C_2)`

Assume the pins are not all equal and the lengths are generic. The number of distinct values of `s` is

| pins | distinct values |
|---|---|
| `C_1=C_2` | 1 (`s=r_1`) |
| `C_1!=C_2`, not all pins on one line | `N(C)` |
| `C_1!=C_2`, pins collinear, `C_2,...,C_n` not all equal | `N(C)/2` |
| `C_2=...=C_n!=C_1` | `N(C)/4 = 2^(n-2)` |

*Proof.* The first line is clear. Let `C_1!=C_2`. By Theorem E the length map is dominant, so the `X_i` of a solution are independently generic. Let `Y` be a solution with the same `s`. The argument of `../proof.md` §4 up to the construction of `H` uses only `C_1!=C_2`, nonzero radii and generic sides. It gives an isometry `H` fixing `C_n`, algebraic over `X_1`, with `Y_i=HX_i` for `i=1,n-1,n`. The descent `D(H^{-1}Y_i-X_{i+1})=D(X_i-X_{i+1})`, with `X_{i+1}` generic over the remaining data, gives `Y_i=HX_i` for all `i`.

For `i>=2` the point `X_i` is generic over `X_1`, hence over `H`, and both `X_i` and `HX_i` lie on the circle about `C_i`. So `H` fixes `C_i` for `i=2,...,n`.

If these pins are not all equal, `H` is the identity or the reflection in the line through them. It is then constant, so the genericity of `X_1` gives `HC_1=C_1`. The ambiguity is exactly the pointwise stabilizer of all pins, which gives lines two and three.

If `C_2=...=C_n=c`, then `HX_1` has the same distances to `C_1` and `c` as `X_1`. So it is `X_1` or its mirror image in the line `C_1c`, and for each there are two isometries fixing `c`. All four `HX` are solutions, and they are generically distinct. Here `m=n-2`, `S={1}`, `I=2` and `N(C)=2^n`. QED

## Graph version

**Corollary.** Let `H` be a Laman graph with vertices `B` and `M`, where `B` spans `2|B|-3` edges and every vertex of `M` has exactly one neighbour in `B`. Neighbours may be shared. Then every component `K` of the graph on `M` has exactly one cycle, and the generic complex realization counts (modulo direct motions, reflections kept) satisfy

    c(H) = c(H[B]) * product over K of 2^(|K|-k) N(pins around the k-cycle of K).

*Proof.* The edge count of `H` gives exactly `|M|` edges inside `M`. The Laman condition on `B` together with `K` gives at most `|K|` edges inside `K`. So each component has equally many edges and vertices and is unicyclic. In a generic realization of the base, distinct base vertices differ in both isotropic coordinates, so Theorem E applies to each cycle over the algebraic closure of the base data. The Laman condition also prevents all pins of a cycle from being equal.

Trees are attached vertex by vertex. A parent `X_p` is generic on its circle over the pins. Its squared distance to the child's pin is therefore nonzero, being either `r_p` or a nonconstant function on that circle. For generic lengths there are two simple choices for the child, as in `../extensions.md` §3. QED

This removes the word "distinct" from the hypothesis in `../extensions.md` §3.

## Checks

* `code/t2.py`: homotopy continuation for all 71 coincidence patterns with `n=3,4,5`. Every count and every number of `s` values agrees.
* `code/mult.py`: local lengths by Macaulay nullities modulo a prime. All zero-type boundary points have the predicted length in 16 patterns. The resulting configuration counts include `abab` 16, `ababab` 90 and `aabbcc` 112.
* `code/catchk.py`: every applicable splitting of every Laman graph with at most 10 vertices in Zenodo 1245517. There are 3,225 splittings with pairwise distinct neighbours and 34,028 with a shared neighbour. No mismatch.

Novelty of this extension has not been searched beyond the limits stated in `AUDIT.md`.
