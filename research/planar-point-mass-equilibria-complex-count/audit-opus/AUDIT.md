# Hostile referee audit: physical signed equilibrium count

Auditor: Opus 5.5, 2026-12-20. Scope: `README.md`, `proof.md`, `continuation.md`, `checks/`, `CONJECTURES.md`, and consistency with `base/`.
Claim under audit: for n >= 1, distinct real centres away from the origin and positive masses, the signed system has length
N_n = 2^{n-2}(9n^2 - n + 4) = 6, 38, 164, 576, ...

## Verdict: **SOUND** (with minor presentational gaps, none load-bearing)

I tried to break it and couldn't. The 20-minute provenance is a red flag, but the argument turns out to be short for a structural reason. In isotropic coordinates the squared distances factor, so the signed cover becomes a product of two smooth complete-intersection curves. There the problem is a plain bidegree computation with only three boundary types. I re-derived every local length by hand, and independent exact counts agree through n = 4 (576, a term the authors never checked), and numerical counts agree through n = 3.

## 1. Independent numerics (my code, in this folder)

I used a different formulation from the authors' checks. The variables are (x, y, s_1..s_n) with s_i = 1/r_i, and the equations are s_i^2((x-p_i)^2+(y-q_i)^2) = 1 and X = sum m_i (X-c_i) s_i^3. This scheme is isomorphic to the saturated signed system: s_i^2 d_i = 1 forces s_i to be a unit, and r_i = 1/s_i. Saturation therefore happens automatically, and the authors' isotropic machinery is not used. The authors' check (`checks/saturate.py`) used only **collinear** centres on the x-axis. Mine are mostly non-collinear.

**Exact: Groebner basis mod p, counting standard monomials** (`gb_count.py`, `gb_special.py`, sympy grevlex, with a zero-dimensionality assertion):

| n | data | primes | length | predicted |
|---|---|---|---:|---:|
| 1 | 3 random integer configs | 32003 | 6, 6, 6 | 6 |
| 2 | 5 random non-collinear integer configs | 32003, 1000003 | 38 (x5) | 38 |
| 2 | special: symmetric (+-1,0) equal masses; collinear through origin (1,0),(2,0); (1,1),(2,2); (1,0),(0,1); mass ratios 1:27, 8:1; antipodal (1,1),(-1,-1); mass = -1 mod p | 1000003 | 38 (all) | 38 |
| 2 | centre at origin (0,0),(3,5), m = 2,3 | 1000003 | 20 | 20 (from section 7) |
| 3 | random non-collinear | 32003 | 164 | 164 |
| 3 | special: (+-1,0),(0,2); collinear (1,0),(2,0),(3,0); (1,0),(-1,0),(3,0); (1,1),(-1,1),(0,-1); all equal masses | 1000003 | 164 (all) | 164 |
| 3 | centre at origin (0,0),(3,5),(-2,7), m = 2,3,5 | 1000003 | 128 | 128 (from section 7) |
| 4 | random non-collinear (-33,-18),(22,-35),(47,13),(-42,47), m=15,16,21,13 | 32003 | **576** (1043 s) | 576 |

**Numerical: my own total-degree homotopy** (`homotopy.py`, numpy only, gamma trick, RK4 predictor plus Newton corrector, 4^{n+2} paths, endpoint Newton polish, residual < 1e-9, dedup):

| n | seed | paths | finite endpoints | distinct | max cond(J) | real positive-sheet |
|---|---|---:|---:|---:|---:|---:|
| 1 | 1, 2 | 64 | 6, 6 | 6, 6 | 6.8, 8.5 | 2, 2 |
| 2 | 1, 2 | 256 | 38, 38 | 38, 38 | 12, 8.3 | 3, 3 |
| 3 | 1, 2 | 1024 | 164, 164 | 164, 164 | 41, 747 | 4, 4 |

In each run every path that converged finitely landed on a distinct, well-conditioned root, and the rest diverged. There were no duplicates, which would signal path-jumping, and no shortfalls. This also confirms the claim of generic simplicity for these random real data.

## 2. The proof: line-by-line check

| Step | Claim | My check | Status |
|---|---|---|---|
| Isotropic change | r_i^2 = (z-a_i)(w-b_i); the force pair maps to the z- and w-equations by an invertible linear combination | Direct. The real-geometric meaning is irrelevant because it is a linear change of coordinates over C. | OK |
| Pullback | (z-a_i)/r_i^3 = u_i^2/(u_i v_i)^3 = 1/(u_i v_i^3), and similarly 1/(u_i^3 v_i) | Direct | OK |
| Curve A | A complete intersection of n-1 quadrics in P^n, degree D = 2^{n-1}, smooth. Over z = a_j only u_j vanishes, so there are D points with local parameter u_j. At T = 0 every U_i is nonzero, there are D points, and T is a parameter. | Redone. Smoothness at T = 0 comes from U_k^2 = 1 + (a_j - a_k)T^2 with U_k(0) nonzero. Distinctness of the a_i is needed and is assumed. | OK |
| Cover | The map P° -> E, (u,v) -> (z, w, r = uv), is finite free etale of degree 2^n | The fibre picks u_i (u_i^2 = z - a_i is a unit), then v_i = r_i/u_i, and v_i^2 = w - b_i follows. The rank is 2^n by monic quadratics, so the factor 2^n is exact even for nonreduced E. | OK |
| Bidegrees | F has bidegree (n+2, 3n) and G has (3n, n+2), and (F, G) on T = S = 1 equal the cleared (f, g) | Checked every term, including T^3 prod_{i!=j} U_i of degree n+2 and S^3 prod_{i!=j} V_i^3 of degree 3n | OK |
| Total | D^2(hd + kl) = D^2((n+2)^2 + 9n^2) | Standard for two divisors on a product of curves, since H_A.H_B = D^2 and H_A^2 = H_B^2 = 0 | OK |
| Boundary enumeration | The only boundary points of Y are (u_i = 0, v_j = 0) with i != j, (T = 0, v_j = 0) and (u_i = 0, S = 0) | Redone: T = S = 0 gives F = Z prod U V^3, which is nonzero. T = 0 with S finite forces some v_j = 0, because Z = U_i^2 is nonzero at infinity. A single vanishing index, including u_i = v_i = 0, leaves exactly one surviving summand -m_i prod_{k != i}(...), which is nonzero. No U_i vanishes at T = 0. At most one u and at most one v vanish at a time because the a_i (and b_i) are distinct. | OK, exhaustive |
| Length at (u_i = 0, v_j = 0), i != j | 1 | F = (unit)s + (unit)q^3 + (terms in s q^3) and G = (unit)q + (unit)s^3 + (terms in s^3 q). Substituting gives q(unit + O(q^8)), so the ideal is (s, q). | OK |
| Length at (T = 0, v_j = 0) | 3 | Recomputed equation (6) from scratch: F' = q^3(1 + a_j t^2 - t^3 Σ) - m_j t^3 and G' = q(b_j + q^2 - t^3 Σ') - m_j t^3. G' - F' = q·(unit with residue b_j), so the ideal is (q, t^3). Needs b_j != 0 and m_j != 0. | OK |
| Transposed infinity | 3, residue a_i | The symmetry (T,U,Z,a) <-> (S,V,W,b) swaps F and G exactly | OK |
| Subtraction | D^2[n(n-1)·1 + 2n·3] | (n+2)^2 + 9n^2 - n^2 + n - 6n = 9n^2 - n + 4. Dividing by 2^n gives 2^{n-2}(9n^2 - n + 4), and n = 1 gives 12/2 = 6. | OK |
| Properness | Y is finite | All boundary points of Y have finite colength, so they are isolated. A positive-dimensional component would then be a complete curve inside the affine P°, which is impossible. | OK |
| Koszul / Euler characteristic | length(Y) = intersection number, multiplicities included | Standard: a finite Y makes (F, G) a regular sequence at every point | OK |
| Saturation remark | The cleared polynomial system saturated by prod r_i has the same length | Fine, and redundant with my s-formulation, which gives the same numbers | OK |

**"For EVERY configuration, not just generic".** The only nondegeneracy used anywhere in sections 1-4 is Δ = prod(m_i a_i b_i) prod(a_i - a_j)(b_i - b_j) != 0. Specifically:
- a_i distinct and b_i distinct: smoothness of A and B, and at most one vanishing u (or v).
- m_i != 0: the single-index exclusions and the generator t^3.
- a_i, b_i != 0: the length-3 residues.

For real data, b_i is the conjugate of a_i, so Δ != 0 is equivalent to distinct centres off the origin with nonzero masses. Every step after that is uniform in the parameters: the boundary lengths are computed exactly rather than generically, and the Euler characteristic needs only finiteness. So the all-configuration claim, with multiplicity, is proved. My special-configuration GB runs (symmetric, collinear including collinear with the origin, equal masses) all hit the formula exactly. Positivity of the masses is not even needed: a mass of -1 still gave 38.

**Continuation proof (second proof).** I read it at referee level. The limit classification is (0,0), then (a_i, b_i), then (a_i, b_j). The local scalings (s^2 = ε with quartic R^4 a_i b_i = m_i^2, and s^3 = ε with two cubics) give 2^n + 4n·2^{n-1} + 9n(n-1)·2^{n-2}, which matches N_n. The argument excluding z -> infinity is correct. I did not re-derive the implicit-function details line by line, but they are not needed because the main proof stands alone.

## 3. Consistency

- Formal mixed volume (base): 2^{n-1}(9n^2 + n + 2) = 12, 80, 344 >= 6, 38, 164. The excess is 2^{n-2}(9n^2 + 3n) = 6, 42, 180, which checks arithmetically. The formula is an upper bound, as it must be.
- Real positive-sheet counts from my homotopy are 2, 3, 4 for n = 1, 2, 3. These are below N_n and equal n+1, which is consistent with the paper's n+1 attainability and the small-mass claim in continuation.md. There is no contradiction with the paper. Its only quoted numerics (PHCpack agreement for the formal mixed volume) concern the independent-coefficient count, not this one.
- The origin-centre extension (section 7): my non-collinear checks give 20 (n = 2) and 128 (n = 3), which match N_n - 18·2^{n-2}. The authors checked only collinear cases.

## Issue table

| # | Severity | Issue |
|---|---|---|
| 1 | Minor | The authors' own exact checks (`checks/`) use only collinear centres on the x-axis, which is a special family. This audit supplies non-collinear exact and homotopy confirmation, so the gap is closed here. |
| 2 | Minor | README.md says "all positive masses", but the proof needs only m_i != 0. That is a stronger true statement. It understates the result; it doesn't overstate it. |
| 3 | Minor | Generic simplicity (section 5) is proved by a dimension and separability argument. It holds, and my homotopy agrees (all roots well-conditioned), but simplicity at specific special configurations is not claimed and was not tested. |
| 4 | Cosmetic | Section 1's irreducibility paragraph is unnecessary: the length count doesn't need A irreducible, because smoothness plus the degree of H_A is enough. Harmless. |
| 5 | Note | My GB counts are mod-p computations, which assume good reduction. Two different primes and the homotopy agree, so the risk is negligible. |
| 6 | Note | Section 7 (origin-centre case, the e_P correction and the 116 example) is an optional extension. I verified only its generic value (20 and 128) and not the special-mass formula (8) or the 116 example. |

No issue affects the main theorem.

## Verified vs unverified

**Verified (by me):**
- The exact lengths 6 (n = 1), 38 (n = 2), 164 (n = 3) and 576 (n = 4), including non-collinear and special configurations, by GB mod p in a formulation independent of the proof.
- Homotopy for n = 1, 2, 3 with all roots simple and complete path accounting.
- Every bidegree, the complete boundary enumeration, the local lengths 1 and 3 (hand derivation from the defining sections), the 2^n cover factor, the final arithmetic, the properness argument, and the fact that Δ != 0 is the only hypothesis used.
- Consistency with the base mixed volume, and section 7's generic value at the origin for n = 2 and 3.

**Unverified:**
- The Lean files (not built in this audit).
- The detailed implicit-function steps in continuation.md.
- The special-mass correction e_P in section 7 and the 116 example.
- Novelty: no prior-work search was done here, and the authors' screen was about 3 minutes, so an independent novelty audit is still needed before publishing.

## Files
- `gb_count.py`, `gb_special.py`: exact GB counts
- `homotopy.py`: own homotopy tracker
- `*.log`: raw outputs
