# Hostile referee audit: mixed rational power-law equilibrium count

Auditor: Claude Opus 5.5 (independent referee pass), 2026-12-21.
Object: `README.md`, `proof.md`, `continuation.md` in this folder. Claim: for every n ≥ 1, reduced
e_i = p_i/q_i > 1, Q = ∏q_i, and every parameter with Δ = ∏(m_i a_i b_i)∏_{i<j}(a_i−a_j)(b_i−b_j) ≠ 0,
the scheme r_i^{q_i} = (z−a_i)(w−b_i), (z,w) = Σ m_i r_i^{-p_i}(z−a_i, w−b_i) in A² × G_m^n has length

  N = Q[1 + (Σe_i)² − Σ(e_i−1)²],

with simple points for generic parameters.

## Verdict: **SOUND**

The "under an hour" red flag was taken seriously. I re-derived every local computation in the
intersection proof by hand, and I counted lengths with my own Gröbner-basis code in the original
variables, independent of the authors' resultant certificates. Everything checks, including the
degenerate configurations the authors' own certificates leave out. I found no mathematical gap that
affects the claims. The issues below are presentation and scope points only.

## 1. Consistency with base (e_i = 3/2, Q = 2^n)

E = 3n/2, Σ(e_i−1)² = n/4, so N = 2^n[1 + 9n²/4 − n/4] = 2^{n−2}(9n² − n + 4). This is exactly the base
formula. "Branches" means the same thing in both: r_i ranges over all q_i-th roots of the squared
distance (both signs of the distance when q_i = 2), and the base count also counts all sign branches.
For n = 1 the formula gives 2p, and I re-derived that by hand for all p/q. With h = m r^{-p} the
system reduces to (r^p − m)² = ab·r^{2p−q}, a degree-2p polynomial with constant term m² ≠ 0, so there
are exactly 2p nonzero roots with multiplicity, for **every** m ≠ 0.

## 2. Independent computations

My method (`work/gb.py`): variables z, w, r_i, t_i with r_i t_i = 1 (so r_i is invertible), the raw
equations from TARGET.md cleared of denominators, a grevlex Gröbner basis (sympy f5b), and the length
taken as the count of standard monomials. Nothing comes from the authors' elimination. Results are
in `work/run2.out`, `work/run3.out` and `work/runq.out`.

| Exponents | Field | Data / regime | GB length | Formula |
|---|---|---|---:|---:|
| 2 · 3/2 · 5/2 · 3 (n=1) | F_32003 | generic | 4 · 6 · 10 · 6 | 4 · 6 · 10 · 6 |
| (2,2) | F_p and **Q** | generic | 15 | 15 |
| (3/2,3/2) | F_p and **Q** | generic | 38 | 38 = base n=2 |
| (3/2,2) | F_p and **Q** | generic | 24 | 24 |
| (3,3), (2,3), (3,5/2) | F_p | generic | 29, 21, 50 | 29, 21, 50 |
| (3/2,5/2), (5/2,5/2) | F_p | generic | 58, 86 | 58, 86 |
| (4/3,3/2), (5/3,2) | F_p | generic | 52, 39 | 52, 39 |
| (3/2,5/2), (2,3) | F_p; (3/2,5/2) also **Q** | **sites collinear with origin** (a1b2 = a2b1, excluded from the authors' certificates) | 58, 21 | 58, 21 |
| (3/2,3/2) | F_p | collinear sites with equal masses; collinear with a = b and m1 = −m2 | 38, 38 | 38 |
| (3/2,5/2) | F_p | a = b ("real" type); swapped sites with equal masses | 58, 58 | 58 |
| (2,2), (3/2,2) | F_p | m1 = −m2 (total mass 0) | 15, 24 | 15, 24 |
| (3/2,3/2), (5/2,3/2), (2,2) | F_p | symmetric or antisymmetric site pairs, ±masses | 38, 58, 15 | 38, 58, 15 |
| (3/2,4/3) | F_p and **Q** | the authors' double-root data | 52 | 52 |
| (2,2,2) | F_p | n = 3 generic; collinear sites with masses (1,1,−1) | 34, 34 | 34 |
| **Controls** (2,2), (2,2), (3/2,2) | F_p | a1 = a2; b1 = 0; a1 = 0 (hypotheses violated) | 8, 11, 18 | 15, 15, 24 |

The controls show that the count really drops when (1) fails, so the test can tell good data from bad
and the hypotheses are not vacuous. I also checked the double-root witness exactly:
(z,w,r1,r2) = (−64,−10,8,4) satisfies the system and its 4×4 Jacobian has rank 3 (`work/jac.py`).
Their claim that simplicity fails at special masses but length survives is confirmed.

(5/3,7/3) (N = 133) and n = 3 at (3/2,2,2) did not finish in sympy within the time budget. They are
unverified by me, not failures.

## 3. The proof, line by line

* **Root curves (§1).** C(z)(u_1..u_n) has degree Q because each u_i is Eisenstein at its own site.
  The finite chart is smooth and therefore normal. There are Q/q_i points of index q_i over a_i. At
  infinity all roots lie in C((x^{1/ℓ})), so every index there is exactly ℓ, giving Q/ℓ places. This
  is correct, and it is the right way to handle unequal denominators.
* **Cover (§1).** Over r_i ≠ 0, every z−a_i and w−b_i is a unit. The map P° → X-ambient (choose u_i,
  set v_i = r_i/u_i) is finite étale and free of rank Q. Lengths therefore scale exactly by Q at
  every parameter. Correct.
* **Sections (§2).** f = z − Σm_i u_i^{-d_i}v_i^{-p_i} and g = w − Σm_i u_i^{-p_i}v_i^{-d_i} lie in
  L(ℓA_∞ + Σd_iA_i, Σp_iB_i) and L(Σp_iA_i, ℓB_∞ + Σd_iB_i). The degrees are D = Q(1+S) and H = QE.
  The product intersection is D² + H². I re-derived this.
* **Boundary (§3).** I recomputed each case.
  - Same index on both factors: the residue of F is −m_i, so there is no intersection.
  - One site only: the residue is −m_i v_i^{-p_i} or −m_j u_j^{-d_j}, a unit.
  - A_i × B_j with i ≠ j: on (x^{d_i}, y^{d_j}) the matrix has determinant residue
    m_i m_j u_j^{-d_j} v_i^{-d_i} ≠ 0. Local length d_i d_j, with (Q/q_i)(Q/q_j) such points.
  - A_∞ × B_j: k_i = ℓ + λ_i d_i = λ_i p_i. The determinant residue is −m_j U_j^{-d_j}·b_j ≠ 0.
    Local length ℓe_j d_j, with (Q/ℓ)(Q/q_j) such points.
  - A_∞ × (B_∞ or a generic point) and the mirrored cases: the residue is Z or W, a unit.

  This list covers every boundary point. The only inputs used are m_i ≠ 0, a_i, b_i ≠ 0, and distinct
  a's and distinct b's. **Every degeneracy is excluded only by (1).** No genericity of masses is used
  anywhere, which is why special masses are covered. The boundary totals Q²Σ_{i≠j}s_is_j and
  2Q²Σe_js_j are right. The algebra gives Q²(1 + E² − Σs_i²), and dividing by Q gives the claim.
* **Finiteness.** Isolated boundary points mean that any curve component would be projective inside
  the affine P°. Correct.
* **Generic simplicity (§5).** Solving the translation for (a_1, b_1) makes the total space smooth of
  dimension 3n, and generic smoothness in characteristic 0 does the rest. Correct.
* **Second proof (continuation.md).** The valuative properness argument (no escape to infinity or to
  r_i = 0 over Δ ≠ 0) is consistent with the boundary analysis. Flatness via Tor vanishing is standard.
  The small-mass branch counts Q + Σ(2p_i−q_i)Q/q_i + Σ_{i≠j}p_ip_jQ/(q_iq_j) reduce algebraically
  to the formula, and I checked the identity. I read the rescalings but did not re-derive every
  Jacobian.

## Issue table

| # | Severity | Location | Issue |
|---|---|---|---|
| 1 | Minor (wording) | README.md | "holds with multiplicities at every admissible parameter" means scheme length only. Simplicity genuinely fails at special data (verified). The RESULT says so, but a headline reader could miss it. |
| 2 | Minor (scope) | checks/README.md | The authors' certificates assume a1b2 ≠ a2b1. The theorem does not need this, and I verified the collinear case directly. Their own evidence is narrower than the claim. My check closes that gap for n = 2 and n = 3 examples. |
| 3 | Minor | continuation.md §3 | The real-equilibria remark (n+1 real solutions on the positive sheet at small positive scaling) is plausible but I did not check it. It is not part of the target. |
| 4 | Info | lean/ | Lean covers only local algebra and arithmetic. The global geometry (normalization, Koszul/Euler characteristic, properness) is on paper. I verified that paper part by reading. |
| 5 | Info | proof | Novelty and priority are not assessed here (see PRIOR_WORK.md). The proof technique is a direct extension of the refereed base. |

## Verified vs unverified

**Verified (by me):**
- The formula reduces to 2^{n−2}(9n²−n+4) at e_i = 3/2, with the same branch convention.
- n = 1 equals 2p for every e = p/q and every m ≠ 0 (hand derivation plus GB at e = 2, 3/2, 5/2, 3).
- n = 2: 11 generic exponent pairs in F_32003 (including (5/2,5/2) = 86), 4 cases over Q, and 13
  special or degenerate admissible configurations, all matching.
- n = 3: (2,2,2) generic and collinear with special masses both equal 34.
- The controls violating (1) give smaller counts.
- The double-root witness is exact (Jacobian rank 3) and the length there is still 52 (over F_p and Q).
- Every local length and determinant residue in §3, the bidegrees, D² + H², and the final algebra.

**Unverified:**
- GB for (5/3,7/3) and for n = 3 with fractional exponents (timed out in sympy).
- The Lean files were not re-run.
- The real-solution count in continuation.md §3.
- The full Jacobian details of the small-mass rescalings, which I read but did not re-derive.
- Novelty.

Work files are in `audit-opus/work/`. The venv was deleted after the run.
