# Hostile audit: mixed rational powers in polynomial external fields

Auditor: Opus (independent re-derivation plus independent Gröbner counts). Date: 2026-12-21.

## Verdict: **SOUND**

The "30 minutes from a sketch" red flag didn't hold up here. The intersection proof checks out line by line. I recomputed it, along with the boundary lengths and the final arithmetic. An independent Gröbner engine (Singular over GF(32003), my own encoding, not the grind's elimination) matched the boxed formula on **every admissible instance I tried: 34 of them**. Nine of those are non-reduced fibers, so the claim "with multiplicities at every admissible parameter" really was tested.

## What I checked independently

**Encoding (mine, not theirs).** Variables are z, w, r_1..r_n, T. The ideal is r_i^{q_i}-(z-a_i)(w-b_i), F·Πr^p - Σ m_i(z-a_i)Πr^p/r_i^{p_i}, the same for G with (w-b_i), and T·Πr_i-1. The length is `vdim(std(I))` and the number of distinct points is `vdim(std(radical(I)))`. Inverting Πr_i via T gives exactly the scheme on r_i ≠ 0 with multiplicities. No saturation tricks, and no special site placement. The grind's own checks use sites (1,1),(2,2) and a t=y-x resultant trick; mine use random sites.

The scripts are in this folder: `count.py`, `driver.py`, `special.py`, `disc.py`, `disc2.py`, `outside*.py`. The logs are `gen7.log`, `special.log`, `disc2_*.log` and `outside.log`.

| Family | # | Result |
|---|---:|---|
| Generic random: n=1,2; d=2,3; e_i ∈ {3/2,2,5/2}; all four degree patterns (l,h) ∈ {d-1,d}² | 16 | all match; distinct = length (generic simplicity) where radical was computed (12 of 16) |
| d=1 reduction to base: identity field, one cross coefficient, two cross coefficients (3/2,2) | 3 | 24, 31, 38: matches base and the +QE per cross coefficient |
| Special coefficients: field vanishing at a site, double/triple roots of F(a_i,w), G(z,b_i), site-line root hitting the other site, symmetric small-integer fields, equal masses | 6 | all match (these stay reduced) |
| Paper's double-point example F=x+y, G=-x+3y, e ∈ {3/2,2,5/2} | 3 | length 4p, distinct 2p, exactly as claimed |
| **Discriminant fibers**: I solved det(Jac)=0 jointly with the system for a free constant C, adjoined a root of each irreducible factor (GF(p^k)) and recomputed | 6 | length = formula (24, 24, 24, 24, 38, 34) with distinct = length - 1, so genuine double points are counted correctly |
| Leading forms sharing a zero (outside the hypotheses) | 3+ | formula fails (2p vs 4p): the hypothesis is necessary, as the grind says |
| Restricted degree dropping below d-1 (outside the hypotheses) | 3 | d=2: still matches (41, 102); **d=3, l=0: 124 vs formula 122**, so the {d-1,d} restriction is genuinely needed in general |

## Proof review (proof.md, continuation.md)

| # | Step | Status | Note |
|---|---|---|---|
| 1 | Free étale rank-Q cover P° → X (§1) | OK | Standard. The root curve is normalized correctly, with index L at infinity. |
| 2 | Section bounds f ∈ L(D_A,H_B), g ∈ L(H_A,D_B) | OK | Pole orders check out. |
| 3 | Finite crossings A_i×B_j: ideal (x^{c_i}, y^{c_j}) | OK | The matrix reduction is right because p > c. |
| 4 | **One infinity** A_∞×B_j: length kc + (d-h_j)Lp_j | OK | When h_j=d-1, the z^d coefficient of G vanishes identically, so D_0 is regular with a nonzero residue. Coprime leading forms then force F_d(1,0) ≠ 0, so C is a unit. The exact sequence works because t is a nonzerodivisor mod f_0. I re-derived it. |
| 5 | **Both infinities**: initial forms F_d(Z_0u^L, W_0t^L), G_d(...), coprime of degree dL, length (dL)² | OK | The force summands have order > 2dL. Coprimality carries over under (t,u) ↦ (u^L,t^L). |
| 6 | **No solutions at infinity / isolatedness** ⇒ finiteness | OK | Every boundary point is isolated, so no complete curve can sit in the affine P°. |
| 7 | χ(O_Y) = D²+H², and the boundary subtraction arithmetic | OK | I redid the algebra and get d²+E²-Σs²+Σe(l+h). |
| 8 | **Locally free on each stratum** (continuation §1) | OK | It is proper by the valuative criterion, hence finite. Fibers are complete intersections of the right dimension in a regular ambient space, so Tor_1 = 0 and the family is flat (miracle flatness). This is standard and correctly applied. |
| 9 | Small-mass path table sums to (2) | OK | It uses 2e-1 = e²-(e-1)². I checked the sum. |
| 10 | Generic simplicity via constant shifts | OK | This is a Sard/separability argument. Numerically, distinct = length in all generic runs. |

## Issues

| Sev | Issue |
|---|---|
| Minor | The hypothesis Δ ∋ a_i b_i ≠ 0 is inherited from base and is pointless for a general polynomial field, since the problem is translation-covariant. It's harmless, but it makes the theorem look narrower than it is. |
| Minor | The restriction l_i,h_i ∈ {d-1,d} is sharp in general (d=3, l=0 fails: 124 vs 122). At d=2 a drop to 0 still matched in my tests. RESULT doesn't discuss what happens below d-1. |
| Minor | The two proofs aren't fully independent. Both lean on the same strata and the same properness mechanism (subtracting (w-b_j)/(z-a_j)·F). This doesn't affect correctness. |
| Minor | The Lean part only covers module finiteness, local algebra and arithmetic identities. The global geometry, flatness and simplicity are paper proofs. RESULT says this honestly. I didn't run the Lean build. |
| Info | Novelty: the Left to Solve note 909362 already claims the Newtonian case under generic constant tilts with the same two-cover idea, and Chandler covers an affine field. The mixed-degree, all-multiplicity formula looks new but is incremental on those. |

## Verified / unverified

**Verified (by me):** the formula on 34 admissible instances, including 9 non-reduced fibers. The d=1 reduction to base. The necessity of the leading-form condition. Every local-length computation and the final arithmetic. The flatness argument. The path-count sum.

**Not verified:** the Lean files (I checked there's no `sorry`, but didn't build). The PRIOR_WORK novelty search. Very large n, d, beyond n ≤ 2, d ≤ 3. Characteristic-0 behaviour beyond a random large prime (a bad prime could only cause a mismatch, and I saw none).

## Significance

This is a correct, clean, BKK-style root count for one specific structured family. The method (product of normalized root curves, Koszul χ, boundary subtraction) is standard intersection theory reused from base. Its value is as an exact continuation budget for homotopy solvers and as a neat closed formula. It's a solid note-level result rather than a significant theorem, and prior-work overlap is real (LtS 909362, Chandler, Zhou).
