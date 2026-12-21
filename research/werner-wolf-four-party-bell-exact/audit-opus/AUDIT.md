# Referee audit: exact quantum maxima of Werner–Wolf rows 22, 279p, 319 and 360

**Verdict: SOUND.** Minor caveats only. None of them affects the mathematics.

Auditor: Opus (adversarial referee), 2026-12-20. All numbers below come from my own code in this folder: `audit_bell.py`, `npa.py` and `their_strategy.py`, with logs `bell_run.log` and `npa_run.log`. None of it imports the sweep's code. The only sweep data I read is `certificates.json`, and only to take the authors' `8A`/`8B` cubics so I could replay their explicit strategy. I also replayed the authors' own `check.py`, which passes.

## 1. The inequalities and the transcription

I rebuilt the coefficients from scratch with f(j) = (-1)^{bit_j(N)} and β = (1/16)·Walsh(f). Then I generated the full symmetry orbit under the group of Werner–Wolf Eq. (13): translations of f (setting swaps), character multiplication (outcome flips), site permutations and overall sign, a group of order 12288.

| N | 16·β (s = 0..15, bit i = setting at site i) | orbit size | N = orbit min? | perm-invariant member ("p") | classical bound |
|---|---|---|---|---|---|
| 22 | 10,-2,-2,2,-2,2,2,6,-6,-2,-2,2,-2,2,2,6 | 2048 | yes | no | 1 |
| 279 | 6,-6,-6,-2,-6,-2,-2,2,-6,-2,-2,2,-2,2,2,6 | 512 | yes | **yes** | 1 |
| 319 | 2,-2,-6,-2,-6,-2,2,-2,-10,2,-2,2,-2,2,6,2 | 2048 | yes | no | 1 |
| 360 | 8,0,0,0,0,0,0,-8,-4,4,4,4,4,4,4,-4 | 1024 | yes | no | 1 |

The orbit sizes and the p flag match the transcribed source rows "22 2048 / 279p 512 / 319 2048 / 360 1024". Each N is the minimum of its orbit, as a canonical numbering requires. The quantum maxima I computed also round to the paper's 1.932, 2.556, 2.139 and 2.326. Taken together, this is strong evidence that the numbering convention and the transcription are right.

## 2. Upper bound: the argument is general, not GHZ-only

I re-derived proof.md §1 and found no gap.

- Each ±1-valued or contraction observable T is the average of the unitaries T ± i√(1−T²). The Bell operator is affine in each site's pair separately, so the triangle inequality reduces the norm bound to unitary choices. This is valid in any unital C*-algebra and needs no finite dimension.
- Right-multiplying by the unitary ∏X_i(0)* turns B into P_N(Y) with Y_i = X_i(1)X_i(0)*. The Y_i are commuting normal unitaries, since they are built from mutually commuting site algebras, so the Gelfand transform gives ‖B‖ ≤ max over the torus T⁴ of |P_N(z)|.

This covers the tensor-product model in every dimension and also the commuting-operator model. It is the standard Werner–Wolf / Żukowski–Brukner characterization, made rigorous. Read correctly, note 28's "no proof of absolute maxima" refers to the global maximization of this trigonometric polynomial. It does not mean the GHZ reduction fails.

## 3. Independent numerics

| N | branch-and-bound global max of \|P\| on T⁴ | NPA 1+AB (SCS) | NPA 1+AB+ABC (SCS) | GHZ, 16×16 at 50 digits | authors' explicit (ζ,t) strategy | closed form |
|---|---|---|---|---|---|---|
| 22 | 1.932428587168 | 1.9324285872 (Δ −4e-12) | Δ −8e-13 | 1.93242858716762465515615641306112337… | same 40 digits | 1.932428587167624655156… |
| 279 | 2.555772416985 | 2.5557724170 (Δ +2e-13) | Δ +2e-12 | 2.55577241698508990342139722064… | same | (128/3)^{1/4} |
| 319 | 2.138892862171 | 2.1388928597 (Δ −2.5e-9) | Δ +7e-13 | 2.13889286217093516465247696718… | same | 2.138892862170935164… |
| 360 | 2.325660809285 | 2.3256608093 (Δ −3e-13) | Δ +3e-12 | 2.32566080928456785264249977619… | same | 2.325660809284567852… |

- **Branch and bound.** I maximized |P|² over the whole 4-torus with a second-order remainder bound: |f(c+δ) − f(c) − ∇f·δ| ≤ ½Σ|c_k|(k·δ)². The pruning tolerance is 1e-8 on |P|² and the incumbent is a value actually attained. The global maximum matches the closed form to 1e-15. The search runs in floating point without interval arithmetic, so treat it as a strong numerical certificate, not a proof. The authors' exact rational duals and Lean proof carry the formal weight.
- **NPA.** I used real moment matrices of size 33 (1+AB) and 65 (1+AB+ABC). With SCS at eps 1e-9, the bound agrees with the closed form to between 1e-12 and 2.5e-9 in every row, so level 1+AB is already tight. Clarabel at default tolerances lands about 1e-7 low. That is solver precision, not a contradiction.
- **Lower bound.** Built explicitly as X_i(0)=D(1), X_i(1)=D(z_i), with |GHZ⟩ = (|0000⟩+τ|1111⟩)/√2. The value is real to 1e-52. I checked that the observables are Hermitian involutions.

## 4. The algebraic closed forms (SymPy plus 50-digit evaluation)

- In all four rows, g and g(X²) are irreducible over ℚ, so M has degree 6, 4, 8 and 6 as claimed.
- The positive real roots of g(X²) are:
  - row 22: 1.2379, 1.4335, **1.93243**
  - row 279: **2.55577** only
  - row 319: 1.6011, **2.13889**
  - row 360: 0.2640, 1.4566, **2.32566**
- In every row the claimed root is the largest positive root and the only root within 5e-13 of the stated centre. The independently found 50-digit maximum satisfies g(M²) = 0 to between 1e-46 and 1e-49, and differs from the closed form by under 1e-50.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | README.md "Exact statement settled" | Low | I could not re-read the source PDF (no network). The transcription is confirmed only indirectly, through orbit sizes, the p flag, minimal representatives and the rounded maxima. All agree, so the residual risk is very small. |
| 2 | README.md / proof.md, novelty framing | Low | The reduction to max over T⁴ of \|P\| is Werner–Wolf's own (Eqs. 20–23), so the new content is only the closed-form global maximum of a 4-variable trigonometric polynomial. RESULT credits this correctly. Describe it modestly, as "closed forms for WW's numerics". It does not resolve a structural open question. |
| 3 | proof.md §2, the 319 relabelling | Info | The substitution F = 8wt·P(−1/t,u,v,−1/w) is a valid torus bijection. My unreduced 4-torus search needs no symmetry assumption and reaches the same value, so the 3-site symmetric-block reduction loses nothing. |
| 4 | My branch-and-bound | Info | The search uses floating point, not interval arithmetic, so it corroborates the result without independently proving it. The exact proof rests on the authors' rational certificates (check.py replay passes) and the Lean proof, which I did not rebuild. |

No error found. Transcription, upper-bound logic, attainment and the minimal polynomials all hold up.
