# Adversarial audit: Y-stabilized complete hypergraph states (sharp rate and exact optimum)

Auditor: Opus (hostile referee), 2026-12-20. Targets: `README.md`, `proof.md` and `checks/` in the parent folder. There is no Lean for the Y result. Red flag on file: TARGET.md is timestamped 22:58 and proof.md 23:17, so this was written in roughly 20 minutes.

## Verdict: **SOUND WITH GAPS**

I tried to break it and couldn't. Theorem 1, the sharp equivalent at every fixed r ≥ 4 over arbitrary complex product states, is a correct and fairly short paper proof. I re-derived it line by line. Theorem 2, the exact all-length optimum and the strict Y inequality, is a long chain of hand estimates plus a rational box certificate. I re-checked every hand constant I could reach, the certificate replays, and my own independent optimisations agree with the claimed exact optimum to 12–15 digits at every size I tried. The gaps are not mathematical errors I found. They are about trust and provenance:

- Nobody has compared the source's Y-extension wording or the λ_N quote against the PDF. I had no network.
- The "independent" certificate reader was written by the same agent in the same 20-minute session.
- Theorem 2 has razor-thin margins (.497 < .5, .498 < .5) and only one person has read it.

The 20-minute red flag doesn't translate into a defect I could find. The heavy lifting (Fourier signs, the Hübener reduction, the odd-coefficient structure) was reused from the refereed X result in base/.

## 1. Definitions

| Item | Finding |
|---|---|
| State | \(H(x)=2^{-N/2}(-1)^{\binom{|x|}{k}}\), \(k=D/2+1\), \(D=2^r\). This is the complete k-uniform hypergraph state, the same as in base/. |
| Y-stabilized | \(Y^{\otimes N}|x\rangle=i^N(-1)^{|x|}|\bar x\rangle\), so the state is an eigenvector iff \(\lambda s(N-w)=i^N(-1)^w s(w)\) for all w. **My code (`admiss.py`, exact integer arithmetic):** for k=9, 17, 33, and also k=3, 5, the Y-eigen lengths in \(k\le N<700\) are **exactly the multiples of D**, always with eigenvalue **+1**. That matches §3's classification (N = Dℓ, eigenvalue \(i^N=+1\) since 4 ∣ N). There's no −1 family to worry about. |
| Admissible N | N = Dℓ, ℓ ≥ 1. For r=4 that's N = 16, 32, 48, … This is the complement of the X family N = Dℓ + D/2 in base/. |
| Overlap normalisation | \(M_N=\max|\langle\phi_1\otimes\cdots\otimes\phi_N|H\rangle|\) over normalised complex qubits. It is **unsquared**. \(E_G=1-M_N^2\), the fully separable measure, which is the same convention as base/ and the source's Eq. (6). |
| "M−1/2 ~ 3/4−E_G" | \(3/4-E_G=M^2-1/4=(M-1/2)(M+1/2)\). Both endpoints \(|\pm\rangle^{\otimes N}\) have overlap exactly 1/2 (I confirmed this numerically and in exact coefficients: P(0) = [z^N] = 1/2), and \(M_N\to1/2\). So \(M+1/2\to1\) and the two equivalences are consistent. In fact \((3/4-E_G)/(M-1/2)=M+1/2\in(1,1.12]\) at every N I computed. **Dimensionally fine.** |
| Constant | \(A=4\tan a/(D\sin2a)=2/(D\cos^2a)\) (identity checked), and \(B_N=\frac2D\sum_{j\ \rm odd<D/2}\cos^{N-2}(ja)\sim Ac^N\). So \(NB_N^2\sim NA^2c^{2N}\). |

## 2. Independent numerics (my code only; none of theirs used)

`indep.py` builds the overlap of an **arbitrary** product bra from the definition as \(2^{-N/2}\sum_t s(t)[x^t]\prod_i(\bar\alpha_i+\bar\beta_i x)\). It then does three things:

- (a) A symmetric Bloch-sphere scan (1441² or 721² grid over θ, φ), refined with Nelder–Mead.
- (b) Exact alternating single-site maximisation (monotone) from 120 random complex starts, plus 20 starts perturbed off the symmetric optimum.
- (c) L-BFGS over all 2N angles from 30 random starts.

`asym.py` gives the high-precision (60-digit) symmetric optimum for large N.

| r | N | general product, alternating (120 starts) | symmetric scan | L-BFGS | claimed exact (values.txt) | (M−½)/(N A² c^{2N}) | (M−½)/(N B²) |
|---|---|---|---|---|---|---|---|
| 4 | 16 | 0.619420731252276 | 0.619420731252276 | 0.619420731252274 | 0.61942073125227… | 0.822374 | 0.6804 |
| 4 | 32 | 0.608288280010368 | 0.608288280010369 | 0.608288280010366 | (not listed) | 0.693705 | 0.6840 |
| 4 | 48 | 0.587744629558869 | 0.587744629558870 | 0.587744629558865 | (not listed) | 0.697199 | 0.6965 |
| 4 | 64 | 0.565495876262256 | 0.565495876262257 | 0.565495876262247 | 0.56549587626225… | 0.726182 | 0.7261 |
| 5 | 32 | 0.614668826281259 | 0.614668826281259 | 0.614668826281256 | 0.61466882628125… | 1.225500 | 0.6868 |
| 6 | 64 | 0.612411588179591 | 0.612411588179593 | 0.612411588179584 | 0.61241158817959… | 2.088516 | 0.6898 |

What these runs show:

- No start, symmetric or general, ever beat the claimed optimum. At N=48 and 64 some random starts stalled in local maxima around 0.14, which is expected and harmless.
- The optimiser is at a real X-chart point with the predicted sign \(\sigma=(-1)^{\ell+1}\). For example at N=16 my θ=1.31090 maps to \(z=\tan(\pi/4-\theta/2)=0.13069\), against the claimed 0.1306823. At N=32 (ℓ=2) the sign flips, as predicted.
- The endpoints give exactly 0.5, so **the endpoints are not optimal in the Y case**. This differs from X.
- I computed \(M_N-1/2<\lambda_{29}\) and \(<NB_N^2\) myself at every size.

**Large-N asymptotics** (`asym.log`, D=16):

| N | (M−½)/(NA²c^{2N}) |
|---|---|
| 64 | 0.7262 |
| 128 | 0.8898 |
| 256 | 0.99660 |
| 512 | 0.9999994 |
| 1024 | 1.0 to 12 digits |

My values match their `values.txt` intervals to every printed digit (16/128, 16/256, 16/512, 32/256, 64/64). **Convergence is slow and from below.** At practical sizes N ≤ 64 the "leading term" is off by about 30%, or by a factor of 2 for r=6 at N=64. The true small-N proxy is \(NB^2\), with a ratio of about 0.69. That's consistent with §9's negative second term and with Theorem 1's relative error \(O(N^2B^2)\). It's not an error, but anyone quoting the formula as an approximation at small N will be badly off.

**Coefficient structure** (`coeffs.py`, exact integers computed from the definition):

- The interior even X-degree coefficients vanish.
- P(0) = [z^N] = 1/2.
- Eq. (2) matches to about 1e-45.
- The signs alternate as \((-1)^v\).
- \(\sum_{m\ \rm odd}v_m^2=1/2\) and \(v_m=v_{N-m}\) exactly.
- \(b^2+6d^2\le 1/4\) holds, as bound (4) requires.

I checked this at (16,16), (16,32), (16,48), (32,32) and (32,64).

## 3. The proof, line by line

**§1, symmetric reduction.** Their own polarization argument is correct. With symmetric bilinear T on bra coordinates, \(T(u,v)=p_+T(w_+,w_+)-p_-T(w_-,w_-)\) and \(p_++p_-=1\). So at a maximiser both \(|T(w_\pm,w_\pm)|=M\). The parallelogram identity gives \(p_+\cdot2|\langle w_+,t\rangle|^2+p_-\cdot2|\langle w_-,t\rangle|^2=|\langle u,t\rangle|^2+|\langle v,t\rangle|^2\). Summed over the other factors, at least one choice of ± does not decrease the cross terms, while the (u,v) pair term strictly increases from \(|\langle u,v\rangle|^2<1\) to 1. That contradicts maximality of the auxiliary functional, so the selected maximiser is symmetric. Complex phases and non-symmetric products are therefore genuinely covered. This is also Hübener et al. (0905.4822), which applies to any symmetric state regardless of signs. My general-product numerics agree.

**Fourier identity and (1)–(2).** The derivation is correct. I re-derived the coefficient \(-2i/(D\sin2ja)\), the pairing \(j\leftrightarrow D-j\), and the claim that the coordinate sign σ cancels \(e^{iNja}=(-1)^\ell\). It is also confirmed numerically to 1e-45, as above. The inversion symmetry \(z^NP(-1/z)=P(z)\) uses that N/2 is even, which holds since D ∣ N.

**§2, Theorem 1.** Checked step by step:

1. **Compact annulus.** Each non-endpoint normalised form peaks at modulus 1 only at the distinct points \(\pm i\tan(ja)\). The second-largest modulus is at most q < 1. The largest term is at most \(\max(q'^N/2,\ 2/(D\sin2a))\), and \(2/(D\sin 2a)\le 0.327<1/2\) at D=16, decreasing in D. Every maximiser therefore lies in \(|z|<\delta\) for large N. ✓
2. **Bernoulli.** \(N\rho^2/2\le O(b^N)\) gives Nρ = o(1). ✓
3. **Cubic tail.** \(|[z^{2v+1}]|\le\binom N{2v+1}c^{N-2-2v}\cdot\frac2D|J|\). Summing m ≥ 3 gives \(O_D(c^N(N\rho)^3e^{N\rho/c})=O_D(BN^3\rho^3)\) using \(B\ge Ac^N\). ✓
4. **Comparison.** \(N\rho^2/4\le NB\rho(1+O(N^2\rho^2))\) gives ρ = O(B). ✓
5. **Completing the square.** \(F\le\frac12+NB^2-\frac N4(\rho-2B)^2+O(N^3B^4)\), with a real witness z = 2B attaining it up to the error term. Since \(N^2B^2\to0\), the error is \(o(NB^2)\). Upper and lower bounds have the same constant. ✓

The asymptotic constant is right. **Theorem 1 is sound.** It is independent of the certificate, as claimed.

**§§3–8, Theorem 2.** I re-derived or re-computed the following:

- **§3, (4).** \(a_m=v_m\sqrt{\binom Nm/N^m}\), \(b=v_1\), \(d\le v_3/\sqrt6\) and \(v_m\le1/2\). Hence d < .2042 and e ≤ .04564. ✓
- **§4, all four rows.** I recomputed every row by hand:

  | Row | Endpoint + (5) |
  |---|---|
  | 1 | .1344 + .3585 |
  | 2 | .0898 + .4019 |
  | 3 | .0283 + .4360 |
  | 4 | .0169 + .4806 |

  I also checked the cancellation bound \(2\binom{16}8/2^{16}=.3928\), the block structure of \((-1)^ms(2m+1)\) (even blocks of size D/4, so every interval sum is ≤ 2 in modulus), and the identity \(\|V-U_{\pi/4}\|^2=3/2+\frac12\cos^N2\delta-2\cos^N\delta\le t^4\). The cap total is .474 < .5. ✓
- **§5, (6).** The tail constants are \(1/(120(1-1.7^4/42))+1.7^6/2^{17}=.010586<.103^2\) and the unpaired-degree sum \(1.83\times10^{-4}<.0003\) at N=16. The ratio monotonicity is fine. ✓
- **§5, (7).** I checked the degree ≥ 7 series bound of \(t^7/132.6<.008t^7\). ✓
- **§6, certificate logic.** I read `boxes.py` and `read.py`. The bounds are applied at the right corners: the tail at lower (b, d), the witness at (b_lo, d_hi), the denominator at x_lo, and K convex so four corners suffice. **Replay passes** (`replay.log`): 6,638 leaves, the reader PASSes, all 8 mutations REJECT, `values.txt` regenerates byte-for-byte, and `constants.py` passes.
- **§7, nonreal exclusion.** I re-derived the Wirtinger stationarity condition (9) and the per-monomial imaginary contribution \(q_m[m-(1-m/N)x^2]x^{m-2}\sin((m-1)\alpha)/\sin\alpha\). The cubic gives −Au and the quintic gives \(Bu(2u^2-1)\). The case split over u is correct. Row 1 totals .4813 and row 6 totals .4965 (both < .5, tight). The H′ monotonicity is .469 < .5. The bounds Q(−x) > 0 and \(Q(-x)<\frac12(1+x^2/N)^{N/2}\) hold. ✓
- **§8.** \(M-\frac12<bt-t^2/4\le b^2\). I checked the \(t^4\) comparison (.0379 < 7/128). The λ_N > b² argument holds in both regimes. ✓

**§9, uniform second term.** I only spot-checked it. At D=16, N=256 the prediction \(1-\frac43uq^2\approx.9972\) compares with the observed .9966, which is consistent given the o(1) term. I did not re-derive the d/b ~ u/6 asymptotics.

## 4. Prior work and the source question

- **Does it answer the source's Y question?** According to base/ESCALATION.md and TARGET.md, the source (Nöller–Gühne–Gachechiladze, p. 11 and Fig. 3A) suggests that the X bound (28)–(29) extends to Y-stabilized states, with k=9 numerics. If that suggestion uses **the same λ_N of Eq. (29)** at lengths N = Dℓ, then Theorem 2 proves it strictly for every r ≥ 4 and every ℓ ≥ 1, and also gives the exact optimum. It also shows the bound is very loose: the true gain decays like \(c^{2N}\) against \(\lambda_N\sim c^N\). **Unverified:** I could not read the PDF (no network), so the exact wording of the Y extension and whether it uses λ_N unchanged are taken on trust from the grind's quotes.
- **Did the source already prove r = 2, 3?** For **X**, base/ records that the source's Proposition 1 and Theorem 1 cover k = 3, 5 (r = 2, 3). For **Y**, nothing in this folder or base/ says the source proved k = 3, 5. The X result was transcribed from the paper. The thesis Eq. (5.43) is said to discuss k = 3. **Unverified either way.** In any case this result claims nothing for r = 2, 3. Theorem 2's constants use N ≥ 16 and D ≥ 16 explicitly, and Theorem 1's estimates use tan a < 1/4. Whether a Y statement for k = 3, 5 already exists in the source or thesis needs checking before publication, if it is ever claimed as "all r".
- **Novelty:** PRIOR_WORK.md is a quick search by the same agent. I did not re-audit it (no network). The novelty-gate re-audit is required before publishing.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT/proof source quotes | **Medium (unverified)** | I have not checked the Y extension's wording on p. 11, or whether it uses Eq. (29)'s λ_N unchanged at N = Dℓ, against the PDF. The "answers the source's Y question" claim depends on this. |
| 2 | checks/read.py | Medium (trust) | The "independent" reader was written by the same agent in the same ~20-minute session. It shares the box specification and inequality (6)/(7) reductions with boxes.py. It checks the arithmetic, not the reduction. The reduction is in the paper text, which I re-derived, but nobody besides me has read it. |
| 3 | §7 table, §4 row 4 | Low | The margins are thin: .497 vs .5 (row 6), .498 vs .5 (outer cap, row 4) and .4965 vs .497. They are correct as stated (`constants.py` verifies them in exact rationals), but any future tweak to the tail constants could break them. |
| 4 | RESULT headline formula | Low (presentation) | The equivalent \(NA^2c^{2N}\) converges slowly. At N ≤ 64 it is off by 18–30% for r=4, and by a factor of about 2 for r=6 at N=64. Quote \(NB_N^2\), or better the exact root prescription, for any finite-N use. RESULT does say this in CONJECTURES/§9, but the boxed formula invites misuse. |
| 5 | proof.md notation | Low | Several symbols are overloaded: H is both the state and the stationarity polynomial, A and B are both the constant/B_N and §7's cubic/quintic loss terms, D is both 2^r and the box upper d in boxes.py, and b is both the §2 base (c+δ) and the linear coefficient √N B_N. A referee will complain. |
| 6 | Scope r = 2, 3 | Info | The result is not claimed for r = 2, 3. It is unknown here whether the source or thesis already settles the Y case for k = 3, 5. |
| 7 | §9 | Info | The second-term claim (11) was only spot-checked numerically, not re-derived. |
| 8 | Novelty | Out of scope | The quick search was by the producing agent. Run the novelty gate before publishing. |

## Verified (by me) vs unverified

**Verified:**
- Y-admissible lengths are exactly N = Dℓ with eigenvalue +1 (k = 3, 5, 9, 17, 33; N < 700, exact).
- The M_N normalisation (unsquared), E_G = 1 − M², and the consistency of M − ½ ~ ¾ − E_G (since M → ½).
- The endpoints have overlap exactly ½ (non-optimal).
- Eq. (1)/(2) coefficients, the vanishing even coefficients, \(\sum v_m^2=1/2\), \(v_m=v_{N-m}\) and bound (4), against exact integer coefficients.
- The general complex product optimum, from my own code with three methods and 170 starts, equals the claimed exact optimum to 12–15 digits at (r, N) = (4,16), (4,32), (4,48), (4,64), (5,32), (6,64).
- The asymptotic ratio → 1 at D=16 (N up to 1024, 60-digit symmetric optimisation). My values match values.txt at all overlapping entries.
- \(M-\tfrac12<NB^2<\lambda_N\) at every computed size.
- The Theorem 1 proof, every line, including the symmetric reduction for complex factors and the constant.
- The Theorem 2 hand constants in §§3–5, 7–8, and the certificate's corner logic.
- The replay passes (6,638 leaves, 8/8 mutations rejected).

**Unverified:**
- Source wording of the Y extension and λ_N (no network).
- Whether the source or thesis proved Y for r = 2, 3.
- Novelty.
- The §9 second-term derivation (only spot-checked).
- An exhaustive audit of every certificate leaf beyond replaying their two checkers.
- There is no Lean and no external referee.

## Reproduce

```sh
cd audit-opus && python3 -m venv .venv && .venv/bin/pip install numpy scipy mpmath
for c in 4,16 4,32 4,48 4,64 5,32 6,64; do systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 .venv/bin/python indep.py $c; done
systemd-run --user --scope -q -p MemoryMax=6G .venv/bin/python asym.py
.venv/bin/python admiss.py; .venv/bin/python coeffs.py
cd .. && systemd-run --user --scope -q -p MemoryMax=6G bash checks/replay.sh
```
Logs: `indep*.log`, `asym.log`, `admiss.log`, `coeffs.log`, `replay.log`. The venv has been deleted.
