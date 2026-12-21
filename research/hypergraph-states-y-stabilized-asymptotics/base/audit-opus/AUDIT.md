# Adversarial audit: X-stabilized nine-uniform complete hypergraph states

Auditor: Opus (independent referee), 2026-12-20. Target is `README.md`, `proof.md`, `checks/` and `lean/` in the parent folder.

## Verdict: **SOUND**

I couldn't break it. The closed form for the max product overlap, \(1/2+\Delta_N\), and the strict inequality against (28)–(29) both hold for every admissible \(N=16\ell+8\). They come from an all-\(N\) argument with no numerical prefix and no asymptotics. For nine-uniformity the whole argument is machine-checked in Lean, and it covers arbitrary complex, non-symmetric product states. The \(r\ge4\) extension is a correct paper proof. I re-derived every step of it, and exact checks agree on 14 states with \(r=4,5,6\). All the issues below are presentation or reproduction issues. None of them is mathematical.

## 1. Definitions, source and what is claimed

* **State and signs.** The amplitude is \(2^{-N/2}(-1)^{\binom{|x|}{9}}\). By Lucas, the sign is negative exactly when \(t\) is odd and \(t \bmod 16\ge 8\). I checked this and Lean proves it (`sign_eq`).
* **Admissibility.** My own code checks \(9\le N<600\) for \(k=9\), and also \(k=17\). Positive X-symmetry \(s(t)=s(N-t)\) holds exactly when \(N=16\ell+8\), \(\ell\ge1\). **No length has eigenvalue −1**, so "positive eigenvalue" puts no extra restriction on the family. Lean `Nine.admissible` proves the equivalence for all \(N\ge9\).
* **Measure.** \(E_G=1-\sup|\langle\phi|H\rangle|^2\) is taken over all normalized product states, which is the fully separable measure. In Lean, `scores` ranges over arbitrary lists of unit \(\mathbb C^2\) pairs, so non-symmetric products and complex phases are included. `IsGreatest` shows the sup is attained.
* **Source inequality.** Eq. (29), as quoted in `proof.md`, is \(\lambda_N=\frac{2}{2^r}\sum_{j\text{ odd}<2^r}\mathrm{sgn}(\cos\frac{\pi j}{2^r})\cos^N(\frac\pi4-\frac{\pi j}{2^r})/|\cos\frac{2\pi j}{2^r}|\). Lean `lambda29` encodes exactly this eight-term sum at \(r=4\). It proves `lambda29 = b1+b3-b5-b7` for every even \(N\), and my mpmath evaluation of the raw eight-term sum agrees. **Caveat:** I had no network access, so I couldn't compare the quote with the arXiv PDF myself. It matches the scout's independent transcription in `scout/SHORTLIST.md` item 3.
* **"Strict" and "every N".** Here "strict" means \(3/4-\lambda_N-\lambda_N^2<E_G\). Lean `Nine.conjecture` proves it for every \(L\in\mathbb N\), so all admissible \(N\) are covered (and \(L=0\) as a harmless extra). `Nine.exact_value` gives \(E_G=1-(1/2+\Delta_N)^2\) for every \(L\). Analytically, \(\lambda-\Delta=2(b_3-b_5)=2w_3(\cos^N\frac{3\pi}{16}-\cos^N\frac{5\pi}{16})>0\), since \(w_3=w_5\). The gap shrinks like \(\cos^N(3\pi/16)\). At \(N\ge200\) the two sides agree to 15 digits, but the inequality stays strictly true.

## 2. My own small cases

The code is independent of theirs. `exact.py` computes the coefficients as exact integers from the definition via \([z^t](1-z)^m(1+z)^{N-m}\). `alt_opt.py` maximizes over **general** complex product states by alternating exact single-site updates, each of which is monotone, using 200 random starts. `optimize.py` scans **symmetric** products on a 721×721 Bloch grid.

| N | general-product max (alt.) | symmetric scan | closed form 1/2+Δ | source cap 1/2+λ |
|---|---|---|---|---|
| 24 | 0.9068603515625 | 0.906860351563 | 0.9068603515625 (=7429/8192) | 0.9133115526 |
| 40 | 0.8004793878645 | 0.800479387864 | 0.800479387864 | 0.8008160621 |
| 56 | 0.7204061164082 | 0.720406116408 | 0.720406116408 | 0.7204236856 |

No random start ever beat the closed form by more than 1e-12. The general L-BFGS run in `optimize.py` from uniformly random angles stalled at vanishing overlaps, which is just a flat landscape and not evidence of anything. I replaced it with the alternating method.

**Symmetric optimality.** The question posed for the audit assumes the symmetric-product theorem needs nonnegative amplitudes. That premise is slightly off. Hübener et al. (arXiv:0905.4822) show that the closest product state to **any** symmetric state with \(N\ge3\) can be taken symmetric, whatever the signs. Nonnegativity matters only for a different result, namely the optimum lying at real nonnegative factors. Either way **the proof does not use any symmetric-optimality theorem.** The matching argument bounds overlaps with arbitrary product bras directly, so the signed amplitudes cause no problem.

Exact checks with `exact.py` (log in `exact.log`) cover r=4 at N=24, 40, 56, 72, 88, 104, 200, 296, 504, r=5 at N=48, 80, 112, and r=6 at N=96, 160. Formula (1) of the proof matches the exact coefficients to within 1e-60 in all of them. In every case \(M/2^N=1/2+\Delta\), \(0<\Delta<\lambda_{29}\), and the comparison \(|A_{2v}|P_n\le M P_uP_v\) holds exactly in integers for every \(v\).

## 3. The general-N argument, checked line by line

There are **no asymptotics, Stirling bounds or finite base range** anywhere. The scout's Stirling-plus-prefix plan was dropped and replaced by uniform inequalities. Each one is valid for all N.

1. **Fourier expansion (§2).** The odd part of the sign is anti-periodic under \(t\mapsto t+h\), so only odd frequencies survive. The coefficient is \(\frac4D\zeta^{-j}/(1-\zeta^{-2j})=-2i/(D\sin 2a_j)\), and I re-derived it. Each frequency is a product state \(e^{ia}(\cos a|+\rangle-i\sin a|-\rangle)^{\otimes N}\), which gives Eq. (1). Numerically, Eq. (1) agrees with the brute-force coefficients to 1e-60.
2. **Regrouping and \(0<\Delta<\lambda\).** Using \(w_{h-j}=w_j\) and \(\cos a_{h-j}=\sin a_j\), the differences \(d_j=w_j(\cos^Na_j-\sin^Na_j)\) are positive and strictly decreasing for odd \(j<D/4\). That makes \(\Delta\) an alternating sum with decreasing terms, so \(\Delta>0\). Then \(\lambda-\Delta=2(d_3+d_7+\dots)>0\), which needs \(3<D/4\), i.e. \(r\ge4\). Correct.
3. **Moment inequality (2).** \(x^uy^v\le\frac34P_uP_v/P_{u+v}\) for \(u,v\ge1\). The maximum is at \(x=u/n\). Write \(H_t=P_t/t^t\). The ratio \(Q(t)=(2t+1)t^t/(t+1)^{t+1}\) is decreasing, because \(\log(1+1/t)\ge2/(2t+1)\) by Hermite–Hadamard for \(1/s\). The bound \(\frac34\) is attained at \(u=v=1\). Correct, and Lean proves it (`moment`).
4. **Alternating unimodal bound.** \(T_j\propto\cos^{2u-1}a\,\sin^{2v-1}a\) is log-concave in \(a\) for \(u,v\ge1\), so the sampled sequence is unimodal. The layer-cake argument then gives |alternating sum| ≤ max. Correct. For r=4 Lean uses the two-difference version instead (`interior_bound`).
5. **Weight bound.** \(w_j\le w_1\le 1/(4\sin(\pi/8))\approx0.6533<2/3\). This uses the monotonicity of \(\sin z/z\) and needs \(D\ge16\). Correct. Together with items 3 and 4 it gives \(|C_{2v}|<\frac12P_uP_v/P_n\le M\,P_uP_v/P_n\).
6. **Matching argument (§4).** Take a random perfect matching of the \(2n\) sites. The probability that a weight-\(2v\) string is constant on every pair is \(P_uP_v/P_n\). Bound \(|\langle\phi|H\rangle|\le M\,\mathbb E\prod_{\text{pairs}}(|z_i||z_j|+|t_i||t_j|)\le M\) by Cauchy–Schwarz on each pair. Equality is attained at the \(|\pm\rangle^{\otimes N}\) endpoint whose sign matches \((-1)^\ell\), and I checked that \(C_0,C_N=\frac12\pm(-1)^\ell\Delta\) exactly. Correct, and Lean proves it (`comparison`).

## 4. Their checkers and Lean

* `checks/replay.sh` exits 0 (`replay.log`). The certificate regenerates byte-for-byte, the Krawtchouk and cyclotomic readers both PASS (44 states, 9,740 coefficients), and all 16 mutation runs REJECT.
* `lean/check.sh` passes on Lean 4.33.1 (`lean.log`). All four headline theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. A grep finds no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` or `extern`, and the only `decide` calls are trivial numeric side goals.
* **Faithfulness.** I read `sign`, `amp`, `unitP`, `scores`, `EG`, `lambda29`, `delta`, `lam` and `sites`. `amp` is the honest overlap. Each site contributes \((p_1\pm p_2)/2\), which is the bra's and the state's \(1/\sqrt2\) together, and the leaf is the true sign. The internal coefficient table `C` is tied to `amp` by the proved `transform`, so it is not trusted input.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | `lean/run.sh` line 9, `README.md` reproduction | Low | `exec lean` assumes `lean` is on PATH. On this box `~/.elan/bin` isn't on PATH, and the command fails with the misleading "exec: lean: cannot execute: Is a directory". It passed once I prefixed `PATH=$HOME/.elan/bin:$PATH`. Document this or use `$HOME/.elan/bin/lean`. |
| 2 | `README.md` / `proof.md` source quote | Low (unverified by me) | I couldn't check Eq. (28)–(29) and the Eq. (6) convention against the arXiv PDF because I had no network. Two internal transcriptions agree (scout and proof.md). Before publication, recheck the quote and Lemma 5's eigenvalue wording against v2, and check whether a later version exists. |
| 3 | `README.md` "Scope" | Info | "Positive X eigenvalue" is vacuous as a restriction, since no length gives eigenvalue −1 (checked up to N<600 for k=9 and k=17, and it follows from §1 since \(s(0)=+1=s(N)\) is forced). Worth stating so readers don't wonder about a −1 family. |
| 4 | `lean/Nine.lean` `conjecture`, `exact_value` | Info | These are stated for every \(L\in\mathbb N\), including \(L=0\) (N=8, an edgeless product state). It's harmless and documented in faithfulness.md. |
| 5 | `proof.md` §2 "the term j=3 gives strict inequality" | Info | This silently needs \(3<D/4\), which is true for r≥4. Saying so explicitly would make it clear why r=3 isn't covered by this route. |
| 6 | Numerical gap | Info | For large N the strict margin \(\lambda-\Delta\sim\cos^N(3\pi/16)\) is astronomically small. Strictness is analytic and doesn't depend on floating point, so this isn't a gap, but any plot or table should say so. |
| 7 | Novelty | Out of scope | I didn't re-audit priority because I had no network. Rely on PRIOR_WORK.md and the novelty-gate re-audit before publishing. |

## Reproduce this audit (from the parent folder)

```sh
cd audit-opus && python3 -m venv .venv && .venv/bin/pip install numpy scipy mpmath
systemd-run --user --scope -q -p MemoryMax=6G .venv/bin/python exact.py
systemd-run --user --scope -q -p MemoryMax=6G .venv/bin/python alt_opt.py 24 40 56
cd .. && PATH=$HOME/.elan/bin:$PATH FC=~/lean/formal-conjectures lean/check.sh && rm lean/*.olean
systemd-run --user --scope -q -p MemoryMax=6G checks/replay.sh
```
