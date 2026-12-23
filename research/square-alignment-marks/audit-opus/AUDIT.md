# Adversarial audit: five improved square binary marks (Michel, arXiv:1609.04530)

[Note added on 23 December 2026: `RESULT.md`, named below, is now `README.md`.]

Auditor: Opus 5.5 (independent referee), 2026-12-19. I used the local copy of the arXiv text
(`novelty/prepub-fields3/audit/1609.04530.txt`) for definitions and Table 1.

## Verdict: **SOUND WITH GAPS**

All the numbers hold up: the five distances, the five strict improvements, and the optimality of
14, 15 and 19 through my own rebuild of the SDP certificates. The gaps concern framing and
coverage, not correctness. The baseline being beaten is a set of printed values that the paper's
own construction cannot attain, so "strictly better than Table 1" is a weak novelty bar. I did not
audit Theorems 2 and 3 in depth.

## 1. Definition check
Michel eq. (1) defines A_R(τ1,τ2) = Σ R_ij R_{i+τ1,j+τ2} with zero padding. Section 1 gives
d1 = l − s, where l is the number of 1s and s is the max of A over (τ1,τ2) ≠ 0, with both signs
allowed. proof.md's Q(R) = min_h (p − A_h) is the same thing. **Matches.**

Table 1, as printed in the arXiv text: 13→52, 14→56, 15→62, 17→84, 19→96. **Matches the quote.**

## 2. Witness distances (my own `grids.py`, brute-force shifted overlap)

| n | weight | s | Q | mult | printed | strict? |
|---|---:|---:|---:|---:|---:|---|
| 13 | 100 | 43 | 57 | 2 | 52 | yes |
| 14 | 118 | 52 | 66 | 16 | 56 | yes |
| 15 | 132 | 57 | 75 | 20 | 62 | yes |
| 17 | 172 | 78 | 94 | 8 | 84 | yes |
| 19 | 211 | 95 | 116 | 28 | 96 | yes |

All agree with RESULT.md, and every grid is transpose-symmetric.

I also checked Example 5.2. The `ex52.grid` file matches the paper's displayed R'_I row for row,
and it scores Q = 16, while the paper claims 18. **The auditee's erratum claim is confirmed.**

## 3. Global optimality at 14, 15, 19 (and the enclosures at 13, 17)
I re-derived the certificate check from the spec in proof.md with my own code (`bound.py`):
- I build the homogeneous quadratic B(y) in exact rationals:
  - U u² − W p,
  - Σ λ_ab · (orbit mean of A_h), with R = (u+y)/2,
  - Σ β_i (y_i² − u²),
  - − Σ (w/8) Σ_g (l_gv² − u²), over the 8 square symmetries.

  I then scale B to an integer matrix.
- PD proof: float Cholesky of a shifted normalised matrix gives integer L, then the exact
  residual E = 2^80·M − L Lᵀ is checked with big integers, then E is shown to be strictly
  diagonally dominant with a positive diagonal. Then M = (L Lᵀ + E)/2^80 is PD.
- The soundness logic is checked. On a mark, y_i² = u² = 1 and l_gv is an odd integer, so
  l² − 1 ≥ 0. So B(y) ≤ U − Σλ(p − Ā) ≤ U − W·Q. B PD gives B > 0, so Q < U/W.

| n | dim | PD (exact) | U/W | bound | witness | B(witness) in (0, U−WQ]? |
|---|---:|---|---:|---:|---:|---|
| 13 | 170 | yes | 58.18 | ≤58 | 57 | yes |
| 14 | 197 | yes | 66.78 | **≤66** | 66 | yes |
| 15 | 226 | yes | 75.79 | **≤75** | 75 | yes |
| 17 | 290 | yes | 95.24 | ≤95 | 94 | yes |
| 19 | 362 | yes | 117.00 (116.9956) | **≤116** | 116 | yes |

Negative controls, run on n = 14 with my checker:
- dropping half the cut list makes the matrix indefinite;
- lowering U by 0.5 makes it indefinite, as it must, since B(witness) = 0.36.

So the certificates are tight, and my matrix construction is not trivially PD.
**The optimality claims at 14, 15 and 19 hold, without assuming symmetry or fixing the weight.**

The unit-shift corollary at 13 and 17 (that e = 0 or e ≤ 1) follows from the same U, W and
λ_10. I checked the arithmetic by hand from the table and did not run separate code for it.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md headline; proof.md "A problem with the published benchmarks" | **Medium (framing)** | The printed Table 1 values exceed the paper's own construction class: the 4n−6 bound gives 46 < 52 at n = 13, and the auditee proves this. The paper's printed numbers are therefore unreliable (Ex. 5.2 also mis-scores). Beating them is real but a low bar, because generic annealing clears it by 5–20. The defensible headline is the **exact optima F(14)=66, F(15)=75, F(19)=116**, which are new and stronger. The "five improvements" are secondary. RESULT.md does disclose this. |
| 2 | RESULT.md "Trust" | Medium | The upper bounds (the actual novel content) are **not** in Lean. Only the witness distances are. The bounds rest on two of the auditee's integer checkers plus my independent rebuild (`bound.py`). That is three implementations of one spec, which I consider adequate, but it is not kernel-checked. |
| 3 | proof.md Theorem 2 (mixtures) and Theorem 3 (asymptotics, derandomisation) | Low–Medium | Not audited in depth. Theorem 3 is a paper-only argument with several O(·) steps, e.g. the path-start count and the claim that "interval meets a bounded number of bands". It reads plausibly but has not been refereed. Treat it as unrefereed until someone goes through it carefully. |
| 4 | PRIOR_WORK.md | Low | The journal version (JVST B, DOI 10.1116/1.4967995) could not be read (HTTP 403). The journal Table 1 might differ from arXiv v1. Any claim of an erratum or an improvement should say "arXiv v1". |
| 5 | bound files | Info | The bound for n=19 is tight: U/W = 116.9956, under 0.5% from 117. It is still a strict inequality, which is all the proof needs. |

## Files
- `grids.py`: Q recomputation.
- `bound.py`: independent exact SDP-certificate checker. Run it with the numpy venv at
  `scouts/A-graphs/.venv/bin/python bound.py <n> <b*> <Qwitness>`.
- `bound.log`: output of `bound.py`.
