# Adversarial audit: no ZFM-structured optimal (M, M/2−1) CZCP seeds at M = 60…92

Auditor: Opus 5.5 (independent referee), 2026-12-19. Source: local text of arXiv:2109.04934v2
(`novelty/prepub-fields3/audit/2109.04934.txt`), Definitions 1–4 and the open question on p. 11.

## Verdict: **SOUND**

The definitions match the source. My own raw enumeration confirms 0 seeds at M = 60, 66, 70, 72
and 76. I rebuilt Lean `exclude60` and `no_odd_seed` from source, and they check with standard
axioms only.

## 1. Definition check
- **Definition 1 (ACCF)** is ρ(a,b;u) = Σ a_i b_{i+u} for u ≥ 0, with the swapped form for u < 0.
  Lean `corr x y L k` is the u ≥ 0 branch. Negative lags are covered by `corr d c`, using
  ρ(c,d;−u) = ρ(d,c;u). **Matches.**
- **Definition 3 (CZCP)**: T1 = {1..Z}, T2 = {N−Z..N−1}. C1 requires the AACS to be zero on
  |u| ∈ T1∪T2. C2 requires the ACCS to be zero on |u| ∈ T2. Lean `CZCP` has exactly these ranges
  (`1≤k≤Z ∨ M−Z≤k<M`, and `M−Z≤k<M`). **Matches.**
- **Structure (p. 11 display)**: c = (c_0..c_{M/2−2}, c_{M/2−1}..c_{M−1}), and d has the same
  prefix of length M/2−1 with the rest negated. That is c = (a,b), d = (a,−b), |a| = n−1,
  |b| = n+1. Lean `Seed a b n` = `CZCP (join a b (n−1)) (join a (−b) (n−1)) (2n) (n−1)` plus sign
  conditions. **Matches.**
- **"Optimal"**: the question asks for *optimal* pairs. The auditee proves the stronger claim that
  no pair of this structure reaches width n−1 at all, whatever Zmax is, which implies there is no
  optimal one. This is a valid strengthening, so nothing depends on the unknown Zmax.

## 2. Reduction, re-derived myself
In ρ(c;u)+ρ(d;u), same-block products appear twice and cross-block products cancel, so the sum is
2(C_a(u)+C_b(u)). For u ≥ n+1, both C_a(u) and C_b(u) vanish, since |a| = n−1 < u and |b| = n+1
≤ u. For C2 at u ≥ n+1, every product pairs i ≤ n−2 (in a) with i+u (in b), and the two directed
terms cancel. **So the conditions are exactly C_a(k)+C_b(k) = 0 for 1 ≤ k ≤ n−1**, as proof.md (1)
says.

I also checked the §3 odd-n argument by hand:
- The polynomial identity gives e·U² = e + 2z^n + e z^{2n}, so A² − D² = 2e(n−1)z^{n−2}.
- (A−D)(A+D) is a monomial, so each factor is a monomial.
- Since a_i, D_i = ±1, each position contributes to exactly one of A−D and A+D, so n−1 = 2.

**Correct.** It also agrees with my search, which finds 0 at all odd n tested (5–19, 33 and 35).

## 3. Independent enumeration (my own: `seeds.cpp`)
I deliberately avoided the auditee's machinery: no mirror/reversal-product laws (2)–(3), no parity
classes, no tables. The search:
- processes lags k = n−1 down to 1, assigns every entry each lag needs, and checks the lag sum
  exactly;
- normalises only a0 = b0 = b1 = +1, which is valid because the blocks can be negated
  independently and the alternation x_i → (−1)^i x_i applies to both;
- re-checks **every survivor directly against Definition 3** on the full (c,d), which aborts on
  any mismatch.

| M | 6 | 8 | 12 | 16 | 20 | 24 | 28 | 48 | 56 | **60** | **66** | **70** | **72** | **76** |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| mine | 2 | 2 | 4 | 4 | 2 | 2 | 4 | 8 | 4 | **0** | **0** | **0** | **0** | **0** |
| auditee | 2 | 2 | 4 | 4 | 2 | 2 | 4 | 8 | 4 | 0 | 0 | 0 | 0 | 0 |

I also got 0 at every other even M ≤ 40, which agrees with the claimed spectrum. The positive
counts at 48 and 56 match exactly (8 and 4), which validates the searcher. Raw node counts at the
targets range from 2.3e8 (M = 60) to 1.0e10 (M = 76, 265 s). I did not run 84, 88 and 92: by
extrapolation each would take from about 30 minutes to several hours, so they rest on the
auditee's Lean proof and their two C++ programs.

## 4. Lean
- Statement: `Seeds.targets : n ∈ {30,33,35,36,38,42,44,46} → ¬ HasSeed n`, where
  `HasSeed n := ∃ a b, Seed a b n`. This is exactly the claim with n = M/2. `Signs` asks for ±1
  at all naturals, which is harmless, because a finite seed extends by +1 and only indices < M are
  read.
- **Rebuilt** in `audit-opus/lean-rebuild/` (copies of Seeds, Table, Linear and M60), against
  Lean 4.33.1 and FC Mathlib:
  - `Seeds.exclude60`: [propext, Classical.choice, Quot.sound]
  - `Seeds.no_odd_seed` (covers 66 and 70): same axioms
  - `Seeds.even_search`: same axioms
- No `sorry`, `axiom`, `native_decide` or `implemented_by` appears in any .lean file.
- I did not rebuild Spectrum.lean or M72–M92. The truth tables are up to 2^21 bits, and the
  auditee's log shows they pass.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md "Further results" | Low | Lean covers only n ≤ 50, so the spectrum through M = 166 for multiples of 4 relies on C++ only. It is labelled correctly as outside Lean, but this extension should not be cited as formally verified. |
| 2 | proof.md §1 "Why the form covers every pair with central magnitude two" | Low | The extra claim that there is no (M, n−1)-CZCP with \|AACS(n)\| = 2 at all is a paper-only induction (Lemma 3-style). It reads correctly, but it is outside Lean and outside my checks. It is a secondary claim. |
| 3 | proof.md §5 | Info | The auditee's C++ enumerators depend on the mirror-product laws (2)–(3). My search does not, and it agrees through M = 76, so those laws are corroborated empirically as well as by Lean. |
| 4 | Scope | Info | The open question asks for "other constructions", which is broader. This result settles only the finite cells listed. RESULT.md states this limit correctly. |

## Files
- `seeds.cpp`: independent search. Usage: `./seeds M`.
- `run_*.log`: outputs.
- `lean-rebuild/`: the rebuilt modules and their .olean files.
