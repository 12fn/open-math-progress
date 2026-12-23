# Adversarial audit: optimal 13×13 binary alignment mark, distance 58

[Note added on 23 December 2026: `RESULT.md`, named below, is now `README.md`.]

Auditor: Opus 5.5 (independent referee), 2026-12-20. Target: `grinds/square-mark-13/`
(RESULT.md, proof.md, certificates/13.grid, certificates/strips, base/).

## Verdict: **SOUND**

The witness has weight 100 and maximum sidelobe 42, so its distance is 58. The upper bound of 58
holds for every 13×13 0/1 mark under the same definition, with no assumptions on weight or
symmetry. I checked it two independent ways: by replaying the base SDP certificate with the
earlier audit's own checker, and with my own checker for the new strip certificate. So F(13) = 58.
The only gaps are minor and procedural: no local copy of the paper to re-read, and the upper
bounds are not in Lean (both listed below).

## 1. Witness, recomputed with my own code (`overlap.py`)

This is a brute-force set-translate overlap over shifts in [−15,15]², which deliberately goes
beyond the 25×25 box. It does not use the auditee's code.

- Weight 100, maximum overlap over all nonzero shifts 42, so **distance 58**.
- 36 signed shifts attain 42, which matches RESULT.md. They include (0,±1), and the list agrees
  exactly with checks.log.
- No shift outside [−12,12]² has a nonzero overlap, so the 625 shifts in the box are all that matter.
- The grid is not transpose-symmetric (as RESULT.md says). Sanity check: the base 13-grid
  rescored at 100/43/57, matching the earlier audit.

## 2. Definition (Michel, arXiv:1609.04530)

The definition is eq. (1): A_R(τ1,τ2) = Σ R_ij R_{i+τ1,j+τ2}, with zero padding, over a 0/1
matrix. The distance is d1 = l − s, where l is the number of ones and s is the maximum of A_R over
all (τ1,τ2) ≠ (0,0), both signs included. proof.md's Q(x) = min_{h≠0} (A_0 − A_h) is exactly
this. Shifts outside the box contribute 0, so including them changes nothing, because 42 > 0.
"Weight minus max" is the right quantity. It is the same as "peak minus maximum sidelobe", since
A_0 = l. **58 is the distance under Michel's definition, not a variant.** RESULT.md also scopes
the claim correctly: primary distance only, with no claim about the secondary histogram ordering,
the symmetric class or uniqueness.

Caveat: the arXiv text is no longer at the path the base audit cited
(`novelty/prepub-fields3/audit/`), and network access was off-limits. I am relying on the base
audit's direct quote of eq. (1) and §1, and on base/proof.md, which agree with each other. See
issue 1.

## 3. Upper bound 58, under the same definition

**Base certificate (SDP/odd-square cuts).** base/proof.md defines exactly the same Q and F(n),
with the minimum over all of Z²∖{0}. The base audit rebuilt that certificate independently and
found it covers every mark, of any weight and with or without symmetry, giving U/W = 58.1838.
I re-ran the base auditor's `bound.py` (copied here as `bound_replay.py`, with only the path to
the certificate changed) against the unchanged `base/certificates/13.bound`. Its mtime predates
the base audit. Log: `bound_replay.log`.
- PD verified exactly. U/W = 58.183808752696, so Q ≤ 58.
- As a consistency test with the **new** witness, the certificate must satisfy
  0 < B(witness) ≤ U − 58W = 0.1838. It gives B = 0.0278, which passes. A mark at distance 58
  sits inside the narrow slack, as it should.

**New strip certificate.** This is an independent second proof, and it also shows the bound
holds with only Manhattan-length ≤ 4 shifts. My `strips_check.py` (log `strips_check.log`) was
written from the spec, not from independent.py.
- Exact integer coefficient comparison of F(x) = Σ_{h∈H} 4v_h(p − A_h) against
  offset + Σ_s P_s, expanding y = 2x − 1, gives 0 mismatches and offset 4840862500, as claimed.
  The 20 directions and W = 10^8 are reconstructed independently.
- Every term lies inside its strip. All 22 strips (11 column triples, 11 row triples) are present.
- Strip maxima come from a different DP: a block transfer matrix over 3-pixel cross sections with
  4 blocks of memory. My code asserts that every pair spans at most 4 blocks. The 22 maxima match
  checks.log exactly. Their sum is 977404004, so F ≤ 5818266504 < 59W = 5.9·10^9.
- At the witness, F = offset + ΣP = 5800950000, which confirms the identity at a real point.
- The logic holds: W·min_{h∈H} D_h ≤ F ≤ 58.18W, so some short shift has D ≤ 58.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md / proof.md, definition citation | Low (procedural) | I could not re-read Michel's text myself, because the local copy is gone and network access was disallowed. The definition rests on the base audit's quote plus base/proof.md. These are consistent with Skirlo et al.'s standard peak-sidelobe distance, so the risk is low. A one-minute re-read of arXiv:1609.04530 eq. (1) and §1 before publishing would close it. |
| 2 | RESULT.md "Why the optimum follows" | Low | The upper bounds (the SDP certificate and the strip identity/maxima) are checked by Python, not the Lean kernel. RESULT.md states this honestly. There are now three independent implementations of the SDP check (two from the auditee, plus the base auditor's checker re-run here) and two of the strip check (independent.py and mine), which is adequate. |
| 3 | RESULT.md headline framing | Info | This builds on base/'s result that 57 ≤ F(13) ≤ 58. The new content is the 58-witness, which closes the enclosure, plus a short-shift strip bound. Michel's printed value of 52 is a weak baseline (see the base audit, issue 1). The defensible headline is "F(13) = 58 exactly", and it is phrased that way. |
| 4 | RESULT.md, search replay note | Info | The parallel search crashed on shutdown. This is irrelevant to correctness, because the grid is verified directly. It is disclosed. |

## Files
- `overlap.py`: independent recomputation of the witness overlaps.
- `bound_replay.py`, `bound_replay.log`: the base auditor's SDP checker re-run on the base
  certificate, with the new witness consistency check.
- `strips_check.py`, `strips_check.log`: independent strip-certificate checker (identity plus
  block-DP maxima). Run with a numpy Python, e.g. `scouts/A-graphs/.venv/bin/python`.
