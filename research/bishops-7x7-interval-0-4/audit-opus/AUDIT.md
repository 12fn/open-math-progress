# Adversarial audit: 7×7 bishops, I = [0,4], claimed minimum 19

Auditor: Opus, 20 Dec 2026. Offline, with network used only for pip. All computations ran under `systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3`.

## Verdict: SOUND WITH GAPS

The mathematics holds up. Under the folder's stated rules (vacancies only, blocking, equal positive frequency), 19 is the minimum. Three independent auditor computations agree, and the Lean proof rebuilds cleanly with only the standard axioms. The gaps all concern **interpretation and provenance**, not the proof. The result depends on the blocking convention, and the auditor could not check the source wording offline.

## 1. Rules

The folder never quotes the source text in full. RESULT.md quotes only the fragments "each number in I being used equally" and "what is the minimum number of pieces necessary?". PRIOR.md mentions source wording about "unoccupied squares".

| Question | Folder's reading | Auditor assessment |
|---|---|---|
| Does a bishop attack its own square? | No. Rays exclude the origin (`ray` uses strict row inequalities). | This is standard. It is also moot, because occupied squares are never counted. |
| Do pieces block? | Yes. A vacancy's count is the number of nonempty rays. | This is the standard chess convention. **The answer depends on it.** Without blocking, a 14-bishop board is balanced (shown below), so the claim would be false under that reading. The only folder evidence for blocking is a hand-transcribed [0,3] diagram in control.py, which the auditor could not re-check offline. |
| Do occupied squares count? | No. Only vacancies are counted. | The arithmetic forces this reading. If all 49 squares counted, [0,4] would need 5t = 49, which is impossible, and [0,3] on 7×7 would need 4t = 49, yet the source shows a [0,3] diagram. So vacancies-only is the only reading under which the table makes sense. |
| What does "each number used equally" mean? | h0 = h1 = h2 = h3 = h4 = t with t ≥ 1, so K + 5t = 49. | This is natural. If t = 0 were allowed, the only extra board is the full board (K = 49), so the minimum is unchanged. Every count a bishop can produce (0 to 4) lies in I, so "count in I" adds no constraint. |

**Ambiguity noted.** PRIOR.md says the corner of the source's 7×7 subtable reads "N" (knight) while its heading says Bishops. The folder settled this from tile image filenames. The auditor could not verify it offline. If the cell were really a knight cell, the whole result would be about the wrong piece.

## 2. The 19-bishop witness

I re-evaluated the board with my own ray walker (`sat_check.py`, `count_profile`). Results:

- With blocking, vacancies only: **[6,6,6,6,6]**, 19 bishops. **Verified.**
- Without blocking: [6,4,6,5,3,3,3], which includes counts 5 and 6 and so fails. The witness is therefore valid only under blocking, which matches the folder's claim.
- Counting occupied squares too: [7,14,13,6,9], which also fails. This is consistent with the analysis above.

My SAT solver and CP-SAT also each found a *different* 19-bishop board, and both re-verified by brute force.

## 3. Independent lower bound (auditor's own encodings)

| Method | File | Result |
|---|---|---|
| CNF built directly from the rules (ray-OR variables, per-square exact-k pattern clauses, sequential-counter cardinalities), solved with CaDiCaL 1.5.3 via pysat | `sat_check.py` → `sat_check.log` | K = 4, 9, 14 (t = 9, 8, 7): **UNSAT**. K = 19: SAT, model re-verified. |
| Encoding self-test: fix 300 random boards as assumptions and compare forced profile literals with brute force | `alt_and_selftest.py` | All 300 match. The CNF neither over- nor under-constrains. |
| CP-SAT integer model minimizing K over all t ≥ 1, without adding K + 5t = 49 | `sat_check.py --cpsat` | **OPTIMAL, objective 19 = bound 19.** |
| Exhaustive numpy enumeration of each colour class (2^25 and 2^24 subsets), then convolution of the profiles | `enum_count.py` → `enum_count.log` | Placements by t: t = 1, 2, 3, 5, 7, 8, 9 give 0. t = 4 gives 556,720. **t = 6 gives 904,616.** |

The enumeration independently reproduces the folder's 9,375 even and 6,070 odd profiles, the 56 compatible pairs and **904,616** optimal placements. It also confirms every inequality in proof.md's finite lemma. My exact maxima of W for k ≤ 4..10 are even [2,4,6,9,12,16,19] and odd [2,4,8,10,12,16,18]. Each is at most the stated bound, with the even bounds loose at k = 6 and 7, as proof.md says. min L at k ≤ 3 is 16 (even) and 15 (odd), so L ≥ 15 holds. Both equality implications hold: 2 even profiles and 36 odd profiles, with no exception.

## 4. Lean

- **Statement faithfulness** (`lean/Bishop.lean`):
  - `ray` gives exactly the four diagonal directions. I checked each of the d = 0..3 cases by hand.
  - It excludes the origin and is restricted to `grid`.
  - `hits` counts rays that contain any bishop, which is the blocking semantics.
  - `freq` counts vacancies only.
  - `Balanced` means there is a t > 0 such that freq = t for every i < 5.
  - `pieces` counts bishops.

  So `optimum : (∃ b, Balanced b ∧ pieces b grid = 19) ∧ (∀ b, Balanced b → 19 ≤ pieces b grid)` states exactly the folder's reading. Off-grid values of `Board := Nat → Bool` are never consulted.
- **Hygiene.** The sources contain no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `extern` or `unsafe`, and no notation, macro or instance trickery. The only options set are heartbeat and recursion limits and `Elab.async false`.
- **Rebuild.** I copied the sources to `audit-opus/lean-rebuild/` (sha256 in `lean-src.sha256`) and ran `build.sh` with `FC=$HOME/lean/formal-conjectures`, which pins Lean 4.33.1. All modules compiled. Compute took 12.8 s at 2.74 GB peak RSS. Main printed `'Bishop.optimum' depends on axioms: [propext, Classical.choice, Quot.sound]` and exited 0. See `lean-build.log`.
- The theorem is in a local namespace, not in the FC repository. FC supplies only the toolchain. This is fine.

## 5. Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md "Statement settled", PRIOR.md | Medium | The answer depends on the blocking convention. Without blocking, a 14-bishop board is balanced (`alt_and_selftest.log`: 7 vacancies at each count 0–4, re-verified). CP-SAT found 14 with lower bound 9 and was not run to optimality. RESULT.md mentions the control but does not say plainly that **the answer changes** under the other convention. The sole source-based evidence is a hand transcription of an image diagram. Recommendation: state this dependence explicitly. |
| 2 | RESULT.md, PRIOR.md | Low–Medium | The source problem sentence is not quoted verbatim, even though the task prompt required quoting the exact statement. The "unoccupied squares" wording is only paraphrased. The auditor could not verify it offline. |
| 3 | PRIOR.md ("corner of its 7×7 subtable says N") | Low–Medium | The table labels conflict (Bishops heading, N corner). This was resolved from image filenames, which is not independently verifiable here. If it were actually the knight cell, the result would answer a different question. |
| 4 | RESULT.md "two independent exhaustive computations" | Low | search.cpp and verify.cpp were written by the same agent in the same session, so they are not truly independent. This audit's pysat, CP-SAT and numpy encodings now supply genuine independence, and they agree. |
| 5 | proof.md finite-lemma table | Info | The bounds are not tight (even k ≤ 6: max 6 vs stated 8; k ≤ 7: 9 vs 10). proof.md already says so, and the bounds are still valid. |
| 6 | Whole folder | Info | No defects were found in the witness, the lower bound, the census count or the Lean encoding. |

## Reproduce

From `audit-opus/`, create a venv with `python-sat ortools numpy`, then run:

- `python sat_check.py --cpsat` (about 3.5 min)
- `python alt_and_selftest.py` (15 min, CP-SAT time cap)
- `python enum_count.py` (13 s)
- `cd lean-rebuild && ./build.sh`

The venv and all build products were deleted after the run.
