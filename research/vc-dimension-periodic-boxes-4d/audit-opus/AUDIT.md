# Referee audit: VC(B_per^4) >= 16

Auditor: Opus (adversarial referee), 2026-12-20. Target: `sweeps/periodic-box-4d/`.

## Verdict: SOUND

The 16-point set is real, every one of the 65,536 subsets is cut out by a valid periodic box, and the Lean statement says what the claim says. I couldn't break it. The remaining gaps are about provenance and novelty, not the mathematics.

## 1. Definitions

- **Class used.** Each factor is a closed arc [a,b] on T = [0,1)/~ with a != b. When a < b it is the ordinary interval. When b < a it wraps through 0. A box is a product of four such arcs, with endpoints and lengths independent on each axis. These are boxes, not cubes.
- **Does the certificate respect it?** Yes, and it does so robustly. In my exact check, every endpoint sits at least 1/64 from every sample coordinate on its axis, and no arc is longer than 31/32. So the certificate never uses:
  - equal endpoints,
  - a degenerate arc,
  - the full circle,
  - an endpoint lying on a sample point.

  This means the traces are the same under closed, open or half-open conventions, and whether or not the full circle or an endpoint at 1 is allowed. The witness family is contained in every plausible reading of the source's B_per^4. "Two distinct endpoints" automatically excludes the whole circle, because a closed arc with a != b misses the open arc (b,a). The certificate is valid either way.
- **Source's value for d=4.** As quoted in SHORTLIST/NOVELTY/RESULT, it is "VC(B_per^4) >= 15" (p. 2 remark, credited to Scheucher via personal communication), with exact values 3, 6, 11 for d = 1, 2, 3. **I did not re-read the PDF myself**, because the network was banned for this audit. The construction's validity doesn't depend on this; only the "improves the record" framing does.

## 2. Independent check (`audit-opus/my_check.py`, my own code, exact `Fraction` arithmetic)

- I built the points from `cert/order.txt` only: label (p_r + 4j) mod 16 at rank r gets coordinate (4r+2)/64. All 16 points are distinct and lie in [0,1)^4.
- **Part A (certificate):** for all 65,536 rows of `cert/boxes.hex`, I parsed the arcs as rationals, checked 0 <= a,b < 1 and a != b, and tested membership with the explicit two-case inequality (not the mod-distance trick the project uses). Every row realizes exactly its mask. PASS.
- **Part B (certificate-free search):** per axis, I enumerated all closed arcs with endpoints on sample coordinates or at two interior points of each gap. That covers every possible trace, including endpoints sitting on points. I then intersected the per-axis traces across the four axes. Reachable counts were 242, 5,598, 38,506 and 65,536, which is the full power set and matches the project's independent counts.
  - My first version used one midpoint per gap. It gave 241 on axis 0 because it was missing the empty trace. That was a limitation of my search, not of the result, and adding a second point per gap fixed it.

## 3. Lean statement (`lean/Boxes.lean`)

- `Circle := Set.Ico (0:ℝ) 1`, `arc` is exactly the two-case closed-arc predicate, `boxes` requires `a j ≠ b j` on every axis, and `shatters H C := ∀ S ⊆ C, ∃ B ∈ H, B ∩ C = S`. `sixteen : ∃ C, C.Finite ∧ C.ncard = 16 ∧ shatters boxes C`. This is a faithful statement of the claim, about real points rather than an encoding.
- `lower_bound : 16 ≤ VC boxes`, where VC is the iSup of `ncard` over finite shattered sets. This is fine.
- I grepped for `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern` and `unsafe`: none found. The finite facts are proved with `decide +kernel`.
- **Rebuilt** in a copy under `audit-opus/` (since deleted) with Lean 4.33.1 and the formal-conjectures Mathlib, capped at 6G and 4 CPUs. It took about 11 seconds. Both theorems report only `[propext, Classical.choice, Quot.sound]`.

## 4. Their checkers (run in a copy)

| Check | Result |
|---|---|
| `check_order.py` | PASS: 242 / 5598 / 38506 / 65536 |
| `check_boxes.py` | PASS: all 65,536 rows |
| `mutate.py` | All 3 corruptions rejected with the expected diagnostics |
| `lean/mutate.sh` | Kernel rejects the wrong row-1 box (`traceCol` decide mismatch) |
| `make_boxes.py` + `transpose.py` regeneration | Byte-identical SHA-256 for `boxes.hex` and `Data.lean` |

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | README.md "Exact target", NOVELTY.md item 6 | Low (provenance) | The baseline of >= 15 comes from a personal communication in the paper, and Scheucher's computations are unpublished. 16 may already be known privately. This can't be ruled out, and README.md correctly makes no record or priority claim. The novelty gate re-audit before publishing still applies. |
| 2 | This audit, section 1 | Low | I didn't re-read the source PDF offline (network ban), so the source's exact arc convention is taken from the project's quotes. This doesn't matter for correctness: the witnesses stay 1/64 clear of all samples and never use the full circle, so they are valid under every convention. |
| 3 | `lean/Boxes.lean` | Info | The torus is modeled as [0,1) representatives with bespoke `arc`/`box` definitions rather than Mathlib's `AddCircle`. I checked the definitions by hand and they are faithful. A reader just has to trust ~10 lines of local definitions instead of library ones. |
| 4 | README.md "Replay" / `lean/env.sh` | Info | The replay depends on a local prebuilt Mathlib at `~/lean/formal-conjectures`. It is not self-contained for outside reproduction, so publishing needs a lakefile or pinned manifest. |
| 5 | `proof.md`, finiteness paragraph | Info | The bound n(n-1)+2 <= n^2 for n >= 2, then n^8 at n = 64 giving 2^48 < 2^64, checks out. It isn't needed for the lower bound. |

No correctness issues found.
