# Adversarial audit — 4–8–8 independent-set constant and free-table corrections

Auditor: Opus (independent referee), 2026-12-20. Everything I ran is in this folder:
`count488.py` (my geometric counter), `my_free.txt` (its 9×9 output), `enclose.py` (my rigorous
enclosure), `verify.log` and `lean.log` (their checkers).

## Verdict: **SOUND** (minor gaps, none affecting the mathematics)

I tried to break it three ways: recounting, re-deriving the enclosure with my own code, and
checking the bound inequalities. All three agree with the claim.

## 1. Method check (proof.md §§2–4)

- **Normalization (§2).** T_m is symmetric and nonnegative. The bounds r^n ≤ f ≤ 3^{2m} r^n are
  correct, a_m is Cauchy by the rotation argument, and so η = exp(p/4) with r_m^{1/m} → η^4. Valid.
- **Even-trace sandwich (4).** T_m is real symmetric, so the eigenvalues are real and λ^{22}, λ^{24} ≥ 0.
  That gives r^{24} ≤ Σλ^{24} = Z(24) ≤ r^2 Σλ^{22} = r^2 Z(22). Valid, with no positivity
  assumption on individual eigenvalues.
- **(5)→(6).** The majorize/minorize arguments with v normalized to min 1 and u to max 1 are
  correct, and the constants depend on w only, not m. So b ≤ η^8 a and η^{96} ≤ c. Valid.
- **Mask lift (§4).** (B_w lift z)(q) = Σ_t K^{⊗w}(s(q),t) g(t) z(t) is a correct grouping. I
  brute-forced g(s) by enumerating all 3^w cyclic row states for w = 5, 8 and 11. It equals their
  closed form `multiplicity()` on every mask, including the all-ones mask (g = 2).
- **Orbit reduction.** z is constant on the dihedral orbits by construction. K^{⊗w} and diag(g)
  commute with rotation and reflection, so checking ratios at the representatives is enough. The full
  vector is transformed, not just the representatives. Valid.
- **Rigor of the enclosure.** check_entropy.py works only with Python integers: floor quotients
  give a lower bound, floor+1 gives a strict upper bound, and the endpoint tests A·L^8 < B·D^8 and
  C·D^{96} < S·U^{96} are exact. No floating point enters the decision. The producer (search.cpp)
  is untrusted and that's fine.
- **Cylinder identity (2).** I built cylinders geometrically, octagons with x taken mod w, and
  counted them with my DP. They match 1^t B_w^m 1 from my mask transfer for (m,w) =
  (1,3), (2,3), (2,4), (3,4), (2,6), (3,5).

## 2. Independent counts (check_free-free)

`count488.py` builds the patch from octagon 8-cycles at exact rational coordinates, with vertices
at 1/3 and 2/3 of each cell side. It's a different construction from their ×4 integer grid. It
counts with a frontier DP and checks against brute force on 1×1 (47 = C8), 1×2 (779) and
2×2 (74753).

- My 81-cell table is **identical** to `cert/free.txt` and symmetric.
- Against `printed.txt`: **18 of 57** populated cells differ, exactly the 18 they list. Every
  correction matches my count, so I confirmed all 18, well above the 5 required.
- 4×5 = 5×4 = **21891571255589181059**. 5×5 = **400989410760263909570575**.
- Their mod-8 rule (7 / 1 / 3 for odd-odd / even-even / mixed) holds on all 81 of my counts.
- The cells that agree, e.g. 4×4 = 6890559309027361, confirm that the convention (free boundary,
  boundary squares truncated to their existing ports) matches the archive. The disagreements are
  not a convention mismatch. The printed table also contradicts itself at f(4,5) ≠ f(5,4).
- Side note: the wrong values are *not* IEEE doubles, which I checked. The cause stays unknown, as
  they say.

## 3. Independent enclosure

`enclose.py` uses the same theorem, (4)–(6) with widths w and w+2, in my own code. It uses
brute-force g, a float Perron vector rounded to integers, an exact integer K^{⊗w} transform on all 2^w
masks with no symmetry reduction, and exact Fraction endpoint bisection. Widths 12/14 give

  1.5495601013356 ≤ η ≤ 1.5495601013358   (width 2e-13, much tighter than the 1e-6 target),

which **contains** their interval. It's also consistent with Zhang's (1.549560101247…,
1.549560101400…) and with the scout's float estimate.

## 4. Their checkers

- `verify.sh` (check_free, check_entropy, mutate) passes in 4 min: 81 counts, 18 differences, the
  exact quotients for w = 22 and 24, `OK … < eta < …`, and all 5 mutations rejected.
- `check_writeup.py` reports OK. It fails while a venv sits inside the tree because of the
  file-size scan, which is harmless.
- Lean 4.33.1: column1–9 use no axioms, `lowInt`/`highInt` use propext only, and
  `certified`/`result` use the standard three axioms. No sorry.

## Issues

| # | Location | Severity | Reason |
|---|----------|----------|--------|
| 1 | printed.txt / check_source.py | Minor (gap) | The transcription of the two archived tables could not be checked offline (no network allowed). The "18 wrong" claim depends on printed.txt faithfully copying both PDFs. The internal f(4,5) ≠ f(5,4) inconsistency and the mod-8 test make a transcription error unlikely to change the conclusion. A human should eyeball one or two cells in the PDFs before anyone emails the author. |
| 2 | lean/Strip.lean `result` | Minor (disclosed) | It's conditional: the Lean doesn't instantiate the graph Family/Witness hypotheses or check the 450k-coordinate vectors. faithfulness.md discloses this correctly. The real proof is the paper argument plus the Python integer check, and I re-derived both. |
| 3 | mutate.py | Cosmetic | The width-22 and width-24 mutations are rejected by pinned-quotient equality, not by the inequality failing. That's fine as a regression test, but it shouldn't be presented as evidence the inequality is tight. |
| 4 | README.md "publisher's typesetting not verified" | Minor (disclosed) | The corrections apply to the Melbourne archive copies. The Springer version of record may differ. |

No errors found in the mathematics, the certificate logic or the counts.
