# Hostile referee audit: cubic neighbourhood design spectrum (order-28 exclusion)

Auditor: Opus (independent referee), 2026-12-21. Scope: `proof.md`, `README.md`, `gen.cpp`, `tally.cpp`, `lower.hpp`, `exact.cpp`, `driver.hpp`, `index.txt`, `census/`, `base/cert/`.

## Verdict: **SOUND WITH GAPS**

I tried to break the order-28 exclusion and could not. Every pruning rule is a valid necessary condition, and I re-derived each one. The generator's coverage of the pruned class is confirmed by my own pynauty-based orbit sums, which match their direct labelled counts to all 23 digits. A 1.55M-step random switch walk found no graph missing from the census. My independent SAT exact cover found no K₄ decomposition on any sampled graph.

The gaps are about trust, not errors:
- **(a)** The cover phase is a single exhaustive C++ run per graph. Only 2% has a second-variant replay, plus my small SAT sample. No proof certificate (DRAT etc.) exists for the 1.1M negative searches.
- **(b)** Existence for n ≥ 40, and the published exclusions at 16 and 22, rest on Forbes–Rutherford Thm 5.2. I could not open the paper (no network).
- **(c)** It is computer-assisted with no formalisation, as stated.

The claim is "spectrum = {10} ∪ {n ≥ 34}" restricted to this construction. I'd accept it as a computer-assisted theorem, with (a) disclosed.

## Issue table

| # | Severity | Issue | Assessment |
|---|---|---|---|
| 1 | Gap (trust) | Negative verdicts for 1,145,661 graphs come from one run of exact/ix/sve. There is a second-variant replay on 23,000 inputs (2%), and the variants share the matrix test and `lower.hpp`. No independent certificate exists per graph. | I re-derived the integer Gram invariant proof (W ↦ W + zzᵀ − PI, the Cauchy–Schwarz constant 7·32768 < 2¹⁸, floor-rounded slack updates, the zero-vector fallback) and read the implementation. No soundness bug found. My own SAT solver (sharing no code) agrees on every sampled graph. A full independent replay remains outstanding. |
| 2 | Gap (external) | n ≥ 40 existence and the original exclusions at 16/22 cite arXiv:2409.10159 Thm 5.2. | Not verified (no network). The 16/22 exclusions are re-proved directly in proof.md, and I checked those by hand. |
| 3 | Minor | The "two independent labelled counts" (mass.cpp orbit sum, tally.cpp direct count) were written by the same agent with the same predicate in mind. | I closed this myself: my orbit sum (pynauty `autgrp` + trace cycle counts, separate code) reproduces both totals exactly. tally.cpp's grouping/multiplicity argument is checked below. |
| 4 | Minor | Meringer/OEIS totals (656,783,890 connected cubic girth ≥ 5 on 28) cannot be compared directly, because the census is the post-filter class. | Not a defect. Girth ≥ 7 count 21 = A014375(28). The coverage argument doesn't need external counts. |
| 5 | Info | SAT is far slower than their solver (~90 s per girth-5 graph, ~11 min per girth-6). | That limited my sample size. It is not a defect in their work. |
| 6 | Info | Their D(S) counting inequality is valid even for fractional covers, as they claim. | Checked. |

## 1. Pruning rules (all re-derived)

D(S) = h − rk + b = Σ_C (|S∩C|−1)(|S∩C|−2)/2 ≥ 0. The identity holds because the C(x,2) terms sum to h, the x terms sum to rk, and there are b blocks. The internal square-edge count is e + Σ_v C(d_S(v),2): with girth ≥ 5, a distance-2 pair has a unique midpoint, and adjacent pairs have no common neighbour. At 28, (r,b) = (6,42).

- **Two cycles with union T, |T| = k ≤ 9.** They must intersect, since each has ≥ 5 vertices. A shared single vertex would have degree 4, so the union is connected with min degree 2 and k+q edges (q ≥ 1). With max degree 3 there are 2q vertices of degree 3, so the square count is ≥ 2k+5q, and D ≤ C(k,2) − 8k + 42 − 5(q−1) − 5. That gives D ≤ 2, 1, 1 for k = 7, 8, 9 (q = 1), and negative for q ≥ 2. For k ≤ 6 the case is impossible.
- **Chords** cost 5 (1 edge + 2 + 2). Adding an outside vertex with t attachments changes D by ≤ k − 6 − 3t. With t ≥ 2 the C(t,2) term is already charged to D(T), so it is fatal for k ≤ 9.
- **k = 7:** two successive single additions take D below 0. **k = 8:** D(T) = 1 is forced, and the unique exceptional block would have to contain all 6 outside neighbours. **k = 9:** D(T) = 1 exactly. If outside neighbours b ~ c, then both T+b and T+c are tight, so the exceptional block must contain b and c, but bc ∉ H. All valid.
- **Pairs of cycles of length ≤ 8 suffice.** In a theta with path lengths a ≤ b ≤ c and a+b+c−1 = k ≤ 9, the two shortest cycles have length ≤ 8. So gen/tally/mass, which test only cycles ≤ 8, apply exactly the theta-on-≤9 condition.
- **Partial-graph test in `check()`.** deg-sum(T) = 20 + |N(T)\T| requires 10 induced edges and distinct attachments. Both quantities only increase as edges are added, so pruning early is sound. The independence test is monotone too.
- **Generator symmetry.** Unused labels are interchangeable, so only `fresh` is tried. Among degree-1 vertices with a common neighbour, the swap argument holds: x cannot take both twins (that would make a 4-cycle), so the smallest twin suffices and the row-order constraint is preserved. The girth test (target at distance ≥ g−1) and the abort when no used vertex is open (connectedness) are valid. The `reach` masks over-approximate beyond radius g−1, which is safe.
- **Shortest-cycle labelling.** Outside neighbours of a shortest g-cycle are distinct, since a repeat would give a cycle of length ≤ ⌊g/2⌋+2 < g.
- **Connectedness via B = MMᵀ = 8I + J − A − A² ⪰ 0.** A zero-sum vector that is constant on components gives eigenvalue 8 − 3 − 9 = −4, a contradiction. Valid.

## 2. Generator completeness

- **Independent orbit sum (`orbit.py`, my code).** For each stored type: |Aut| from pynauty; c_5 = tr A⁵/10; c_6 = (tr A⁶ − 28·87)/12, where 87 tree-like closed 6-walks per vertex was calibrated on a girth-7 graph. The sum is Σ 2g·c·(28−2g)!/|Aut|.
  - g = 5: **78804289006192189440000** (825,840 types, 825,840 distinct canonical certificates)
  - g = 6: **519508123445735424000** (319,821 types, 319,821 distinct certificates)
  - Both equal tally.cpp's direct counts (`tally5.log`, `tally6.log`) exactly.
  - (A first g=6 run overflowed numpy int64. That bug was mine, it is fixed, and the log is `orbit_first.log`/`orbit6.log`.)
- **tally.cpp logic read.**
  - The fresh-label multiplicities C(z,2)/z are correct: unused labels are interchangeable.
  - Twin groups are always consecutive label pairs {b, b+1} hanging off a just-finished vertex, so multiplying by |group| respects the increasing-row constraint.
  - Old-then-fresh ordering counts each labelled graph once.
  - `join` enumerates every new cycle of length ≤ 8.
- **Since the direct count enumerates all labelled graphs meeting the necessary conditions**, the equality means the census misses nothing in that class (stored types are verified distinct and satisfy the predicate).
- **Independent random test (`walk.py`).** I ran a 1,550,700-proposal switch walk on connected cubic girth ≥ 5 graphs (75% restricted to the filtered class, 25% free). I coded my own filter from the theorem, not from their code. It visited **58,516 distinct girth-5 and 29,815 distinct girth-6 filter-passing graphs and 1 girth-7 graph. 0 were missing from the census** (`walk.log`). Self-check: 600 random census graphs all pass my filter with the correct girth.
- **Index.** I re-derived the full interval partition from the census files (`index_check.py`): 115 files, 5730 intervals, 1,145,661 graphs. Every FNV checksum matches, the node total is 48,775,518,882, and no index line is missing or left over.
- **Girth ≥ 7.** 21 types (`base/cert/g7.txt`) matches A014375(28) = 21.
- **External counts.** Meringer/A014372 (656,783,890) covers all girth ≥ 5 before filtering, so it is not directly comparable. That is expected.

## 3. Independent exact cover (`cover_sat.py`)

My own encoding: enumerate the K₄'s of H = complement of G², put an exactly-one (ladder) constraint on each of the 252 H-edges, add redundant degree-6 constraints per vertex, and solve with CaDiCaL 1.5.3 (pysat).

**Positive control (`control34.py`).** On the order-34 witness graph, with 50 or 40 of the 68 known blocks fixed by assumption, the solver finds a full decomposition, verified pairwise.

**Random sample** (seeded, uniform over files): 59 girth-5 graphs (seeds 11, 13) and 5 girth-6 graphs (seed 12), 64 in total. **All UNSAT.** Median solve time was 97 s (girth 5) and 668 s (girth 6). Each graph had about 1,050 to 1,160 candidate K4s. The workers were stopped at the time budget, and the per-graph records are in sat_*.jsonl.

All sampled graphs are UNSAT, which matches the pipeline's negative records for those intervals (each lies in an `OK` interval of `index.txt`). FOUND = 0.

**Replication of their solver (`exact_replay.log`).** I rebuilt `exact.cpp` with their flags and reran 3 intervals (g5-0007 [4200,4400), g6-0002 [1800,2000), g5-0013 [6000,6200)). The checksum, node count (10751360 / 10721826 / 9907459) and OK verdict reproduce `index.txt` exactly. The binary was then deleted.

## 4. Small cases and 34
- **n = 10:** the Petersen graph (Kneser K(5,2)) has square = K₁₀. Correct.
- **n = 16** (r,b) = (2,8): a 5- or 6-cycle forces D < 0. Girth ≥ 7 needs ≥ 22 vertices. Correct.
- **n = 22** (r,b) = (4,22): the 5-cycle and 6-cycle arguments are correct, including the 6-cycle double-attachment case (D(T) ≤ 0 then −4). For girth ≥ 7: J = I + A + (A²−3I) + (A³−5A), giving x³+x²−4x−2 (irreducible) with multiplicity 7, and trace −4 ≠ 0. Correct.
- **n = 34 (`check34.py`).** The certificate is cubic with girth 5. The 68 blocks exactly decompose H, and the closed neighbourhoods plus blocks cover every pair (51 pairs twice = the edges, which is the regular-graph-design structure, and 510 once).
- **n ≥ 40:** UNVERIFIED (Forbes–Rutherford Thm 5.2, not accessed).

## Verified vs unverified

**Verified (me):**
- Every pruning lemma.
- Generator and tally symmetry arguments (by reading).
- Exact equality of my independent orbit sums with their direct counts at g = 5 and g = 6.
- Pairwise non-isomorphism of the whole census.
- No missing types in a 1.55M-step walk.
- Index coverage and checksums for all 5730 intervals.
- UNSAT for every sampled graph with independent SAT, plus a working positive control.
- The 34 certificate.
- The 10/16/22 arguments.
- The soundness derivation of the integer Gram filter.

**Unverified:**
- Negative cover results for the ~1.1M graphs I did not sample. They rest on the single C++ run (plus a 2% variant replay). I did not rerun gen/tally (their logs claim byte-for-byte regeneration), though the orbit-sum match makes this moot for coverage.
- Forbes–Rutherford Thm 5.2 (n ≥ 40, and the scope of "the construction").
- Priority.

Files: `cover_sat.py`, `control34.py`, `check34.py`, `walk.py` + `walk.log`, `orbit.py` + `orbit*.log`, `index_check.py`, `sat_*.jsonl`. The venv was deleted after the run.
