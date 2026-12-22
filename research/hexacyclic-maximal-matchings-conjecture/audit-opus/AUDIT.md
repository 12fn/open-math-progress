# Hostile referee audit: Conjecture 3.1 (Chen–Huang–Lei, MATCH 97 (2027) 621–638) at h = 5

**Verdict: SOUND** for the refutation. **SOUND WITH GAPS** for the corrected all-length theorem.
The only gap is that Section 7 is unchecked. Sections 3–6 check out independently.

Auditor: Opus (independent re-derivation; no code imported from `../check` or `../search`).
Date: 2026-12-21. All runs were capped at MemoryMax=4G and pinned to 2 cores.

## 1. Definitions: is the construction the paper's?

I read the paper text myself (`sources/chen.pdf`, SHA-256 matches README.md; read from a local text extract, not included), pp. 624–625:

* A hexacyclic system is a cyclic sequence of hexagons C6^(1..h). Each hexagon shares exactly one
  edge with each of its two neighbours, and no vertex lies in more than two hexagons. Cylindrical
  embeddings are explicitly allowed: "embedded either in a planar hexagonal lattice or on a
  cylindrical lattice".
* Shared edges are u_i v_i. The u_i are on the top perimeter and the v_i on the bottom.
* Hexagon i is typed by **graph distances**:
  * α: d(u_{i-1},u_i) = d(v_{i-1},v_i) = 2
  * β: distances 1 and 3
  * γ: distances 3 and 1
* The helical F_{ββ…β} is named as "valid for arbitrary h". The isomorphism β↔γ is stated.
  Theorem 2.3 uses 4h vertices.

The proof's construction (rungs u_i v_i, a top path of length t and a bottom path of length 4−t
between consecutive rungs, with (t, 4−t) = (2,2), (1,3), (3,1) for α, β, γ) is exactly this
definition. Two disjoint edges of a 6-cycle leave complementary paths of lengths summing to 4, so
there is no other reading of α/β/γ that is consistent with the paper.

**The "different reading" objection is closed for a stronger reason.** I transcribed the paper's
own 9×9 matrices A(x), B(x), C(x) (p. 627) by hand. The transcription reproduces **all five**
published example polynomials (Examples 2.1 and 2.2, h = 12) coefficient for coefficient. Under the
paper's **own Theorem 2.2**, tr(B³C²) = 813 < 826 = tr(B⁵). So the conjecture is refuted by the
authors' own formula, whatever geometry one attaches to the letters. Because of the β↔γ symmetry,
swapping the matrix labels B and C would not change this.

Note for the record: β⁵ has a 5-cycle top perimeter, so it is not a planar-lattice coronoid. The
conjecture itself nominates F_{β^h} as the minimiser for every h ≥ 5, so the class must include
cylinder-embedded helices. The proof's statement that it makes no claim for lattice coronoids is
correct and appropriately scoped.

## 2. Independent construction and enumeration (`audit.py`)

* **Constructor.** I wrote `build(word)` from the paper's wording alone.
* **Structure checks.** These were run for β⁵, βββγγ, α⁵ and **every word of length 5 and 6**:
  * |V| = 4h and |E| = 5h (20 and 25 at h = 5)
  * each hexagon is an induced chordless 6-cycle
  * cyclically adjacent hexagons share exactly one edge and non-adjacent ones share none
  * no vertex lies in more than two hexagons
  * the hexagons cover all edges
  * the **graph** distances d(u_{i-1},u_i) and d(v_{i-1},v_i) equal the letter's type
  * degrees are ten of 2 and ten of 3, and the cycle rank is 6
  * top/bottom perimeters: β⁵ is 5/15, βββγγ is 9/11
* **Three independent maximal-matching enumerators**, all with identical histograms:
  1. Recursive edge-order enumeration, which records a matching iff every edge meets a covered vertex.
  2. Vertex-branching enumeration (match the lowest undecided vertex, or declare it exposed with
     no exposed neighbour). This is a different algorithm.
  3. Brute force over **all** edge subsets of size 1–12 (about 16.7M subsets per graph).

  Every enumerated set was also certified with `networkx.is_maximal_matching`, and the paper's
  trace polynomial gave the same histogram.

| Word | 7 | 8 | 9 | 10 | Total |
|---|---:|---:|---:|---:|---:|
| βββγγ | 59 | 455 | 288 | 11 | **813** |
| β⁵ | 50 | 485 | 280 | 11 | **826** |

The difference at size 8 is −30, against +9 at size 7 and +8 at size 9. This matches the claim exactly.

**All 243 words at h = 5** (22 classes up to rotation, reversal and β↔γ):

| Class | Count |
|---|---:|
| βββγγ (unique minimum) | 813 |
| αββββ | 817 |
| ββββγ | 820 |
| ββγβγ | 821 |
| **β⁵ (5th of 22)** | **826** |
| α⁵ (unique maximum) | 1055 |
| α⁴β (second largest) | 953 |

The helix is not even close to minimal: four classes beat it. The brute-force graph count equalled
the paper's trace formula, as full polynomials, for all 243 + 729 words at h = 5 and 6. Values were
constant on symmetry classes, as asserted. At h = 6 the unique minimum is β⁶ = 3036, then βββγγγ =
3118, and the unique maximum is α⁶ = 4210.

## 3. Corrected theorem (Theorem 1: max α^h for h ≥ 5; min β^h for h ≥ 6; min orbit of β³γ² at h = 5)

* **8-state matrices** (Sec. 3). I rebuilt them from the stated H and T_t formula (`lemmas.py`).
  * Their trace equals the brute-force graph count for all words with h = 3, 4, 5.
  * It equals the paper's 9×9 trace for all words with h ≤ 10.
  * **Exact all-length proof** (`equiv.py`): a weighted-automaton equivalence check. The span of
    reachable (Y8, Y9) pairs has dimension 72, and tr Y8 − tr Y9 vanishes on it. So tr M8(w) equals
    the paper's Theorem 2.2 trace for **every nonempty word of every length**. The 8-state count
    therefore rests on the published Theorem 2.2 as well as on the proof's own bijection argument.
  * PAP = A and PBP = C were checked.
* **Local comparison table** (Sec. 4, rows 1–7). I recomputed every row by full flank expansion.
  Pair counts and minimum entry margins match exactly: 12, 34, 13, 447, 18, 44, 84. Rows 1–5 were
  also checked under β↔γ interchange, with the same margins.
* **Short lengths** h = 5…12. I took the exhaustive minimum and maximum over all necklace classes
  (h = 11 and 12 go beyond the proof's own range). α^h is the unique maximiser at every h, and β^h is
  the unique minimiser for every h from 6 to 12. The tabulated values match:
  3036/4210, 11677/16931, 44503/68105, 169285/273734 and 645840/1100103. At h = 11 and 12 the
  minima are 2459887 and 9374740.
* **Sec. 5 logic** (h ≥ 11). I checked it by hand:
  * Windows have at most 11 letters, so they fit without overlap. The strict trace decrease also
    holds with R = I.
  * For the maximum, AA, AB/BC and isolated angular letters are removed by rows 1–3.
  * The A-removal case analysis (AA → row 1, A?A → row 4, otherwise ++A++ → row 5 after swap) is
    exhaustive.
  * The B/D rewriting tr ∏ B P^{e_i ⊕ e_{i+1}} is a correct algebraic identity. Rows 6–7 drive any
    B/D word with a D down to B^h. Non-constant B/C words have at least 2 D's, so the decrease is
    strict.

  I found no hole.
* **Sec. 6 (second values).**
  * The four extra margins (24, 33, 306, 942) were reproduced.
  * The f-table minima (768, 7055544, 98341742893133) were reproduced.
  * f(B^p, B^q) for p + q < 9 has minimum −40, i.e. it is negative. This is consistent with the
    short-length runner-ups β³γ³ and β⁵γ³, and is why the proof only uses the table for h ≥ 11.
    It is not a flaw.
  * The second-smallest and second-largest values match up to h = 10, and the second-smallest also
    at h = 11 and 12.
* **Lean.**
  * Mechanical safety: `lean/Five.lean` and `lean/Tables.lean` both compile under Lean 4.33.1 with
    exit code 0. The axioms are only `propext`, `Classical.choice` and `Quot.sound` (Tables:
    `propext`). There are no `sorry`, `native_decide`, `implemented_by` or `extern` (grepped).
  * Mutation tests (`leanmut/`): changing 813 → 814 or 826 → 825 makes `decide` fail, and `sorryAx`
    then appears. The proof is genuinely checked and not vacuous.
  * Statement faithfulness: `Five.zeta` counts subsets of the edge set that are matchings and admit
    no extension, i.e. inclusion-maximal matchings. The Lean `block` for each letter builds the
    same top/bottom paths as my constructor (β: top edge i–j, bottom path of length 3; γ mirrored).
    The `refutation` theorem is stated over that construction.

## Verified (by me, independently)

1. The paper's definitions of α/β/γ match the construction. No alternative reading exists.
2. My transcription of the paper's matrices reproduces all five published polynomials.
3. F_{β⁵} and F_{βββγγ} are proper 5-hexagon rings (all structural checks in §2).
4. ζ = 826 and 813, with the size histograms. Three independent enumerators, networkx
   certification and the paper's own trace polynomial all agree.
5. Exhaustive h = 5: the unique minimiser is the βββγγ class, β⁵ is 5th of 22, and the unique
   maximiser is α⁵ (1055).
6. The graph count equals the paper's polynomial for all words with h = 5 and 6. The 8-state trace
   equals the paper's trace for all words of all lengths (exact proof).
7. All Sec. 4 and Sec. 6 finite margins, and the h = 5…10 extrema tables (extended to h = 12).
8. The Sec. 5 and Sec. 6 deductions (hand check).
9. Both Lean files compile with clean axioms, and the mutations are rejected.

## Unverified / caveats

* **Sec. 7.** The bounded-departure count and the uniform stability near x = 1 were read but not
  checked. The stability argument is plausible: finitely many strict polynomial inequalities plus
  unchanged support. It does not estimate the interval.
* **Sec. 3 bijection.** I did not formalise the written graph-to-trace bijection. I made it
  redundant instead: brute force agrees for h ≤ 6, and the exact equivalence with the published
  Theorem 2.2 covers all lengths. The all-length claim therefore inherits trust in the paper's
  Theorem 2.2 (and in the proof's own Sec. 3 argument). Neither is machine-checked.
* There is no end-to-end Lean proof for h ≥ 6, as README.md states honestly.
* Priority and novelty (PRIOR-WORK.md) were not re-audited because no network access was allowed.
  The paper is dated 2027 and the conjecture is fresh, so a prior refutation is unlikely, but a
  novelty re-audit is still needed before publication.
* The class is cylinder-embedded hexacyclic systems, as in the paper. Nothing is claimed for planar
  lattice coronoids. This is correctly stated in proof.md.

## Files

`audit.py`, `lemmas.py`, `lemmas_core.py`, `equiv.py`, `audit_log.txt`, `lemmas_log.txt`,
`audit_results.json`, `lean_log.txt`, `leanmut/`. The text extract of the source is not redistributed.
The venv has been deleted.
