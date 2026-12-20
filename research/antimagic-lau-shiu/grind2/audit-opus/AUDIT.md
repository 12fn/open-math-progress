# Referee audit of grind2 (Lau–Shiu Conj. 4.1, G = a(bP_2 ∨ O_m))

Auditor: Opus (adversarial referee), 19 Dec 2026. Scope: `RESULT.md` and `proof.md` read in full.
Sections 1, 2 (structure), 3 (key counting steps), 4.1, 10 (two-type lemma), 12 and 13 (b=1 bound)
checked by hand. All computation used my own code in this folder. The folder's generators (`label.py`,
`large.cpp`) were used only as *sources* of labellings, and every labelling was checked by my checkers
(`mycheck.py`, `mystream.cpp`, `readstream.py`), which share no code with `check.py`, `test.py` or
`streamcheck.cpp`. I did not consult `audit-astra/`.

## Verdict: **SOUND WITH GAPS**

Every impossibility (lower-bound) argument is correct. I checked each line and the algebra exactly over a grid.
That covers the four-value region, the divisibility obstruction and the headline counterexample
χ_la(2(3P_2 ∨ O_7)) = 4. Every explicit labelling I checked (over 10,000 instances) is a valid local
antimagic labelling with exactly the claimed number of sums. I found **no error and no overclaim
that changes a stated result**. The "gaps" are about verification depth, not known defects. The
unbounded-parameter constructions (Section 4 for b ≥ 900, and the enlargement-in-a arguments of Sections 6, 7, 9 and 12)
are long quantitative paper proofs. I spot-checked them and confirmed them on explicit instances, but I did not referee
them line by line in the time available. Anything claimed "for all a" or "for all b ≥ 900" therefore currently rests on
the folder's own proof text, plus my instance checks.

## 1. Definition check

`proof.md` §0 uses the standard definition: a bijection f: E → {1,…,|E|} on the whole disjoint union, with
w(v) = Σ f(e) over incident edges, w(u) ≠ w(v) on every edge, and χ_la = min #{w-values}. This matches
Arumugam et al. and Lau–Shiu (the labels run over the whole union, not per component). q = ab(2m+1) is correct
(b + 2bm edges per copy). χ_la ≥ 3 follows from the triangle u_i v_i x_j. My checker enforces the bijection onto 1..q,
the degrees (2b at x, m+1 at endpoints), properness on all three edge kinds, and the exact colour count.

## 2. Lower bounds (Section 1): line-by-line check

| Step | Status |
|---|---|
| Type lemma: all x_j in a copy share a colour t, and each matching edge carries the other two colours | ✓ (two x's both see the 2-coloured edge u_1v_1) |
| 2b·p_t = bT − (b+m)t, so the copy label sum is (bT+(m−b)t)/2 | ✓ |
| Average copy sum b(2m+1)(q+1)/2 is a strict half-integer (a even ⇒ q even; b, 2m+1 odd) ⇒ ≥ 2 types; m=b impossible | ✓ |
| Odd m: b+m even ⇒ bT even ⇒ T even; (m−b)Σt_i = ab((2m+1)(q+1)−T), and the bracket is odd ⇒ 2^{v2(m−b)} ∣ a | ✓ (also confirmed numerically on 225 real 3-colour witnesses, `identities.py`) |
| Even m: all types ≡ T (mod 2) | ✓ |
| X = b(q+1) − (b/m)(p − (q+1)/2), with t_i − X = −c(p_i − p) and c = 2b/(b+m) ⇒ L ≥ X − c(q−p), H ≤ X + c(p−1) | ✓ |
| Endpoint selection: each copy has an endpoint colour equal to another copy's type; the N selected vertices have disjoint incident-edge sets, so Y_- ≤ Y ≤ Y_+ and L ≤ Y ≤ H | ✓ (Y_± are the means of the N(m+1) smallest/largest labels) |
| m < b: L ≥ b(q+1) − b(q−1)/(2m) > 3(m+1)q/4 > Y_+ | ✓ (uses b ≥ m+1; Y_+/(m+1) = N(3m+1)/2 + 1/2 identity checked) |
| m > b: L ≥ X(p_+) − c(N−1)/2 − dq and H ≤ X(p_-) + c(N−1)/2 + dq | ✓ (valid but lossy relaxations; derivation is terse but correct) |
| Margin formulas X(p_+)−Y_+ and Y_-−X(p_-) | ✓ (exact rational identity over a≤12, b≤39, m<5b) |
| 4b−3m ≥ 5 ⇒ d < 1/7 ⇒ L > Y_+ ; m ≥ 4b ⇒ c ≤ 2/5, d ≤ 3/20 ⇒ H < Y_- | ✓ (monotonicity of x(1−x)/(1+x) correct on both ranges) |
| a=2, m=4b−1: the exchanged type gives Y = X ≤ X(p_-) < Y_- (margin = b) | ✓ |

**Counterexample (2,3,7).** q = 90 and v2(m−b) = 2 > v2(a) = 1. Concretely, 4(t_1+t_2) = 6(1365−T), i.e. 2(t_1+t_2) = 3(1365−T), so T would be
odd, while 3T = 2·(copy matching sum) + 10t forces T even. The argument is airtight. RESULT's companion claims
χ_la(2(3P_2∨O_6)) = χ_la(2(3P_2∨O_8)) = 3 are confirmed by explicit witnesses, which I checked.

Section 10's side lemma (three types force m = 2b−1 in the odd range) and Section 13's bound a ≤ C(k,2)·C(m+k−3,k−3)
for b = 1 were also checked: ✓. Section 12's affine types satisfy the Section-1 aggregate identity identically in h
(hand check): ✓.

## 3. Computational verification (own code)

| Check | Script / log | Result |
|---|---|---|
| Classifier `label.result` vs my own candidate predicate, all a ≤ 32, b ≤ 25 and b=3, a ≤ 128, m ≤ 4b+3 | `drive.py classify` | 0 mismatches; no "open" in the claimed resolved grids |
| **Every** candidate in a ≤ 32, b ≤ 25: 3-colour witness | `drive.py witness 32 25` → `logs/w3_32_25.log` | 6128 / 6128 valid, exactly 3 sums |
| b = 3, all a ≤ 128, all candidate m | `logs/w3_128_3.log` | 432 / 432 valid |
| Four-colour construction, a ≤ 12, b ≤ 13, all m ≤ 4b+1 | `logs/w4_12_13.log` | 1152 / 1152 valid, exactly 4 sums |
| Four-colour construction at a up to 320 (all a mod 32 residues used by the permutation lemma), b ∈ {3,5,9} | `drive3.py` | 1320 / 1320 valid |
| Random wide sample: four-colour (b up to 41), even-m Section 3 (b=31..41, incl. lower boundary 3m ≥ 4b−4 and m=4b−2), m=4b−1 rows | `drive2.py` → `logs/w_sample.log` | 197 / 197 valid |
| Unbounded-a families: a ∈ [34,160], b ≤ 25, lower/upper ends of the odd candidate range and m = 4b−1 | `drive4.py` → `logs/w_large_a.log` | 757 / 757 valid; the 42 "open" cases all fail the stated rule table, as they should |
| Odd interior, b ≤ 25: classification for all a ≤ 2000 (147,371 triples), witnesses at a up to 1024 | `drive5.py` → `logs/w_huge_a.log` | all classified 3; 12 / 12 witnesses valid |
| Upper-boundary rule table in RESULT.md vs classifier, a ≤ 1000 | `rules.py` | 0 discrepancies |
| Section 4 (b ≥ 900) streams from `large.cpp`: (2,901,1203), (4,901,1203), (16,903,1207), (2,905,1499), (6,901,3603), (8,901,3603), (4,2901,11603) [q = 2.7·10^8] | `readstream.py`, `mystream.cpp` | all bijective, proper, exactly 3 sums. The checker was mutation-tested (a swap gives 7 sums; a duplicate is rejected) |
| Subset-sum coverage claims of §3 ({3..13} covers [7,41]; extension to 3..2m−1) | inline | ✓ |
| SAT model (own CNF: one-hot labels, own binary adders/comparators in `enc.py`, unit-tested) | `sat3.py`, `modelcheck.py` | Model accepts known witnesses for (2,3,4), (2,3,5), (4,3,5) and rejects corrupted ones |
| SAT: (2,3,2) has no 3-colouring | `sat3.py 2 3 2` | **UNSAT** (347 s), agrees with Section 1 (m < b) |
| SAT: (2,3,3) (m = b), (4,3,2), (2,3,4) | `logs/sat_*.log` | see the addendum at the end |

The SAT reduction is sound: a 3-colouring forces each copy to use all three colours, with x's of the type colour. Swapping u_i↔v_i
makes all u's in a copy share a colour. Copies are permuted so that only the multiset of type counts matters, and
symmetry breaking (matching labels increasing within a copy, the spokes of u_0 increasing in j, and copies of equal type ordered)
uses only graph automorphisms. A direct SAT refutation of (2,3,7) (q = 90) is out of reach in the time budget. That case
rests on the two-line parity proof above, which I regard as certain.

The folder's own `python3 test.py` also passes (44 s). I did not rely on it.

## 4. Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | proof.md §4 (all), RESULT rows "b ≥ 900", "b ≥ 2900" | **Gap (verification depth)** | A long quantitative construction with dozens of "by substitution" margins (0.40N, 0.007N, 0.135N intervals, etc.). I re-derived the §4.1 target algebra (b(U_i+V) − 2bp_i = m t_i; the integrality of V; the type mean; δ ≡ aX mod a), the column budget 6P = 27C+186 ≤ (m−1)/2 in all three ranges, and the interior swap-count bound. I did not check every margin in §§4.2–4.5. Seven explicit instances, including the a = 4 boundary at b = 2901, are correct. The claim for all b ≥ 900 rests on the paper proof plus `constantcheck.py`. |
| 2 | proof.md §§6, 7, 9, 12 (enlargement from template a to every multiple) | **Gap (verification depth)** | The "for every a" claims rely on a generic enlargement argument that I did not referee line by line. The evidence is strong: the generator implementing exactly this rule gives valid labellings at every a tested up to 1024, and the classification is consistent up to a = 2000. A written proof is still needed for unbounded a. |
| 3 | proof.md §8, §10 (relaxation exactness; exact coefficient formula) | Minor (unaudited side results) | Not refereed. They are not used by the classification, and RESULT presents them as "further conclusions", so they need their own check before any publication. (The §10 two-type lemma was checked.) |
| 4 | proof.md §2, permutation lemma, `runs(n)` | Cosmetic | The case is only reached when 32 ∣ a, so n = a/8 − 1 ≡ 3 (mod 4) always. The n = 4t+1 branch is never used, which is harmless but suggests stale text. |
| 5 | proof.md §1, "If 4b−3m ≥ 5, then m ≥ 9" | Cosmetic | The true bound is m ≥ 10 (b ≥ 9). The weaker statement still suffices (m ≥ 6 is what is needed). |
| 6 | proof.md §1, the L/H bounds via p_± | Cosmetic | "It follows that" hides a two-step relaxation (c ≥ b/m for the p-dependent part, and q−p ≤ q). It is correct but should be spelled out for a referee. |
| 7 | RESULT.md headline "The proposed equivalence with m > b is false" | Minor (attribution) | The equivalence is the guess R8 from the earlier `../REPORT.md`, not Lau–Shiu's Conjecture 4.1 (which asserts χ_la = 3 always and was already refuted at (2,3,2)). RESULT should say whose guess it is, so a reader does not think the paper's conjecture is being refuted a second time. |
| 8 | RESULT.md "Reproduction" | Minor | `large.cpp`/`streamcheck.cpp` require ~1 GB+ for the a = 4, b ≥ 2900 instances. It is worth stating, since that row is only checkable at q ≈ 2.7·10^8. |

I found no case where RESULT.md claims more than proof.md argues. The open-range description ("27 ≤ b < 900"
below 4b−1, and the a = 4 / a ≥ 6 boundary thresholds) is consistent with the classifier and with the proof's stated thresholds.
The example open triples (144,3,11) and (2,27,37) are candidates that the classifier reports as open.

## 5. Files

- `mycheck.py`: independent graph checker (JSON rows).
- `drive.py`, `drive2.py`, `drive3.py`, `drive4.py`, `drive5.py`, `rules.py`: witness sweeps and classification checks.
- `identities.py`: Section-1 identities on real witnesses, and exact margin checks.
- `enc.py`, `sat3.py`, `modelcheck.py`: SAT model (own encodings) and its validation.
- `readstream.py`, `mystream.cpp`: independent checkers for `large.cpp` binary streams (`large_bin` is compiled from `../large.cpp`).
- `logs/`: outputs.
- Note: the sweeps import the folder modules; run them with `python3 -B` to avoid writing `../__pycache__` (an auditor-created cache there was deleted).

## Addendum: SAT runs at close

- (2,3,2): **UNSAT** (no 3-colouring), which confirms §1 independently.
- (2,3,3) [m = b], (4,3,2) [m < b], (2,3,4) [candidate, positive control], (2,3,5), (2,3,6): stopped at the time
  budget (15–30 CPU-min each) with **no solver answer (UNKNOWN)**. No conclusion is drawn from them. The values in
  these cases rest on the §1 hand proof (verified above) and, for (2,3,4)–(2,3,6), on explicit witnesses that my
  checker verified.
