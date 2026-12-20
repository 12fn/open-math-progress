# Referee audit: Togni (arXiv:2610.25863v2) Conjecture 1 for k = 3, 4, 6

Auditor: adversarial referee (fresh agent), 2026-12-19. Target: `togni/` (REPORT.md, PROOFS.md,
cert/, lean/). Nothing in the target folder was modified. My code and outputs are in this folder.

## Verdict: SOUND WITH GAPS (gaps are about trust level and novelty, not correctness)

I found no mathematical error. All four certificates pass my own checker, the human arguments (Lemma 1,
Theorem B, Theorem A Steps 1-6) check line by line, the upper-bound labellings check, and my own CP-SAT runs
agree on every small case. The gaps: (1) the geometric/human parts of Theorems A and B are not formalised, and
the k = 4 and k = 6 certificate checks are by computer only (Lean only covers k = 3's finite part and m = 1);
(2) **the m = 1, k = 4 case is NOT new**: it is in the literature (Atta & Sinha Mahapatra 2015), and m = 1,
k = 3 (L(3,2,1) on paths) is classical, so REPORT §1's novelty line needs correcting; (3) the PROOFS.md fixes
after the internal review were never re-reviewed. I have now re-reviewed them and they are correct.

## (a) Faithfulness

Paper, Def. 1.1: ℓ : V → N^m, and for all (x, c_x) ≠ (y, c_y), |c_x − c_y| ≥ k + 1 − d(x, y). The span is max − min.
Conjecture 1 (p. 13, quoted exactly): "For any k, m ≥ 1, there exists an integer n0 such that for any n ≥ n0,
λ^m_k(P_n) = ⌈(k+1)²/2⌉ m − 1." There is no v3. The arXiv API returns v2 (6 Nov 2026) as the latest version.

- **Set versus tuple.** Read literally, "N^m" with the "(x,c_x) ≠ (y,c_y)" clause would allow a repeated label at one
  vertex. That would make λ^m_k = λ^1_k, which contradicts the paper's own Prop. 4.1/4.2. The abstract says "a set of
  m integer labels" and "distinct labels assigned to a vertex differ by at least k+1". PROOFS §0 uses sets of m
  distinct labels, which is the intended reading. This is fine.
- **Point-set reformulation (PROOFS §0).** It is correct: span ≤ sm−2 ⇔ (after a shift) labels in {0..sm−2}, i.e. H = sm−1
  rows. "No labelling with span sm−2" covers every smaller span. Equality needs the matching upper bound sm−1:
  k = 3 is Togni Prop. 4.4, and k = 4, 6 use the d = 5 and d = 7 labellings.
- **Quantifiers.** The conjecture is existential in n0 for each fixed (k, m). The results give explicit n0:
  k = 3: (16m+18)(96m+90) for all m ≥ 1. k = 4: 104m+223 for m ≥ 2 and 13 for m = 1. k = 6: 600m+2268 for m ≥ 2 and 25 for m = 1.
  The m = 1 split is needed because Theorem B requires sm − 1 ≥ 2c. It is covered (Lean). There are no gaps in m.
- **Upper bounds.** I re-derived the residue argument in general: labels at distance a differ by d·a + s·b. For k = 3,
  d = 3, s = 8 the minima of |3a + 8b| for a = 1, 2, 3 are 3, 2, 1, which equal k+1−a. For k = 4 and k = 6 my numbers
  match PROOFS §2. For a = 0, |s·b| ≥ s ≥ k+1. So all three upper bounds hold for every m and every n. Togni proved
  only k = 3 and said d = 5 "seems" to work for k = 4.

## (b) Human proofs, line by line

**Lemma 1.** Summing (1) for i = k..n−1 telescopes. The first k columns contribute at most k·wmax. Since
C_b = k(wmax − p/q) + Φ/q, the lemma is correct. It needs φ on *all* valid k-windows (any could occur), and I checked
that the state set equals the full set (below). Restricting P to rows 0..R−1 gives a valid window sequence, and the
top rows are handled by reflection. Both are correct.

**Theorem B (even k = 2r).** The discrete L1 balls of radius r are pairwise disjoint (two points at distance ≥ 2r+1),
each has s = 2r²+2r+1 cells, and they lie inside (n+2r)(H+2r). Bot = rows −r..c−1 and Top = rows H−c..H−1+r have R
rows each and are disjoint iff H ≥ 2c. Only points in rows ≤ c+r−1 = R−1 reach Bot, so the cells of Bot covered are
exactly Σ w_y. I recomputed the algebra:
n(H + 2r − 2ω) + 2r(H+2r) − 4rR + 2C_b. Then:
- k = 4: C_b = 179/2 and E = 52m+111. The contradiction holds for n > 2E = 104m+222.
- k = 6: C_b = 3059/8 and E = 150m + 566.75. The contradiction holds for n > 4E = 600m+2267.

Both match my checker's output exactly (m = 2: n ≥ 431, resp. n ≥ 3468). The weights equal the geometry
(13×6, 12, 9, 4, 1 and 25×13, 24, 21, 16, 9, 4, 1). **Correct.**

**Theorem A (k = 3).** I went through each step.
- Step 1. The open L1 diamonds of radius 2 are disjoint and have area 8. The box has area (n+3)(8m+2), so
  W = 2n+24m+6. ✓
- Step 2. The weights 8, 7, 4, 1 match my exact integration. C_b = 20. waste(Bot) ≥ n−8+S, and Top gives the same by
  reflection, so (3) S + waste(Mid) ≤ 24m+22. ✓
- Step 3. Diamond edges lie on x ± y ∈ Z, so every region bounded by grid lines has waste in (1/4)Z. The block regions
  are disjoint (gaps between blocks) and the slack indices are distinct, so there are at most 96m+88 bad blocks.
  With n ≥ L(96m+90), floor(n/L) − 1 ≥ 96m+89 blocks fit inside 0..n−1. Each block starts at a ≥ L ≥ 3, so the
  slacks are defined. ✓
- Step 4. The walk s_{a−1}..s_{a+L−1} (L+1 states, L tight edges) is indexed correctly. Two facts make the argument
  work: (i) at most 19 non-Lat states, and (ii) Lat visits are contiguous.
  - The Lean `tight_rank`, `tight_after` and `after_not_lat` (properties of states, not histories) give these.
  - My checker confirms them directly: the only states on tight cycles are the 4 Lat states, the tight edges inside
    Lat are exactly the 4-cycle, and no tight walk leaves Lat and returns.

  From these, i1 − i0 ≥ L−19, α ≤ i0+1 and β − α ≥ L−20. ✓ (This is the off-by-one the internal reviewer caught. The
  fix L = 16m+18 is right.)
- Step 5. The rectangle waste is 0, so U is open with measure 0, hence empty. The wedge/corner argument is valid: any
  half-plane through v bounded by a slope ±1 line contains the interior of the left or right wedge, and a centre at
  v ± (2,0) gives A or B, which are excluded. The induction ranges are correct: x+2 ∈ [α0+2, β0−2] ⊂ (a, a+L−1), and
  t ≤ 4m−3 is the last level ≤ H−3. ✓
- Step 6. Since β−α−16m+4 ≥ 2, the window contains 3 integers, so x1 exists. For each covered row:
  - Even rows 2..H−3 are at distance 1.
  - Odd rows 3..H−2 are at distance 2.
  - Row H−1 = (H−3)+2 is at distance 3.
  - Rows 0..3 come from Step 4.

  So the column is empty, which contradicts m ≥ 1. ✓

**Minor presentation issues (no effect on correctness).**
- "Step 4 [computer]" also silently relies on the tight graph being computed for the *same* weights and potential;
  they are, since K3Cert.lean hard-codes 8, 7, 4, 1. The geometric derivation of those weights is human (I re-derived
  them).
- Theorem B's statement says "n ≥ k". Corollaries B4 and B6 implicitly satisfy it.

## (c) Independent recomputation (my own code: `refcheck.py`, `small.py`)

`refcheck.py` recomputes the weights from geometry (ball cell counts; exact diamond-area integration for k = 3). It
enumerates **all** valid k-windows from scratch by DFS and requires equality with the certificate's state set. It
then checks inequality (1) on every valid (k+1)-window, recomputes Φ, wmax, C_b, ω and the thresholds, and for k = 3
runs the tight-graph analysis.

| cert | states = all valid k-windows | (k+1)-windows | violations | Φ | wmax | ω | thresholds |
|---|---|---|---|---|---|---|---|
| k2 | 17 = 17 | 48 | 0 | 8 | 6 | 2/3 > 1/2 | (consistency only) |
| k3 | 23 = 23 | 51 | 0 | 5 | 8 | 1 | tight facts confirmed |
| k4 | 1189 = 1189 | 4680 | 0 | 74 | 26 | 7/4 > 3/2 | n ≥ 104m+223 ✓ |
| k6 | 224509 = 224509 | 1118097 | 0 | 437 | 71 | 21/8 > 5/2 | n ≥ 600m+2268 ✓ |

(Outputs: `refcheck_small.out`, `refcheck_k6.out`. k6 took 48 s and 0.2 GB.)

`small.py upper` checks the labellings f(v_i) = {sj + (d·i mod s)} directly by pairwise check for n = 300 and
m = 1..6, with k = 3/d = 3, k = 4/d = 5 and k = 6/d = 7. All are radio and have span exactly sm−1 (`upper.out`).

`small.py sat k m n` is a CP-SAT model (1 worker) of "P_n has an (m,k)-labelling with labels in {0..sm−2}". An UNSAT
answer at n implies UNSAT for every n' ≥ n, by restricting to a subpath. Every SAT witness was re-verified by the
pairwise checker. Results (`sat.out`, `sat_scan.out`):

| (k,m) | last feasible n | first infeasible n | agrees with |
|---|---|---|---|
| (3,1) | 7 | 8 | Lean `radio3_lower` (n ≥ 8) |
| (3,2) | 11 | 12 | Theorem A |
| (3,3) | 15 | 16 | Theorem A |
| (3,4) | 19 | 20 | Theorem A |
| (4,1) | 12 | 13 | Lean `radio4_lower`; literature (below) |
| (4,2) | 12 | 13 | Corollary B4 |
| (6,1) | 24 | 25 | Lean `radio6_lower` |
| (3,5) n = 24 | – | UNKNOWN after 800 s (1 worker, loaded box) | inconclusive, not a counterexample |

(4,3) and (6,2) were queued but cancelled for time. The author's `strip` exact mode reports both infeasible; that
is unverified by me.

These finite cases are real proofs of the fixed-(k,m) lower bounds, via an independent, non-certified solver. The
true thresholds are tiny (for k = 3 the pattern is 4m+4 for m ≥ 2), far below the proven n0. That is consistent:
the proven n0 are crude upper bounds. There are no counterexamples or anomalies.

The Lean files were read but not rebuilt (no Lean builds allowed). The statements are faithful:
- `IsRadio k n f` is exactly Def. 1.1 with m = 1.
- `no_labeling_span` covers every shift a.
- The K3Cert `valid` is defined from L1 distance on bit-encoded rows.
- There is no sorry or native_decide.

The axioms outputs in `lean/*.out` list only propext and Quot.sound.

## (d) Literature and novelty

**Searched:**
- arXiv API:
  - "multi-label" AND radio
  - "radio labeling" AND path
  - Togni AND radio
  - "L(3,2,1)", "L(4,3,2,1)", "radio k-labeling", "k-radio" AND path, "radio k-number", Kchikech
  - cat:math.CO AND abs:radio, newest first: nothing after 2611.27184
  - id_list 2610.25863: no v3
- zbMATH Open API: ti:radio k-labeling path; Kchikech Khennoufa Togni; ti:multi-label radio; ti:L(3,2,1)-labeling path
- Web search
- Full texts read:
  - KKT 2007 (DMGT 27, conjecture in the concluding remarks)
  - Niranjan & Kola, Note Mat. 42 (2022)
  - Saha et al., Hacettepe JMS 49 (2020)
  - Dhanyashree & Meera, J. Appl. Math. Inform. 41 (2023)
- The Semantic Scholar citation lookup was rate-limited, so the citing works of 2610.25863 are unchecked there. arXiv
  shows no follow-up.

**Hits:**
1. **m = 1, k = 4 is known.** Atta & Sinha Mahapatra, "L(4,3,2,1)-labeling of simple graphs", AISC 339 (2015)
   511–518, as cited in Dhanyashree–Meera 2023, Thm 2.1, give the L(4,3,2,1) number of P_n as 13 (positive labels) for
   n ≥ 13, and 12 for 8 ≤ n ≤ 12. That is span 12 for n ≥ 13, exactly the Lean `radio4_lower` threshold and my CP-SAT.
   This is a conference paper and I did not read its proof, but the statement exists.
2. **m = 1, k = 3 is classical.** It is L(3,2,1)-labelling of paths: Clipperton–Gehrtz–Szaniszlo–Torkornoo 2006, and
   Chia–Kuo–Liao–Yang 2011, zbMATH 1247.05203.
3. **KKT conjecture status.** Niranjan & Kola (2022) state the KKT conjecture only "for k ≥ 5" (radio k-chromatic number
   of P_n, lim = Togni's formula). They prove only rc_k(P_∞) ≥ (k²+k+4)/2, which improves Das–Ghosh–Nandi–Sen,
   Discrete Math 340 (2017). Das–Lehtilä–Nandi–Sen–Supraja, IPL 182 (2023), treats powers of the infinite path
   (bounds only). So **m = 1 with k = 5 and k = 6** (Lean) appear open as of 2022–23 and are plausibly new. I found
   nothing after 2023 settling them.
4. **Multi-label (m ≥ 2).** No prior or concurrent work. 2610.25863 is the only "multi-label radio" paper on arXiv or
   zbMATH.

**Novelty corrections for REPORT.md §1.**
- Do NOT claim the m = 1, k = 4 KKT case as new; cite Atta–Sinha Mahapatra 2015.
- The m = 1, k = 3 case is classical.
- New, to the best of this search:
  - k = 3, all m ≥ 2. This is the open part of Togni's k = 3 case; Togni had only the upper bound.
  - k = 4 and k = 6, all m ≥ 2.
  - k = 4, all m, upper bound via d = 5 (proved).
  - m = 1, k = 5 and 6 (Lean).

Process note: REPORT §7 records resource breaches in the original run (36 GB RSS, 5 processes). These have no
bearing on correctness.

## (e) What is established, and at what trust level

| Statement | Trust |
|---|---|
| λ^m_k(P_n) ≤ sm−1 for k = 3, 4, 6, all m and n | human (3-line residue proof, re-derived by me) + direct check m ≤ 6 |
| m = 1: no span ≤ 6/11/16/23 labelling for n ≥ 8/13/18/25, k = 3/4/5/6 | **Lean** (kernel; not rebuilt by me) + my CP-SAT for k = 3, 4, 6 |
| k = 3 finite certificate facts (potential, Φ ≤ 5, tight-graph structure) | **Lean** + two author checkers + mine |
| k = 4, 6 certificates (inequality on all windows, completeness of state set) | computer: author's 2 checkers + reviewer's + mine (4 independent programs) |
| Theorem A: k = 3, all m ≥ 1, n ≥ (16m+18)(96m+90): λ^m_3(P_n) = 8m−1 | human geometry (Steps 1–3, 5, 6) + Lean/computer finite part. Re-reviewed by me: no error |
| Theorem B ⇒ k = 4 (m ≥ 2, n ≥ 104m+223) and k = 6 (m ≥ 2, n ≥ 600m+2268) lower bounds | human density argument + computer certificate. Re-reviewed by me: no error |
| **Conjecture 1 holds for k = 3, 4, 6 and every m ≥ 1** | human + computer (+ Lean for m = 1 and the k = 3 finite part). Not fully formal |

The gaps to close before a paper:
- Formalise or at least carefully write up the geometric parts (Theorem A Step 5 rigidity, Theorem B counting).
- Fix the novelty claims for m = 1, k = 3 and k = 4.
- State the n0 values as crude.
- Optionally, add the small exact thresholds (n0 = 4m+4 for k = 3, m = 2..4; n0 = 13 for (4,2)) as computational
  remarks.
