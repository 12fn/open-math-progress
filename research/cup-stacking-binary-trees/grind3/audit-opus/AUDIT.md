# Adversarial audit of grind3/proof.md (Conjecture 30, all vertices, h >= 4)

**Verdict: SOUND** (as a computer-assisted proof, subject to the usual caveats: it is unrefereed, it
has no Lean formalization, and it relies on the Python checkers being correct). I found no fatal
error, no circularity and no uncovered (h, t). The issues below are all exposition-level or
checker-hardening items. None of them changes the mathematics or any certificate.

## What I checked

### Infinite argument (Sections 1–3, 6), line by line

* **Transport, collection on a path, splitting (lines 71–92).** Correct. In a Z play the intermediate path
  vertices start empty and so are never endpoints. That is why occupied path vertices in the real
  embedding (for example g sitting in the left child's tail) do no harm.
* **Packing lemma (lines 94–110).** Correct. After reservation each remaining demand is
  > 2P² − P(2P−1) > 0. Every cut deficit lies in [0, P−1], so each bin's error is below P, and P
  reserved packets of each size cover the swaps. I implemented the proof literally and tested it
  (`pack_lemma.py`, 20,000 random instances with shuffled, ascending and descending orders). It produced an
  exact partition every time.
* **Section 3.2, every tail length.**
  - For l < L, the auxiliary Z⁺(L−5, l+1, L+1) has its tail mapped *upwards* onto (g, old tail). The
    distances from tree to tail and from tail to tail are δ+1+i and |i−i'| in both hosts. The distances from the
    tail to the sink are not preserved, but Z⁺ means no tail vertex ever jumps to the sink. This is
    correct, and the text says so explicitly.
  - For l ≥ L, the collection indices N−L, a−L and N−a−L lie in their intervals, and their distances
    to a right leaf equal the packet sizes N, a and N−a. All sizes are at most w/2+1.
  - Deferring the sink jumps is legal because a departed source is empty and so can never be a
    destination again.
  - Splitting from height m to height L keeps every tail admissible: l' ≤ c−1+(m−L) = w−L−1.
  So every admissible l, including l = L−1, L, 3L−1, 3L, 3L+1 and c−1, is handled at every height
  m ≥ L(w). The deep-target regime m ≥ c−2 needs only 3m ≥ c, which is trivial there.
* **Choice of k and (2) (lines 214–228).** Correct. There are no rounding ties, because 2H/(2w−1)
  has an odd denominator. The bound |n₁−k/2| ≤ 3w/2 uses |δ| ≤ l < w.
* **6+9 / 7+8 adjustment (3.3).** R₁ = 15(n₁−b) + 8b + x with x ∈ [0, b] and b ≥ Q, so every residue mod Q is
  reachable. D₀ + D₁ = T − 15q is a multiple of Q, so D₀ is divisible too. The same q is used on both
  sides, so each unreserved group is used exactly once. Correct.
* **Packet-load correction (3.4).** Each group converted to weight P−j gives packets of size P−j−i
  at height i. Those sizes are exactly the cross-root distance 2L−i−j to every height-j receiver.
  The Section 2 hypotheses hold: f·0.37H/P ≥ 0.56·HP/w because w ≥ 8P² (f = 1/4) or w ≥ 25P² (f = 1/10),
  and every remaining demand is above 2P². Correct.
* **Induction on w (3.1).** No circularity. The resources at w are bands at weights P and P−1 and an export at
  v = 2L−4. All of these weights lie in [W, w) and only in the range w ≥ 2^46. Their levels satisfy
  L(P), L(P−1) ≤ L/2 and L(v) ≤ L−5. Below 2^46 only the fixed finite resources [F1]–[F3] are used.
* **Section 6.** Every (h, t) with h ≥ 4 is covered, and there is no circularity:
  - h ≤ 100 and t ≤ 54: [F4].
  - t = 0 and h > 100: a band from [F5] or the band theorem, plus T_{h−4} by induction.
  - 1 ≤ t ≤ 54 and h > 100: the G-claim. Its base is m = 100..104 from [F4]. The step m−4 → m uses [F5]
    at weights m+c−2d ∈ [102, W) and levels ≤ 100 ≤ m−d. Above W it uses Section 3.
  - t ≥ 55: the finite export result or Section 3, then l = 1 descent.
  The step "2c−2 < W ⇒ c ≤ 32768" is right. Sections 3 and 4 never use Section 6.

### Finite hypotheses vs. code

| Hypothesis | Code | Match? |
|---|---|---|
| [F1] | `Stock.primers`: donors (89,12,88,35) and (90,12,87,35) with min(h1,h2)·4 ≥ count; bank (199,13,−1) and (200,14,−1) with min·10 ≥ total | exact. Vectors are {8,29,30,21}, {7,30,30,20}, {4,15,30,29} and {18,39,53,45}; all masses equal Q |
| [F2] | `primers`: tails 0..L, heights 0..L−5, bank whole-tree entries or bank bands of widths 4 and 7 at levels 7..m | exact. Z⁺ holds because every bank whole-tree population ends at tree heights 0–3 and shaving preserves Z⁺ |
| [F3] | `verify_blocks` | exact |
| [F4] | `closure`: old `z_table` / `a_table` / `root_table` with mix-state levels removed (`orig['lev']` reset to `check_shave` levels), plus `export_run` for m = 95..104 and c = 2..55 | exact. `export_run` is literally G(m, c) with l ≤ min(6, c−1) |
| [F5] | `gaps` over 100 ≤ w < W with level ≤ 100 | exact |
| [F6] | the `found` loop, with M = 260 or 130 and both coverage requirements | exact |

I also read `v.check` (bank/wide populations, `tail` rows, cross-root operations, explicit expansion),
`Stock.row` (receiver counts, x, demands, upper-supply rounds, group counts) and `Stock.match` together
with `packing.verify`. They implement Section 4.3 faithfully. The mass and divisibility conditions are
asserted in `match`, and positivity of the final demands implies positivity at every intermediate step.

## My independent checks (all in this directory)

| Script | What it does | Result |
|---|---|---|
| `asym.py` | Re-derives all of Section 3 with exact integers for given (w, l): k, n_j, q, b, x, R_j, D_j, mass balance, path packets, demands > 2P², and packet counts ≥ n_j·P. It uses the real [F1] vectors at L = 45 and 100 and the 1/10 bound plus the recursive-resource conditions at L ≥ 32770. It imports no grind3 code | **Every** w ∈ [2^16, 2^20) with 13–16 tails each (15.7M instances: extremes 0, 1, 2, L−2..L+1, 3L−2..3L+1, c/2, c−2, c−1 and a random tail, plus the band). 105k sampled w ∈ [2^20, 2^46). 1,442 w ≥ 2^46 up to 2^20001, including the 8192/8193 switch in L. All pass (`asym_r1.log`) |
| `pack_lemma.py` | Literal implementation of the Section 2 proof | 20,000/20,000 exact |
| `coverage.py` | Brute force of A(h, t) for h ≤ 3 against the closure tables (no false entry, and T₂ is absent from the root table). It also reimplements the [F2], [F5] and [F6] loops, the chain of the finite export result up to W−c−1, and the Section 6 case split for 4 ≤ h < 2W+200 | pass |
| `replay_indep.py` | Captures the moves `replay.expand` generates from records and replays them with my own rule engine (heap distances, tail and sink placed explicitly, band confinement) | X(21,271): 4,194,304 moves. X(22,448): 8,388,608 moves (beyond the level-21 example in the repo). B(391,3,22): 7,844,180 moves. B(371,6,21): 4,150,304 moves. All legal; the X runs put every cup on the sink and the bands end at uniform weight (`replay_indep.log`) |
| `int_scan.py` | Scans all 2,688 JSON inputs (inherited and grind3) for float, NaN or Infinity tokens | none found |

I also reran `check.py` (PASS in 55 s, 376 MB) and `check.py --expand` (PASS in 2 min 28 s). The
logs are `check_run.log` and `check_expand_run.log`. The counts are identical to `finalcheck.log`.
The sum in `moves.log` is 83,885,542, and 221 = Σ_{h=4}^{20}(h+1), so both numbers in RESULT.md match.

## Issues

1. **Fixable (checker hardening), `../allv2/check.py` `load_all` and `check_shave` (lines ~79–123 and 224–230).**
   The inherited loader uses plain `json.load` and does not enforce integer types on
   k, u, L1 or the counts. A float step can pass `check_shave`; the parallel Astra audit has a concrete
   instance. In grind3 only the `.gz` reader (`verify.read`) rejects non-integers. As a result, proof.md
   line 285 ("All certificate checks use integers") is true of the data but not enforced by code for
   the inherited JSON. **Impact: none.** `int_scan.py` shows that no input contains a non-integer token.
2. **Fixable (checker hardening), `packing.py` `verify` (lines 49–62).** It does not assert integer
   counts, so it is "independent" only on integer input. Its input comes from `allocate`, which runs
   integer operations on inputs already checked to be integers, so there is no impact.
3. **Exposition, proof.md lines 146–150 and check.py `constants()`.** At L = 45, H ≥ 30w² is tight:
   equality would hold at w = 2^20, which lies outside the range. Also, `constants()` checks (1) only at the range endpoints
   and relies on the monotonicity argued in the text. The argument is valid, and `asym.py` confirms it
   exhaustively for w < 2^20. The proof should note the tightness.
4. **Exposition, proof.md line 38 vs. Section 3.** The export theorem is stated for m ≥ w/4, but the
   induction proves the stronger m ≥ L(w). That is fine, but line 551 ("since 3m ≥ c") and line 565 invoke
   the stated form, so the reader has to make the connection.
5. **Exposition, [F4] (line 503) and line 563.** G(m, c) is checked for 95 ≤ m ≤ 104, but only
   100 ≤ m ≤ 104 is used. The remark "since h−l ≥ 95" concerns A(h−l, t−l), not [F4]. This is harmless
   but confusing.
6. **Exposition, Section 3.2 (lines 178–186).** The phrase "Their mutual distances are unchanged" would
   be clearer if it stated that the auxiliary tail is re-embedded *upwards* (onto g and the old tail)
   instead of along the auxiliary path toward the right leaf. Only the tree–tail and tail–tail
   distances are preserved, and Z⁺ is exactly what makes that enough.

## Residual trust (not defects)

The proof is unrefereed and has no Lean formalization. The finite part trusts the inherited allv2 rule
code (`check_shave`, `z_table`, `a_table`, `root_table`), which I read and found sound, plus Python's
exact integers. The leaf and target replays (T₄–T₂₀, T₁₅/T₁₆ leaf files) and my own level-21/22 replays are
cross-checks, not the proof.
