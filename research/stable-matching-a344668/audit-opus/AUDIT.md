# Adversarial audit: A344668(5) = 301374213542975416320

**Verdict: SOUND.** I tried to break it and couldn't. The number reproduces exactly from code I wrote independently. A Monte Carlo test that does not use their uniqueness lemma agrees with the claimed probability (z = -1.38 on 4e9 samples). I found no mathematical error in the parts I checked. The remaining issues are disclosure and scope notes, and none of them affects the result.

## What I did (all code in this folder, none of theirs imported or copied)

| Script | Method | Uses their lemma? | Result |
|---|---|---|---|
| `brute.c full` (n=1..3) | Every profile and every one of the n! matchings tested for stability directly. Also asserts that the GS outputs are stable and that "M-opt == W-opt" is equivalent to "#stable == 1". | No | 1, 14, 34080. Full distribution at n=3: 34080 / 11484 / 1092 for 1/2/3 stable matchings. |
| `brute.c fixed` (n=1..4) | Fix the identity matching. Enumerate men's lists × women's lists with the identity stable (6,819,234,048 at n=4). Unique iff man-proposing GS and woman-proposing GS both return the identity. | No | F_4 = 2744469216, a(4) = 65867261184. The n=1..3 results match the `full` mode, which confirms the ×n! reduction. |
| `lemmacheck.c` | For random profiles: (pointer graphs at the man-optimal matching both acyclic) vs (M-opt == W-opt) vs (brute count of 120 matchings == 1). | Tests it | 0 disagreements in 2e6 samples at n=5 and 2e6 at n=4. |
| `exact.c` | proof Lemma §2 plus formula (5)-style factorisation over (a, b) above-partner masks. Differences from their code: acyclic choice counts by the directed matrix-forest theorem (Bareiss determinant, brute-checked for n≤4), and the disjoint pair sum by direct submask enumeration (3^20 terms) instead of a zeta transform. Exact 128-bit integers, divisibility asserted. | Yes | n=1..5: 1, 14, 34080, 65867261184, **301374213542975416320** (F_5 = 2511451779524795136). Exact match. |
| `mc.c` + `mcstats.py` | Uniform random profiles (xoshiro256**). Unique iff the GS man-optimal and woman-optimal matchings coincide. | No | n=5: p̂ = 0.48672525, se 7.9e-6, 99.9% CI [0.48669925, 0.48675125]. The claimed 0.48673618 is inside it, z = -1.38. n=4 control: p̂ = 0.59839312 vs exact 0.59838359, z = +0.39. |

I also ran their `check.py` read-only. It printed ACCEPT with the claimed rows (`their_check.out`). I did not re-run Lean or `mutate.py`.

Arithmetic: 120 × 2511451779524795136 = 301374213542975416320, and 301374213542975416320 / 120^10 reduces to 3270119504589577/6718464000000000 ≈ 0.4867361803. Both verified.

## Line-by-line checks on proof.md

* **§1 symmetry (a(n) = n!·F_n).** Correct. Relabelling the women by p maps "p uniquely stable" bijectively onto "I uniquely stable". The n! events are disjoint because each one says the stable matching is unique, and their union is exactly the uniquely-stable profiles. This is confirmed empirically: for n ≤ 3, the fixed-identity count × n! equals the full exhaustive count.
* **§2 lemma.** Correct. This is the classical exposed-rotation characterisation (Gusfield–Irving). Forward direction: rotating a men's cycle keeps the matching stable. The case analysis is complete, and the women on the cycle are exactly the cycle's labels, so the original partner cannot block. Converse: L ⊆ J ⊆ p(L) with equal cardinalities is valid. The pointer of a man in L stays inside L, and the case where L is empty is handled by swapping sides. The lemma was also verified per profile at n=5 (above).
* **§3 identity (1).** Correct. The cycles in a functional graph are disjoint, so the admissible p correspond to subsets of the cycle set, and Σ(-1)^{|S|} = [c = 0]. The sign e(p) = sgn(p)(-1)^{|D_p|} is correct.
* **§4 identities (2)–(4).** I did not re-derive the local acceptance indicator or the closed form (4) symbolically. The derivation reads as plausible and the case on both endpoints active is addressed. The decisive point is that their signed inclusion–exclusion total equals my lemma-free and lemma-based counts at n ≤ 4, and my lemma-based exact count at n = 5. An error in (2)–(4) would have to cancel exactly in every one of those cases, which is not credible.
* **§5 subtotals.** Weighted sum checked: Σ (count × subtotal) over the 7 cycle types equals F_5. The class multiplicities 1, 10, 20, 30, 15, 20, 24 sum to 120 and are correct.
* **§6 packing bound.** 3^20 · 25^5 · 120^10 ≈ 3.4e9 · 9.8e6 · 6.2e20 ≈ 2.1e37 < 2^127 ≈ 1.7e38. Correct.
* **§7 / formula (5).** Correct. Within each list the orders above and below the partner are independent and uniform given the masks. This is the same factorisation I used in `exact.c`.

## Issues found

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md "Two computations reach the same result" | Minor (disclosure) | Both of their computations, the checker, and my `exact.c` all rest on the §2 lemma. Their only lemma-free evidence is n ≤ 4 agreement with OEIS. RESULT.md says this honestly ("share the mathematical uniqueness criterion"). This audit closes the gap with a lemma-free 4e9-sample GS Monte Carlo and a per-profile lemma test at n=5. |
| 2 | RESULT.md "Evidence and trust" / lean/faithfulness.md | Minor (scope) | There is no end-to-end Lean theorem `census 5 = 301374213542975416320`. Lean covers the general signed formula and, separately, the packed arithmetic. The bridge between them (§§4–6) is on paper. This is disclosed correctly. A reader skimming "partial formal verification" should not read it as a formal proof. |
| 3 | proof.md §4 | Minor (presentation) | Formula (4) is justified in one dense paragraph, and the integrality claim depends on "each person equally often last". The argument is correct as far as I can tell, but it is hard to referee without the checker's brute-force cross-check, which `check.py` does supply. |
| 4 | RESULT.md citations (arXiv:2201.00645 p.17 quote, Drgas-Burchardt p.50, JIS version, OEIS status) | Unverified (no network) | I could not check the quotes or that OEIS still stops at n=4. The priority disclaimer ("I make no claim of priority", citation search incomplete) is appropriately hedged. |
| 5 | My Monte Carlo | Note | It uses multiply-shift index sampling, with a bias of about 120/2^64 per draw, which is negligible. The CI has half-width ≈ 2.6e-5. It would detect an error in the count of more than about 0.005% (≈ 1.6e16 profiles). The exact agreement in `exact.c` is the sharper check. |

## Does RESULT.md claim exactly what is proved?

Yes. The headline numbers, the per-matching count and the reduced probability are all reproduced exactly. RESULT.md claims high confidence for a computer-assisted proof with partial formal verification, says the two computations share the criterion, and discloses the Lean gap. All of that matches what was actually done. No overclaim found.

## Reproduce

`bash run.sh` (≤ 4 cores, about 10 minutes, under 100 MB RAM). Outputs: `exact5.out`, `mc*.out`, `mcstats.out`, `lemmacheck.out`, `their_check.out`.
