# Adversarial audit: maximum cyclic goodness of STS(21) is 6

**Verdict: SOUND**

Auditor: Opus (independent referee). Date: 2026-12-20. My code is in `stsaudit.py` (stdlib only), with
output in `stsaudit.out`, plus a SAT cross-check in `stssat.py` / `stssat.out`.

## 1. Definition

A sequencing (ordering) of the points of an STS(v) is *cyclically ℓ-good* when no ℓ cyclically
consecutive positions contain all three points of a block. This is the cyclic variant of the Stinson–Veitch
/ Kreher–Stinson–Veitch ℓ-good sequencing, as used by Erskine–Griggs in §4. proof.md and lean/faithfulness.md
use exactly this: windows are {s,…,s+ℓ−1} mod 21, and a block fails if it lies inside a window. The property
is monotone (ℓ-good implies (ℓ−1)-good), which proof.md notes.

Caveat (low): I had no network access, so I couldn't re-read the arXiv text verbatim. I checked the
definition against the standard one and against the quote in RESULT.md.

## 2. The 6-good witness

I developed the starters {0,1,10}, {0,2,6}, {0,3,8} and {0,7,14} mod 21, which gives 70 distinct blocks
(the short orbit of {0,7,14} has 7). Every one of the 210 pairs is covered exactly once, so it's a genuine
STS(21). In the natural order, the largest m for which every cyclic m-window is block-free is exactly
**6**: every window of 6 is clear and some window of 7 contains a block. **Verified.**

## 3. Nonexistence of a cyclically 7-good sequencing

The argument is not a search over STS(21). It's a one-line LP-duality (weighting) certificate, and it is
complete:

- WLOG relabel the points by their positions, so the ordering is the natural cyclic order. This is
  valid for every system and every ordering. No automorphism or isomorphism class is assumed.
- Weight each pair by its circular distance d: w = (−8,−7,−5,−3,−1,1,8,6,4,4) for d = 1..10. Each
  distance class has exactly 21 pairs (21 is odd, so there are no diameter pairs). The total is 21·(−1) = −21.
  **Checked.**
- Every triple not contained in any 7-window ("legal") has pair weight ≥ 0. I checked this by **brute
  force over all 1330 triples**, not via the gap case analysis. There are 1015 legal triples, with
  minimum weight exactly 0. **Checked.**
- In a 7-good sequencing every block is legal. The blocks partition the pairs, so the sum of block weights
  is −21 < 0, while each term is ≥ 0. Contradiction. **Sound.**

I also re-derived the hand case analysis in proof.md. The gap criterion gives c ≤ 14, the third distance
is min(c, 21−c) ∈ [7,10] with d ≤ a+b, and the two cases b ≥ 7 and b ≤ 6 use the linear bounds
w(t) ≥ 2t−11 for t ≤ 6 and w(t) ≥ 22−2t for t = 7..10. All the inequalities hold entry by entry.

As an extra independent check, an exact-cover SAT model ("cover all 210 pairs exactly once using only
legal triples") is in `stssat.out`; see the result recorded there.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md "Source and scope" | Low | I couldn't verify the definition and the quoted sentence against arXiv:2204.02732 offline. They are consistent with the standard definition. |
| 2 | RESULT.md / PRIOR_WORK.md | Low–Medium (priority, not correctness) | The certificate is very short, so the odds that someone already did this are high. Blackburn–Etzion (arXiv:2001.09103) and later block-avoiding-sequencing papers use exactly this kind of distance-weighting LP bound for cyclic windows. A general cyclic upper bound evaluated at v = 21 might already give ≤ 6. Check before calling it new. The sweep itself flags priority as uncertain. |
| 3 | RESULT.md | Info | "Complete hand proof" is accurate. Lean wasn't re-run by me and isn't needed: the brute-force check plus the hand argument suffice. |

There are no mathematical issues. The maximum is 6.
