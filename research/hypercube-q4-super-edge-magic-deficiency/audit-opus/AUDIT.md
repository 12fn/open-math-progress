# Adversarial audit: super edge-magic deficiency of Q4 = 3

**Verdict: SOUND**

Auditor: Opus (independent referee). Date: 2026-12-20. Everything below was re-derived with my own code
(`q4search.py`, stdlib only, and `q4audit.py`, the labelling check). I did not run the sweep's checkers or its Lean.

## 1. Definitions

- A super edge-magic (SEM) labelling of a (p,q)-graph is a bijection λ: V ∪ E → {1..p+q} with
  λ(V) = {1..p}, such that λ(u)+λ(v)+λ(uv) = k is constant over all edges. That's the standard
  Enomoto–Lladó–Nakamigawa–Ringel definition, and it's what the paper uses.
- Equivalent condition (Figueroa-Centeno et al.): an injective f: V → {1..p} whose edge sums
  {f(u)+f(v)} form q *consecutive* integers. Given the sums s..s+q−1, set λ(uv) = k − f(u) − f(v) with
  k = s + p + q. Then the edge labels are exactly p+1..p+q. proof.md states and proves both directions
  correctly.
- μ_s(G) is the least number of isolated vertices whose addition makes G SEM. For Q4 with d isolates,
  p = 16+d and q = 32. The isolates just take the unused vertex labels, so the condition reduces to an
  injective f: V(Q4) → {1..16+d} with 32 consecutive edge sums. That's what my search tests.

## 2. The labelling of Q4 ∪ 3K1

I checked it under the **full** definition, not just the sum condition. The vertex labels are
`1 3 6 5 12 2 14 4 15 9 16 18 13 8 19 11` and the isolates are 7, 10 and 17, which together are exactly
{1..19}. With k = 55 the edge labels λ(uv) = 55 − f(u) − f(v) are exactly {20..51}, each used once.
They match `edges_by_step` in q4.json entry by entry. The cube is rebuilt as u ~ u xor 2^b: 32 edges,
4-regular. **Correct.**

My search also found two further independent witnesses, with valences 55 and 56.

## 3. Lower bound: my own exhaustive search

- d = 0 (p = 16): the maximum sum is 31, so [3,31] holds only 29 values, fewer than 32. Impossible.
- d = 1 (p = 17): the maximum sum is 33, so [3,33] holds only 31 values. Impossible.
- d = 2 (p = 18): the window start must be s ∈ {3,4}. The search processes target sums in increasing
  order and forces one edge for each (complete by construction). It breaks symmetry only by putting the
  first edge on (0,1), which is valid because Q4 is arc-transitive.
  - s = 3: no labelling, found exhaustively in 17 nodes.
  - s = 4: no labelling, found exhaustively in 660,797 nodes.
- Positive control at d = 3: s = 4 and s = 5 are found (each re-verified under the full definition),
  while s = 3 and s = 6 are exhaustively empty.

I also did a CDCL SAT run (CaDiCaL, order-encoded) on the d = 2 cases. It didn't finish in about
10 minutes, which is the usual pigeonhole-style weakness of CDCL, so I killed it. That's not evidence
either way. The custom exhaustive search above is the independent re-derivation. Output is in
`q4search.out`.

The hand proof in proof.md is correct. Reflecting x → 19 − x maps the window [4,35] to [3,34], so
window [3,·] can be assumed. Then sums 3..7 force labels 2..6 all adjacent to label 1. At each step the
only alternative pair lies inside N(1) ∪ {1}, which would make a triangle in triangle-free Q4. That
gives degree ≥ 5, a contradiction. I checked every step against the possible pairs for sums 5, 6 and 7.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md "Statement and scope" | Low | The typo claim about the paper's recursive formula (p. 68) wasn't checked. I had no network access. It doesn't affect the result. |
| 2 | RESULT.md / PRIOR-WORK.md | Low | Priority/novelty isn't established. μ_s(Q4) may already be in Gallian's dynamic survey or in later SEM-deficiency papers on hypercubes. Not verified offline. Search Gallian's survey (the "super edge-magic deficiency" section) before claiming novelty. |
| 3 | RESULT.md "Trust level" | Info | "kernel-checked" refers to the sweep's Lean. I didn't re-run Lean. My independent search and the hand proof agree, so nothing depends on it. |

There are no mathematical issues: μ_s(Q4) = 3 holds.
