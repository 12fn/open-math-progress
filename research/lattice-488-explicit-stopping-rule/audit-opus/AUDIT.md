# Hostile audit: 4-8-8 exponential bracket convergence

**Verdict: SOUND** (with minor caveats on scope and practicality, none affecting correctness)

Audited: TARGET.md, README.md, proof.md, formal.md, Decay.lean, check.py, stopping.py, verify.sh.
Auditor artefacts: `tm.py` (independent transfer matrix + brute force), `numbers.txt`, `verify.log`, `lean.log`.

## 1. Inequalities L_w <= P <= U_w

- The port construction gives the 4-8-8 lattice: 4 ports per grid point forming a 4-cycle (each horizontal port joined to each vertical port) and one edge per grid edge. Degree 3. Vertex counts are 4mn+2m+2n (free grid) and 4mw+2w (cylinder). I re-derived both, and brute force confirms 24/40/30/36 vertices.
- The column transfer T_m (3^m states, half weights d(q) = lambda^{|q|/2}, K = [[1+2l,1+l],[1+l,1]]) is real symmetric and strictly positive for lambda > 0. It is correct: a horizontal edge with both endpoints free gives 1+2l, with one free gives 1+l, with none gives 1.
- Z_m(w) = tr T_m^w. For even w the eigenvalue moments give r^{w+2} <= Z(w+2) <= r^2 Z(w), so b_{w+2} >= 4(w+2)P and b_{w+2} - b_w <= 8P. The normalisation is consistent: b_w is per vertical step, 4w vertices per step, so two extra columns = 8 vertices. Even w is essential (negative eigenvalues) and is assumed.
- Free-grid limit: d^T T^n d is squeezed between min(1,l)^m r^n and (1+2l)^m r^n. Together with rotation symmetry F(m,n) = F(n,m) this gives p_m -> 4P. Correct.
- At lambda = 0 everything is 0. Handled.

## 2. Exponential gap (the crux)

This is **not** a disagreement-percolation or spectral-gap argument. It is a Weitz-style ordered-deletion recursion compared directly between the width-w cylinder and its k-fold cover, finite height, free ends kept. I checked every step:

| Step | Check | Status |
|---|---|---|
| (5) ratio recursion R = l prod (1+R_i)^{-1} with telescoped ordered deletions | standard, re-derived | OK |
| Potential x = arsinh sqrt R, f = arsinh(sqrt l prod sech x_i), df/dx_i = -tanh f tanh x_i | re-derived | OK |
| (7) p(p_i+p_j) <= 2 L s^2(1-s)/(1+L s^2) <= beta | max of s^2(2-beta-2s) is ((2-beta)/3)^3, giving L <= 27 beta/(2-beta)^3; equals 4 at beta = 1/2 | OK, holds for all x >= 0, so the MVT segment is fine |
| Root (d = 3): sum over pairs gives 3beta/2, times 4 from d log(1+R)/df = 2 tanh f | OK (slightly loose) |
| Section 4 tree agreement up to w-1 horizontal steps | every removed vertex (ancestor or earlier sibling) is at a path grid point, because the across-edge child is ordered last; column range <= w-1, so projections are injective mod w and mod kw; other lifts of the root are at distance >= w from it | OK |
| Stopped-node error <= Lambda | x in [0, arsinh sqrt l], arsinh y <= y | OK |
| Section 5 path count through a square | I enumerated it by hand. H arrival at W: W-N-across and W-S-across (2, beta^2, V); W-N-E-across and W-S-E-across (2, beta^3, H); W-N-E-S-across (1, beta^4, V); W-S-E-N is blocked because N was deleted as the earlier sibling. So S = 2beta^3 and T = 2beta^2+beta^4 | OK |
| (8) H_n = S H_{n-1} + T V_n, V_n = T H_{n-1} + S V_n; V has no step budget, but induction is on the finite residual graph | algebra OK, fixed point a = T/(1-S) |
| (9) root: 6beta(H_{w-2} + H_{w-1}/beta) = 6L(beta+Q)Q^{w-2} | OK |
| (10) cut seam leaves k disjoint copies of the cut base graph, so the partition functions multiply | OK |
| k -> infinity: r^{kw} <= Z(kw) <= 3^m r^{kw} kills the dimension factor; then m -> infinity gives 0 <= delta_w <= D_w | OK |
| Endpoint algebra: P-L = (d_w - d_{w+2})/8, U-P = d_{w+2}/(4(w+2)), U-L = (d_w - w d_{w+2}/(w+2))/8 | re-derived | OK |
| Constants: beta = 1/2 gives S = 1/4, T = 9/16, a = 3/4, Q = 43/64; 225/8 < 64Q^2 = 28.89 | OK |
| beta = 53/250: Q ~ 0.02730 < 1/36, 6(beta+Q) ~ 1.436 < 64/36, so the width is <= 6^{1-w} on [0,1] | OK |
| beta = 27/50: Lambda = 1822500/389017 ~ 4.6849, S+T ~ 0.983 < 1 | OK |

The lambda <= 4 range is exactly the range where the binary-node contraction constant reaches beta = 1/2 under (1). That constraint bites only through Q < 1, and the 27/50 extension shows 4 is not a hard wall for this method.

## 3. Independent numbers (`tm.py`, `numbers.txt`)

I wrote my own transfer matrix: a reduced 2^w matrix N = W * D^{(x)w}, a different factorisation from theirs. I validated it against brute-force independent-set sums for (w,m) = (4,1), (4,2), (5,1), (6,1) at l = 1, 3/2, 4. Agreement is exact.

| l | w | U_w - L_w | (43/64)^{w/2} |
|---|---|---|---|
| 1 | 4 / 6 / 8 / 10 | 3.53e-6 / 2.33e-8 / 1.66e-10 / 1.23e-12 | 0.45 / 0.30 / 0.20 / 0.14 |
| 0.5 | 4 / 6 / 8 / 10 | 6.2e-8 / 4.9e-11 / 4.0e-14 / ~1e-16 | same |
| 2 | 4 ... 10 | 8.7e-5 ... 5.8e-9 | same |
| 4 | 4 / 6 / 8 / 10 | 1.03e-3 / 1.66e-4 / 2.91e-5 / 5.34e-6 | same |

- max_w L_w <= min_w U_w at every l tested. At l = 0.01 the gap is at the 1e-16 rounding level and the bracket is consistent.
- At l = 1, P = log 1.5495601013357694 = 0.4379710850609013 lies in every bracket w = 4..10, and delta_w >= 0 is monotone (2.8e-5, 1.9e-7, 1.3e-9, 9.9e-12, 7.5e-14 for w = 4..12). This is consistent with base.
- At l <= 1 the widths are also below 6^{1-w}.

## 4. Their checks

- `check.py` passed (via verify.sh): stopping widths, triple cover, graph = trace = deletion ratios at l = 0, 1, 3/2, 4.
- `Decay.lean` compiled under Lean 4.33.1 with `-DwarningAsError=true`, exit 0. Axioms are only propext, Classical.choice and Quot.sound, and there is no sorry or axiom. verify.sh failed at first only because `lean` was not on PATH; I reran it with `~/.elan/bin` on PATH.
- `stopping.py` table rows reproduced. The Lambda = 4, eps = 1e-6 row is w = 70 by hand: Q^{w-2} <= 2.28e-12 needs w-2 >= 68.

## Issue table

| # | Severity | Issue |
|---|---|---|
| 1 | Minor (scope) | Lean is conditional on `Data`: the partition-function/trace identity, the limits, and `CutFormula` (log Z equals the sum of recursion charges). Those are proved on paper and spot-checked only on tiny cylinders. The geometric comparison (`seam`) and all the analysis are kernel-checked, and `run` models the actual ordered recursion on the port graph with masks. This split is honestly disclosed in formal.md. |
| 2 | Minor (practicality) | The bound is very conservative: the true decay ratio per +2 width is about 0.18 at l = 4, against 43/64. The guaranteed widths at l = 4 (70/72 for 1e-6) mean 3^70 or 2^70 states, which is useless computationally. RESULT says so. |
| 3 | Cosmetic | verify.sh assumes `lean` is on PATH. |
| 4 | Cosmetic | The d = 3 root bound loses a factor (4p^2 sum p_i <= 4p * 3beta/2 would suffice). Harmless. |
| 5 | Not a math issue | Novelty is uncertain (TARGET itself flags it). PRIOR.md makes no priority claim. A re-audit is needed before publishing, per the novelty gate. |

No counterexample, normalisation error, sign error, or illegitimate sub- or superadditivity step was found. The "produced quickly from a sketch" red flag did not materialise. Notably, the proof does **not** follow the TARGET sketch (integration in activity, infinite-volume marginals). It uses a cleaner finite-height cover comparison that avoids the w factor.

## Verified vs unverified

**Verified (by me):** lattice and normalisations; trace inequalities and even-w requirement; the P limit argument; recursion and potential derivative; inequality (7) and the Lambda(beta) range; the tree-agreement wraparound argument; the square path count (S, T); recursions (8)-(9); the cover/disjoint-union identity; the k -> infinity and m -> infinity passages; endpoint algebra; all three constant specialisations; independent numerics at l = 0.01, 0.5, 1, 2, 4 for w = 4..10; consistency with base eta; Lean build and axioms; check.py; stopping table.

**Unverified:** the CutFormula / `run`-equals-actual-recursion correspondence for general m, w, k (paper argument only; I read it and accept it, and check.py tests tiny cases); numerics beyond w = 12 (b_12 is the largest computed); novelty or priority.
