# Referee audit: dice-lattice SAW upper bound (audit-opus, 2026-12-20)

**Verdict: SOUND** (the mathematics and both certificates hold; the remaining caveats are about priority and presentation, not correctness).

Claim: μ(D(3.6.3.6)) ≤ sqrt((2794375² − 1)/10¹²) < 2.794375 per original edge, improving Alm's 2.817739.

## 1. Method: what it actually is

It is **not** Alm's G(m,n) matrix. It is a *forgetful finite-memory automaton* (the Pönitz–Tittmann / Hernandez "policy" style) on the hub projection:

- Dice = incidence graph of triangular-lattice points (hubs, degree 6) and elementary triangles (faces, degree 3). That is the standard dual-of-kagome description. A 2m-edge walk from a hub is the same thing as a hub sequence plus a face choice at each step. Self-avoidance means distinct hubs and distinct faces.
- One automaton step is two dice edges, hub → face → hub. That gives 12 choices initially. At a noninitial hub, 9 choices remain after removing the two moves into the predecessor and the one reuse of the incoming face. A face used earlier, other than the incoming one, can only be reused by exiting to a visited hub, so the hub memory handles it. Dropping that constraint only overcounts anyway.
- A state is a set S of hub offsets **known to be visited**, in a canonical frame. A child may remember only images inside S ∪ {old tip}, which is condition (1). So the automaton dominates the true count. Ignoring sites never undercounts.
- Certificate: positive integer w with Q·(Mw)_i ≤ P·w_i for every row, which is Collatz–Wielandt in one direction. Then E_{m+1} ≤ 12(M^m 1)_1 ≤ 12 w_1 (P/Q)^m, using 1 ≤ w. This is a genuine upper bound on μ² and needs no Perron–Frobenius or irreducibility.

**Normalization.** μ = lim c_n^{1/n}, where n counts dice edges. Alm §1.1 uses the same convention (c_n from a fixed vertex class, per lattice edge). The 2.817739 in Alm's row is per original dice edge too. The scout's quote of Table 1 has columns avg-degree 4, then lower 2.704239, estimate 2.761 and upper 2.817739, and avg degree (6+3+3)/3 = 4 matches. So the comparison is apples to apples. The independence of the start vertex type and the parity, §1 of proof.md, is correct. I rechecked the inequalities. E_{m+1} ≤ 2A_{2m+1} is even sharper than the /6 they use, and A_{2m+1} ≤ 6E_m, A_{n+1} ≤ 6B_n and B_n ≤ 3A_{n−1} all hold.

## 2. Certificate: independent verification

`audit-opus/indep_check.py` shares no code with check.py. It uses Eisenstein-integer geometry, derives the 9 moves from the six faces at the origin and asserts that they equal the §2 list. It decodes the masks from the proof.md §4 spec (not from check.py's ring walk), builds each frame map T from T(0)=u, T(b)=0, T(c)=v and asserts that T is a lattice isometry. It then checks (1) and (2) in exact integers.

```
PASS ../small.cert: 3447 rows,  max (Mw)_i/w_i = 7.838867483716, sqrt = 2.799797758 (< 2.799798)
PASS ../large.cert: 48000 rows, max (Mw)_i/w_i = 7.808529505481, sqrt = 2.794374618 (< 2.794375)
```

**Independent walk counts.** `audit-opus/dice_dfs.c` is a raw DFS on an explicitly built dice graph with hubs and up/down faces as separate node types. Hub start, n = 0..20:
1, 6, 12, 60, 108, 528, 912, 4428, 7512, 36336, 61056, 294588, 491280, 2365104, 3923232, 18862128, 31159248, 149642496, 246387456, 1182286308, 1941449952.
The face start gives 1, 3, 15, 30, 144, 264, 1266, … and up and down faces agree. The even hub terms match the scout's 12, 108, …, 3923232 exactly. I had no network access for a literature table. These are first-principles counts, not cited ones.

**Automaton vs. truth** (`audit-opus/automaton_vs_dfs.py`). 12(M^m 1)_1 is computed from the certificate matrices themselves. It equals E_{m+1} exactly for m ≤ 4 (small) and m ≤ 5 (large), and it overcounts from then on: by 1.2% at m = 9, i.e. 20 edges. It never undercounts. This is direct empirical confirmation that the automaton dominates true SAW counts.

**Plausibility.** The ratios E_{m+1}/E_m run 9.0, 8.44, …, 7.907, 7.880 and decrease monotonically. A 1/m extrapolation gives μ² ≈ 7.66 (μ ≈ 2.767), consistent with Alm's estimate of 2.761 and below the certified 7.8085. The bound is not suspiciously close to or below the apparent true value.

## 3. The square root and walk lengths

One automaton step is 2 dice edges, so (P/Q)^m bounds E_{m+1} = c_{2m+2} up to a constant. Taking (2m+2)-th roots gives μ ≤ sqrt(P/Q). The off-by-one is harmless: row 1 is the state after the first pair, which the factor 12 accounts for, and the constant 12w_1 vanishes under roots. Strictness holds because P = a²−1 < a², so sqrt(P/Q) < a/10⁶. The checker bound and Lean's `mu_lt` both use exactly this.

## 4. Their checkers (run under the 6G cap, CPUs 0–3)

- `check.py large.cert 2794375` PASS, `check.py small.cert 2799798` PASS.
- `check.py large.cert 2794374` REJECTs, so the bound is tight to the millionth.
- `mutate.py`: all 12 corruptions rejected with the expected reasons.
- Lean, compact proof (`lean/build`, copied into audit-opus/leancopy so nothing was written outside audit-opus): **PASS** in 1m42s. Kernel-checked `Dice.dice_upper : mu < 2799798/1000000`, with `connective_limit`, `dice_upper` and `target` depending only on [propext, Classical.choice, Quot.sound], and `broken` (the mutated weight) rejected. The log is in `lean_small_build.log`. I reviewed `Geometry.lean` `count`/`term`. It is the exact SAW recursion: the new hub is not in H, the new face is not in U, and both sets are updated. I also reviewed `Verify.lean` (row test), `Limit.lean` (`mu` = exp(lim log E_k / k / 2), `connective_limit`, `mu_lt`). The statement `mu < 2799798/1000000` is faithful for hub-start even lengths. I did not run the 48,000-row Lean build (`lean/full`) because it is heavy and Python already covers that certificate twice.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md / proof.md §5 "Scope" | Low (priority, not correctness) | The novelty rests on searches that I could not repeat offline. The method is Hernandez's forgetful-automaton certificate (Zenodo 24986341, Dec 2026), which explicitly discusses extending to Laves lattices. The write-up credits this honestly. Do the publish-time re-audit per the novelty-gate policy before going public. |
| 2 | proof.md §1, Lean `mu` | Low | Lean formalizes only the hub-start even-length subsequence. The extension to odd lengths and face starts, and the identification of the Lean `count` with the dice lattice (incidence graph = dual of kagome), are paper arguments. I checked both and they are correct and elementary, but "formally verified" should be read with that scope, which RESULT.md does state. |
| 3 | RESULT.md "Evidence" | Cosmetic | The claim is phrased with "≤ sqrt(...)" and "< 2.794375". Both are right, and the honest headline is μ < 2.794375 (the 6-digit rounding, not 2.79437462). The 3.8e-7 slack is real margin, not rounding abuse. |
| 4 | proof.md §1 | Cosmetic | E_{m+1}/6 ≤ A_{2m+1} is loose (a factor of 2 suffices), but it is true. |
| 5 | check.py | None | It requires `back ∈ S` in every row and zero placeholders on blocked moves. Both are extra strictness that soundness does not need, so they are harmless. |

No soundness defects found. The automaton is a valid dominating relaxation, the certificate inequality holds in exact arithmetic under two independent checkers, the normalization matches Alm's, and the automaton provably (and empirically, through n = 20) never undercounts.
