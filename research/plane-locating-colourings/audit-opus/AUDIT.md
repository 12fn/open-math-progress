# Adversarial audit (Opus) of `plane-locating`

**Verdict: SOUND.** I found no fatal or fixable mathematical error. There are four exposition-level issues, listed below.

I formed this verdict before opening `audit-astra/AUDIT.md`. The comparison is in the last section.

Sources were read directly:
- Araujo-Pardo et al., arXiv:2612.25442v1 (pdftotext).
- Blázsik–Nagy, arXiv:1611.09637 (pdftotext).

All scripts in this directory are my own. None imports or calls the audited `check.py`, `small.py`, `rank.cpp` or Lean code. They read only `certificates/*.txt` as data.

## 1. Statement and definitions against the source

- **NL definition (source p.2).** A proper partition is NL if same-colour vertices have different *sets* of neighbour colours. This is exactly the injectivity of (own colour, S(v)) used in `proof.md` §1.
- **Locating definition (source p.2).** A proper partition is locating if same-colour vertices differ in some distance d(·,S_j). This matches.
- **The graph G_q (source p.7).** G_q is the Levi graph of PG(2,q).
- **Item 2 (source §5, p.17).** It reads verbatim "Improve the bounds for both parameters when q ≥ 6." The benchmark is χ_L ≤ χ_NL ≤ 2q:
  - §4.3 states it for every prime power q ≥ 3.
  - Table 5 gives the same bound.
  - Theorem 16 prints "q ≤ 3", which is a typo. `README.md` flags it correctly.
- **The claimed improvement.** The bounds ≤ q (q ≥ 7) and ≤ ⌊(q+1)/2⌋ (q ≥ 23) do strictly improve 2q for both parameters.
- **Blázsik–Nagy Problem 4.2 (p.9).** It reads verbatim "Prove that there exists a constant c for which pd(G(Π_q)) = (c+o(1)) log₂ q." Here Π_q is an arbitrary plane and pd is the resolving-partition number, with classes not required to be independent. A locating colouring is a resolving partition, so pd ≤ χ_L. With the BN lower bound (Thm 1.5), or the directory's n ≤ k2^{k-1}, the §3 upper bound gives c = 2. **The claim follows.**

## 2. Line-by-line check of the infinite arguments

### §1 (signatures)
- The distance trichotomy (1 if hit; 2 if missed and the class meets one's own side; 3 otherwise) is correct. My SAT and certificate scripts also confirm it by BFS on every graph they build.
- The same-side and all-mixed criteria are correct.
- Pairwise intersection of the signature sets is correct.
- The 2^{d-1} bound is correct.
- Refinement monotonicity is correct.

### §2, uniform pencil (any plane, q ≥ 76)
- Two off-V lines share at most one read point. The expected number of collisions is at most q²(q²−1)2^{-t} < 1, since 2^t ≥ 2(q+1)^4.
- Complementing an all-zero row preserves all (in)equalities.
- Off-pencil lines are separated by their row parts. The code colours they also see are irrelevant.
- Pencil lines are separated from off-pencil lines by the colour of V.
- A selected g_i sees exactly row colour i and no code colour. An unselected pencil line sees only its own code word (zero allowed).
- Taking the dual with a disjoint palette gives 2(t+m+2) = 10m+6 ≤ q.
- I checked numerically, for every q in [76, 2^22): 10m+6 ≤ q, t ≤ q, q+1−t ≤ 2^m and the collision inequality (`inequalities.py`, no violations). **Correct.**

### §2, two pencils (q ≥ 81)
- **Properness of the test colours.** The line xP_i meets g_i only at x, so the only incidences are the coin pairs.
- **Disjoint lists.** Axes meet only at V, and two centres' pencils share only ℓ∞.
- **Read positions.** Every ordinary vertex reads exactly t coins, and two same-side ordinary vertices share at most one.
- **Triple bound 2^{3−2t}.** The saving is 3−d ≤ the number of sharing pairs.
- **List conditions.** For pairs on one axis, the join passes through V and so through no centre. The bounds are 2tC(q,2)2^{-t} and 2hC(q,2)2^{1-t}.
- **Union bound.** I recomputed the failure sum exactly in rationals for 81 ≤ q < 3000 and with the stated estimate beyond that: always < 1.
- **Separation argument.** Checked case by case:
  - the singletons A and B;
  - the q pencil lines through V and the q points on ℓ∞, including the one unselected member with code 0;
  - the Fp1/Fp2 split, using condition (b);
  - opposite-side test-colour pairs: at most t < q+1 test-coloured neighbours, so a side-specific symbol is seen.
- Palette size t+2h+6 ≤ ⌊(q+1)/2⌋. **Correct.**

### §3, shared flags (arbitrary planes, q sufficiently large)
I checked each step:
- **Eligibility.** Lists are disjoint, colours are proper, no centre or axis is eligible, and each list has at least q+1−t members.
- **Step 1.** At most 2 axes and 2 joins pass through a noncentre, so it has at most 6 lost coordinates.
- **Step 2.** At most 2 shared reads per pair, giving 2^{8−t}.
- **Step 3.** The sequential exposure bound E Z_{j+1} ≤ B·E Z_j is legitimate: conditioning is only on exposed bits, and the next point's fresh bits are unexposed. B and the final estimate 2^{L−2u²−2u} ≤ 2^{−2u} are correct.
- **Final colouring.** The colouring is proper, has t+2u = ⌈L⌉+4⌈√(L/2)⌉+9 colours, and separates every same-colour pair.
- A minor point (harmless): step 1's "size ≥ 2" property is not even needed. Centres sit in word-bucket {i} and the injective bucket colouring already separates them.

### §4, lower bound n ≤ 2^{k−2} + 64kq (every plane, every k)
- I re-derived (3), including n−H ≤ q(n−x)/(q+x).
- I re-derived the n/33 miss bound.
- **Case 3 ≤ a ≤ 7.** b·2^{k−1−a} ≤ (2a/2^a)T ≤ 3T/4.
- **Case a ≥ 8.** The tangent inequality (1−y)^4 ≥ 1−4y holds. The Rademacher fourth moment is (3a²−2a)/a⁴, and the sign-flip symmetry handles a forced own colour.
- **Cases b = 0, 1.** Both are correct.
- **Case a = b = 2.** The partner class exceeds n/3 because 32kq + T/2 < n/2 < (20/33)n under the failure hypothesis. Then there are at most 2q misses per large colour, and the contradiction n ≤ T+32kq+4q follows.
- **(2) and the asymptotic consequence.** Both check, with k = O(log q) from §2's 10m+6.
- **Correct, with no largeness assumption.**

### §5 and §6 (finite exclusions)
- **(4) and the pure-colour capacity (k+s)2^{k−s−2}.** Correct, including Harris–Kleitman for the union density ≤ 3/4.
- **Inequality (5).** Correct.
- **§6 weighted test.** The exchange argument is valid: the r-th entries of U_j dominate those of U_i for i < j, so the increments dominate. D(x)+D(y) ≤ 0 is correct.
- **The (4,5) exclusion.** I reviewed the mixed equality case: the only minimiser is (1,1,6,6,7) on both sides, so some colour has ≥ 12 vertices but only 11 subsets of size ≥ 2 exist. The pure-case split is complete: s_P ≥ 2, s_P = s_L = 1, and s_P = 1, s_L = 0 (with its dual). The case is **Correct.**

## 3. Independent computation (scripts here)

| Script | What it does | Result |
|---|---|---|
| `inequalities.py` → `inequalities.log` | Scalar inequalities of both §2 constructions for q in [76, 2^22). The union-bound sum is computed in exact rationals for q < 3000. | no violations |
| `plane.py`, `fastplane.py` | Builds GF(p^d) from scratch, with a field check (every nonzero element invertible). Builds PG(2,q) from homogeneous coordinates and kernel enumeration. Checks plane axioms for q ≤ 32. Contains BFS locating and NL checkers. | used by all |
| `verify_certs.py` | Checks all 31 certificates (every prime power ≤ 80) for properness and NL. Also runs a full BFS locating check for q ≤ 32. | **all pass**; colour counts equal the table's upper endpoints, ≤ q for q ≥ 7 and ≤ ⌊(q+1)/2⌋ for q ≥ 23 |
| `constructions.py` → `constructions.log` | My own builds of the §2 uniform pencil and the two-pencil construction, checked for NL | uniform: q = 79, 81, 83, 89, 97, 101, 121, 125, 127, 128 all NL, using 74–84 colours ≤ q. Same mechanism at 23–31 and 8–16 (with t = q+1). Two-pencil: q = 81, 83, 89, 97, 113, 121, 125, 127, 128, 169 all NL, using 39–47 colours ≤ ⌊(q+1)/2⌋ |
| `flags_diag.py` → `flags_diag_{128,256}.log` | §3 construction at q = 128 and 256, with t and u exactly as in the paper (palettes 36 and 38) | 6/6 trials per order give NL colourings with 32–36 colours. **Caveat:** this run drops the three-joins and three-collinear filters. They essentially never hold at computable q, because t⁶ ≫ q. So this tests the colouring mechanism, not the probabilistic proof. |
| `counting.py`, `q4_counting.py`, `weighted.cpp` | Recomputes f, D_k(n), the 366/114 totals, the pure capacities and the (4,5) minima 13 and −9. Runs the §6 test for every row of `certificates/rank.txt`. | Everything matches `proof.md`. Notably D_6(57) = 188 > 183, the f-tables match, and all 23 weighted minima are positive (values identical to `checks.log`, e.g. 13 at q = 11 and 6 at q = 17). Lower endpoints: 8, 9 and 13 come from (4); 7 from the q = 7 count; the rest from the weighted test. All match the table. |
| `sat_locating.py`, `sat_locating2.py` (CaDiCaL from the Lean toolchain) | Two direct SAT encodings of "a locating colouring with exactly k classes exists". Encoding 1 uses the raw distance definition; encoding 2 uses class-level distance. Each model found is re-verified by BFS. | No locating 3- or 4-colouring at q = 2; no locating 4-colouring at q = 3; 5 colours are SAT at both (models verified). This independently confirms the source's values 5, 5. q = 4, k = 6 is SAT (model verified). **q = 4, k = 5 and q = 5, k = 5 did not finish** (CaDiCaL stopped by me) within my time budget; see `sat.log`, `sat2*.log`. For those two orders I rely on the recomputed counting argument (q = 4) and the source's Prop. 13 (q = 5 ≥ 6). |

## 4. Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | `README.md` l.11 ("the proposed q+1 bound"), `proof.md` Theorem | exposition | The source proposes no q+1 bound. Item 2 only asks to improve 2q for q ≥ 6. The "fails at 2, 3, 4" statement is a correct but separate observation: 2 and 3 are the source's values, and 4 depends on the new (4,5) count, which I verified. It should not read as refuting something the paper said. |
| 2 | `proof.md` §3 / `README.md` asymptotic upper bound | exposition | "Sufficiently large" is unquantified, and in practice it is astronomically large. The three-joins condition needs t⁶/q → 0, and at every order I could construct (q ≤ 256) random flags violate it badly. So the bound ⌈L⌉+4⌈√(L/2)⌉+9 is certified at **no** explicit order; astra derives q ≥ 2^40 as sufficient. The (2+o(1)) and Problem 4.2 conclusions are unaffected. The write-up should state an explicit threshold. |
| 3 | `proof.md` §3 step 1 | exposition | The "every noncentre sees ≥ 2 indices" event is unnecessary for separation, since the bucket colouring already handles centres. Harmless. |
| 4 | Source Theorem 16 "q ≤ 3" | exposition (source) | Correctly identified in `README.md`. The benchmark should be cited from §4.3, not from Theorem 16. |

Things I did **not** independently verify:
- the Lean build (I only read the statements of `noSix` and `exact7`, and the axiom log);
- `PRIOR.md` priority claims;
- the (4,5) and (5,5) exclusions by exhaustive or SAT search (still open in my runs; the counting proof was re-derived and recomputed instead).

## 5. Comparison with `audit-astra/AUDIT.md` (read after the verdict above)

Astra also returns SOUND, and its mathematical checks agree with mine on every section.
- **Overlap.** It flags the same "proposed q+1" wording (my issue 1) and the Theorem 16 typo (my issue 4).
- **Its other two issues are code nits outside the proof:**
  - `check.py` rejects f = 0 in degree-1 headers;
  - `rank.cpp` prints the infinity sentinel on infeasible input.
- **My issue 2 is consistent with its work.** Its explicit threshold q ≥ 2^40 (its "A numerical check of 'sufficiently large'" section) quantifies the point, and its `marking.cpp` likewise had to relax the three-join condition at testable orders. It does not raise this as an exposition defect of the write-up; I do.
- **What my audit adds.**
  - My own re-implementations of all three constructions, including §3 at q = 128 and 256 with the paper's exact t and u.
  - Two SAT encodings of the raw locating definition at q = 2 and 3.
  - A second, independent §6 DP (forward/suffix recurrence rather than its column transposition) that reproduces all 23 minima exactly.
- **Gap neither audit closes.** Neither audit has an exhaustive search for the (4,5) exclusion. Both rely on the counting argument, which both re-derived.
