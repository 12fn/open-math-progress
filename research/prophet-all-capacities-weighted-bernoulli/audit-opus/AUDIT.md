# Hostile referee audit: all-capacity realized prophet formula (prophet-all-k)

**Verdict: SOUND** (paper-level; see the caveats at the end). I tried to break it numerically and line by line, and I couldn't. Every step that the k = 3 base proof did for three slots is redone here with arguments that don't depend on k. I found no "true for k <= 3, asserted for all k" step and no load-bearing "similarly". I re-derived and exactly tested the parts that depend on k (tie indices, the mixture/premium inequality, the root perturbation, the first-k collision coupling). They hold for general k.

The 20-minute red flag is explained, not damning. The proof is mostly a careful lift of base sections 3 and 4, whose k = 3 versions two earlier audits refereed. The new material is §§5–7, and it's short and checkable: a polynomial perturbation, a compactness argument, and a coupling bound.

## 1. Sanity values (my own code: `my_formula.py`, `rho_search.py`)

The formula is implemented from the statement in two independent ways: the operator form (1) and the survival-time form (7). They agree to 3e-16 on 2,000 random laws. The minimum is taken over shift + Poisson + 2 binomials per block, with Nelder–Mead and restarts.

| k | rho_k (mine) | Check |
|---|---|---|
| 1 | 0.5 exactly (B = 1, D = 2) | classical 1/2 ✔ |
| 2 | **0.62690128124715** (pure Poisson, mu = 1.2307615) | I proved Poisson is optimal at k = 2 by hand: the minimum of P(X=1) at fixed P(X=0) is the Poisson value, by convexity of e^y - 1 |
| 3 | **0.68523537308737** (mu = 1.15060, 1.34647) | matches base 0.68523537308737 to all 14 digits ✔ |
| 4 | **0.72157438228418** (mu = 1.16625, 1.09903, 1.47600) | inside their certified [0.72, 0.721596) ✔ |
| 5 | 0.74726300585350 | consistent with their finite upper bound 0.74735898 |

Adding binomial components, or up to 8 free distinct Bernoullis per block (`test_manybern.py`), never went below the one-Poisson value. That's consistent with §5 and with their (unproved, and not claimed) one-Poisson-per-block conjecture.

My own exact grid enumeration of §7 (`test_grid.py`) gives g = 0.62798 for k = 2, N = H = 8, and g = 0.68939 for k = 3, N = H = 3. Both are at least rho_k, as (9) requires.

## 2. Brute force, both directions (`my_dp.py`, an independent Bellman recursion on V_r plus layer-cake/enumeration for P)

- **P implementations**: on 300 random lists, 2^n enumeration and layer cake agree exactly (Fractions).
- **Sorting (worst order = increasing)**: 1,506 exact checks with n ≤ 6 and every capacity ≤ 4. The minimum over all permutations always equals the ascending order. 0 failures.
- **Lower direction, random**: for 1,500 random lists, the exact worst-permutation V/P was always far above rho_k. 0 below.
- **Lower direction, adversarial** (`adversary.py`): Powell + Nelder–Mead over all prices and probabilities, n = 3..30, k = 2,3,4, random and jackpot-structured seeds. The best values were 0.62984 (k=2), 0.69283 (k=3) and 0.74840 (k=4, n ≤ 12; the run was stopped at n = 20 for time). They decrease toward rho_k from above and **never go below**.
- **Lower direction, near-extremal** (`adversary2.py`): I started from their §4 construction (lengths 16–53) and optimized all prices at fixed and perturbed probabilities (the exact setting of the §2 vertex reduction), then everything. The minima were 0.68822 (k=3, 8 trials) and 0.72792 (k=4, 3 trials before the run was stopped for time). Never below rho_k.
- **§2–§3 identities, exact** (`test_sec3.py`): 250 vertex-shaped instances with k = 2..6 and non-rare high blocks (q up to 11/12). Lower blocks sit at the exact tie prices, followed by k sure offers. My DP confirms V = Σt_j, P = formula (3), t_1 = 1, Σλ_i = 1, Σλ_i B_i = V exactly, and **Σλ_i D_i ≥ P** (inequality (5)). 0 failures. Equality occurs in degenerate cases, which I inspected and found legitimate.
- **Upper direction** (`extremal.py`): I built their §4 lists from my minimizers (Bin(n, mu/n) blocks, n up to 4096, J up to 1e6, length up to 12,293). My DP gives V = B to 1e-13, and V/P - rho_k shrinks steadily: 3.9e-3 → 7.9e-4 → 1.8e-4 → 4.3e-5 → 1.1e-5 at k = 4 (similar at k = 2, 3), always positive and ≤ B/D - rho_k + 1/J. Their 6,149-offer k = 4 witness gives V/P = 0.7215955466763 in my float DP, matching their exact 0.721595546676..7.

## 3. Proof.md, section by section

| § | Step | Status | Notes |
|---|---|---|---|
| 2 | Recursion (2), value monotonicity | ✔ verified | re-derived |
| 2 | Sorting interchange inequality for every capacity r | ✔ verified | re-derived; 1,506 exact checks |
| 2 | Hidden-permutation corollary | ✔ by reading | not tested numerically |
| 2 | Cell decomposition: signs of w_i - a_r for all r cover both branches of min(a_{r-1}, max(a_r, w)); P linear on the sorted polytope | ✔ verified | |
| 2.1 | Strict separation of positive adjacent marginals (interior p) | ✔ verified | (1-p)·gap > 0 plus monotone insertion; holds for any k |
| 2.2 | Ties only at the block's right boundary; at most one tie per block; tie indices strictly increase backwards | ✔ verified | Entries up to index j stay ≥ the price, and the next price is strictly lower, so the next tie index is > j. Nothing here depends on k |
| 2.3 | Every lower block is tied (kernel dimension: fewer than h equations for h unknowns) | ✔ verified, terse | The argument that ties persist along the perturbation (induction through the blocks, cell branches stay valid) is compressed but correct. Same argument as the refereed base |
| 2 | Success at the tie price = L_j(1); semigroup; k sure offers keep V and raise P; block j = k droppable | ✔ verified | checked L_j(1) entrywise by hand; exact tests |
| 3 | b_r = Pr(H ≥ r)/q; (3) for V and P | ✔ verified | hand layer cake + exact DP for k ≤ 6 |
| 3 | First-success mixture, Σλ_i t_ij = t_j by linearity in the starting vector | ✔ verified | exact |
| 3 | Unconditional suffix coupling R_i ≤ H; simultaneous bound on every deficit; (4); (5) | ✔ verified | The key point that works for all k: Σ_{j<k} Δ_ij = 1 - t_ik ≤ 1, so one premium δ_i pays for every layer at once. Exact tests up to k = 6 |
| 4 | Jackpot realization; P_J = D - (P_k^0 - P_{k-1}^0)/J; (6) | ✔ verified | re-derived; numerically 0 ≤ V/P - B/D ≤ 1/J |
| 5 | Only masses 0..k-1 matter | ✔ verified | The capped law is determined by them, and capped convolution commutes with capping inputs |
| 5 | Root perturbation G + εz^{k-s}(1-z) | ✔ verified | Degree check, persistence of simple negative roots, G_ε(1) = 1 ⇒ valid factors, ΔF = εz^k(1-z)C(z) leaves coefficients < k fixed and raises [z^k] by εC(0) > 0. The condition m > k-s is exactly what is needed. The proof doesn't need "more than k" roots (TARGET's phrasing); it uses the sharper k-s. Correct for every k |
| 6 | Compactness/closure (binomial → Poisson / saturation / fixed n) | ✔ verified, terse | |
| 6 | Survival-time representation (7) | ✔ verified | Hand induction on the run of ones; my two implementations agree |
| 6 | Two-copy continuity bound (8), (3k-1)δ | ✔ verified | |
| 7 | Uniform shortening via Poisson points with uniform labels; first-k-points collision coupling | ✔ verified | Occupancy of n labels on Pois(-n log(1-p)) is Bin(n,p). Conditioning on the raw counts, the union bound over C(k,2) pairs per side gives δ ≤ k(k-1)/N with no dependence on the means or on the number of components |
| 7 | Rounding, δ ≤ k(k-1)/H; (9); terminating prescription and witness length | ✔ verified | arithmetic re-done |
| 8 | Ultra-log-concavity ⇒ matched Poisson means decrease (11) | ✔ verified | |
| 8 | Relaxation: T depends only on masses 0..k-j-1 of block j; extending stochastically enlarges D; (12) | ✔ verified | (12) holds for any upper bounds M_j, since the coefficient of each m_j is -cΔ_j ≤ 0 |
| 8 | check_four.py arithmetic (series enclosure, 5 squarings, directed rounding, running max, survival and deficit formulas, split semantics and coverage) | ✔ read line by line | I re-ran it but did not write a second independent tree checker |

**Steps I could not fully verify**: none at the mathematical level. Not independently re-implemented: the four.tree leaf arithmetic (I audited their checker's code and re-ran it; I didn't write a second one) and the Lean file (I re-ran it; I didn't read all 235 lines in depth). Not numerically tested: the hidden-order corollary.

## 4. Is the approximation rule certified?

**Yes, in the formal sense; no, in the practical sense.** (9) is a rigorous two-sided enclosure with explicit constant C = (3k-1)k(k-1). All arithmetic is rational, and the witness length is explicit. But the bound is extremely loose. At k = 3, N = H = 3, the proven slack is 32 while the actual gap is 4e-3. At ε = 1/100, k = 2, the rule needs N = H = 4000, which is about 10^21 block descriptions. Running it is hopeless. So for k ≠ 4, the repository contains **no non-trivial machine-certified numerical lower bound**. The digits of rho_2, rho_3 (base has its own certificate), rho_5, ... are floating-point optima of a formula that is proved exact. README.md admits this ("high-accuracy enumeration can be impractical"). That meets the letter of TARGET's "certified terminating error rule".

## 5. Their checks (re-run, logs in this folder)

- `check_four.py`: finite upper < 0.721596; lower ≥ 0.72 on 323,557 leaves; EXIT 0.
- `verify.py`: 216 finite + 96 path + grid tests, 4 corrupted trees rejected, k = 2..6 witnesses, 6,149-offer witness; EXIT 0.
- `lean/check.sh`: 6 theorems, axioms only propext / Classical.choice / Quot.sound, no sorry; EXIT 0.
- `formula.py 1 --eps 1/100` → 1/2. `formula.py 2 --grid 3 2 100` → grid min 226535292/359318563 ≈ 0.63046; the lower bound collapses to the trivial 1/3.

## 6. Issue table

| # | Location | Severity | Reason |
|---|---|---|---|
| 1 | verify.py | Moderate (verification gap, not a math error) | Their own suite only tests the realization (upper) direction and internal identities. Nothing in it brute-forces V/P ≥ rho_k on arbitrary lists. Only the paper proof, the partial Lean coverage and the k = 4 certificate support the lower direction. This audit's §2 tests fill the gap numerically, but those are local optimizations on small lists, not a proof |
| 2 | §7 / RESULT "certified rule" | Minor (presentation) | Certified but astronomically impractical; the constant C is very loose. A reader may take "certified finite approximation rule" to mean usable digits. Say so in the headline |
| 3 | §2 step 3 | Minor (exposition) | The persistence of ties and cell branches under the price perturbation is compressed into a few sentences. It is correct, but a human referee will want it written out (the base audit also flagged the implicit triangularity) |
| 4 | lean/ | Minor (scope) | Lean covers only the §3 algebra under an assumed probability structure (`First`). §§2, 5–7 are unformalized. README is honest |
| 5 | §6 compactness | Minor (exposition) | "pad, take products, continuity" is terse but routine |
| 6 | Novelty | Open (not checked; no network) | JMZ Prop. 1 already uses this construction for k = 2 against the true prophet. Check whether 0.626901 or the k-unit upper bounds already appear there before claiming anything beyond the matching lower bound and the all-k formula |
| 7 | Trust level | Caveat | Two AI referees and partial Lean. The theorem is a paper proof. Get a human expert pass before public claims |

## Files

My code: `my_formula.py`, `my_dp.py`, `rho_search.py`, `test_bruteforce.py`, `adversary.py`, `adversary2.py`, `test_sec3.py`, `extremal.py`, `test_manybern.py`, `test_grid.py`. Logs: `*.log`.
