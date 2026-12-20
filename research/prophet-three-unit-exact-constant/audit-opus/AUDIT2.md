# Second referee audit: lower half (V >= rho P), proof.md sections 3-7

**Verdict for the lower half: SOUND.** I read sections 3 through 7 line by line, plus the parts of section 2 they use (recursion (2)). I re-derived every identity and inequality by hand. I re-certified every numerical constant with my own `mpmath.iv` code. I could not break it numerically. The issues below are expository: places where a careful reader has to fill in a sentence. I found no wrong inequality, no unproved constant, and no illegitimate limit swap. Caveats: this is still a paper proof read by two referees, both of which are AI. It is not formalized, so a human expert pass is still warranted before claiming ORdős 59 at k = 3.

## 1. Line-by-line findings

| Step | Claim | Check | Status |
|---|---|---|---|
| (2) | V'_j = V_j + E(W-t_j)^+, t'_j = E min(t_{j-1}, max(t_j, W)) | Derived from max(V_j, W+V_{j-1}) by subtraction | OK |
| §3 sorting | Increasing weight order minimizes every V_j | Re-derived both losses: p·min{u-t, q(min(w,s)-t)} >= pq(min(u,s)-t). The u <= t case is trivial. It propagates because the value update is monotone. | OK |
| §3 cells | P is linear in the sorted weights. V is linear on finitely many closed cells. The max of P - c*V is at a cell vertex. | V is a max of policy values (convex, piecewise linear). Each cell is a bounded polytope after normalization. | OK |
| §3 ties | A tie inside a block forces a tie at the block's right boundary. Below w stays strictly below (p<1), above stays above. | Verified from (2) | OK |
| §3 separation | Positive adjacent marginals are strictly separated at block boundaries (interior p) | Mixture argument verified. It gives at most one tied index per block. | OK |
| §3 count | The tie equations are triangular: block k's equation involves w_k with coefficient 1 and only higher blocks otherwise. With normalization this gives at most 1 + #tied equations, so every lower block is tied. Tied indices strictly increase backwards, so at most 4 levels. | Verified, including the independence (triangularity), which the text leaves implicit. | OK (terse) |
| §3 sure offers | Three sure offers at t_3 leave V unchanged and raise P (the right direction for bounding P - cV above) | Verified | OK |
| (5) | V = 3-2z-t, P = 3+(1-q)(1+u+w)-z d(J0+X)-t d(J0+X+Y) | Hand layer-cake derivation. **Exact rational DP on 400 random vertex instances with non-rare top blocks: 0 mismatches.** | OK |
| §4 averages | Σλ_i z_i = z, Σλ_i t_i = t | Verified: Pr(J0=1)/q = 1-u and Pr(J0=2)/q = u-w | OK |
| §4 coupling | 0 <= d(R_i+N) - d(J0+N) <= δ_i, and Σλ_i δ_i <= q(1+u+w) - (u+w) = 1 - (1-q)(1+u+w) | Verified. R_i is literally a sub-count of J0, and E[min(3,J0-1) given J0>=1] >= u+w. The cost weight z_i + t_i <= 1 needs δ_i >= 0, which holds. | OK |
| (6) | P - cV <= Σλ_i{4-3c+T_c(X_i,Y)} | **Exact rationals, 400 instances: 0 violations.** Equality occurs for a single-trial top block, as it should. | OK |
| §5 split | Splitting a trial keeps Pr0, lowers Pr1 by p1p2Pr(N=0), and lowers d by p1p2Pr(N<=1) | Verified by the coupling X' = X + 1{double hit} | OK |
| (8) | v >= xz, d(X) >= zC(x)+v, d(X+Y) >= D(l) | Monotone along successive splits, with a finite-m Poisson limit (only Pr at 0,1,2 are needed). 200k random Bernoulli sums (probabilities up to 0.999): max violation 4e-16 (rounding). | OK |
| (9) | d(X+Y) >= r[d(X) + y(2z+v) + y²z/2] | d_3(X+k) = d_{3-k}(X). Same random test, max violation 9e-16 (rounding). | OK |
| §6 range 1 | T_c <= A_c(x) + xB_c(l) + h[B_c(l) - z²], with B_c < 0.045 < Z(a)² <= z² | Algebra re-derived (D = z(C+x)). Bounding by max over all l >= 0 is valid since x >= 0. | OK |
| §6 c -> p | T_c - (3c-4) has slope 2z + vr - 3 <= -1 in c, and c* >= p | Verified | OK |
| §6 far | T_p <= p²/8 + 3pz/4 + z²/8 < K | Algebra re-derived. φ(y) >= 5 with φ' = 2e^y - e^{-y}(1+y+y²/2) > 0. Dropping -y·t² is the right direction. | OK |
| §6 middle | f > 0, √f concave, g concave in z, g_yy >= μ, quadratic lower bound in y | f', f'', f''' and (zC)'' = -x/z re-derived. AM-GM gives the μ bound. The y >= 0 range is fine for the global quadratic minorant. | OK |
| §7 | Unique l_c in (2,3). B* increases in c. A_c is concave on [0,a]. M is strictly decreasing with slope <= -1. | Verified: Z(5+4x+2x²) has derivative -Z(1+2x²) < 0, and (2+x)e^{-x} <= 2. | OK |

## 2. Numerical certificates (audit-opus/iv_lower.py, my code, mpmath.iv at 60 digits)
All PASS: every inequality listed in section 8, the far-range endpoint, and at x = a, b the checks f > 0, f' < 0, 2ff'' - f'² < 0, μ > 0.2, and g - g_y²/(2μ) > 1.52 (also with μ replaced by 0.2). The tightest margins are **μ > 0.2 at x = b (margin 0.0045)** and **0.045 < Z(a)² (margin 0.00096)**. Both are tight but rigorously certified.

Independent zero: c* = 1.459352565957641558619765228405508214689, so ρ = 0.6852353730873732553416326424958711548065. This is inside the claimed bracket (…34163, …34164). I also gave a rigorous self-contained sign check of M at the two bracket endpoints, using my own bisection brackets and not roots.json: the upper bound on M(1/ρ_lo) is -1.28e-23 < 0 and the lower bound on M(1/ρ_hi) is +3.56e-23 > 0.

## 3. Counterexample hunt (no instance below ρ; best finite ratio found by my search 0.69542, best in the limit family → ρ from above)
| Search | Best V/P |
|---|---|
| 40 seeds × 6 restarts, 3-8 general offers with 2-4 support points each, Nelder-Mead + Powell, heavy-tailed starts (attack2.py small) | **0.71235**. The optimizer rediscovers "3 sure-ish offers, then mid, then rare huge". |
| Arbitrary-order blocks of tiny Bernoullis plus sure offers (attack2.py blocks) | **0.69542** (6 seeds, N = 300 per block, 2-5 blocks in free order). Nelder-Mead stalls above the two-block optimum, and there was no violation. |
| Poisson 4-level vertex family with a non-rare top block, at 50-digit precision (test_poisson4.py) | sup (P-c*V)/V = -1.4e-14 → 0⁻ at λ0 → 0, x = 1.1506, l = 2.497, which is exactly the claimed extremizer |
| Few-trial vertex structures (1-3 top trials, up to 6+6 X/Y trials, large probabilities), high precision (test_sec4_exact.py) | max (P-cV)/V between -0.015 and -0.077, all < 0. Exact rationals: eq (5) matched a generic DP on 400/400 instances, and (6) had 0 violations. |

Pitfall I hit and resolved: a float64 version of the Poisson-family search reported (P-cV)/V = +4.2e-4. That was catastrophic cancellation in u = (1 - e^{-λ}(1+λ))/q as λ → 0, and it vanished at 50 digits. Anyone re-running a float search near the rare-jackpot limit will see fake violations. The first auditor's float searches did not stray there.

## 4. Issues
| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | §3 vertex count | Minor (exposition) | The linear independence of the tie equations is not stated. It holds because the system is triangular: block k's equation involves w_k with coefficient 1 and only higher blocks otherwise. One sentence fixes it. The "ties persist along the perturbation" step is also only sketched ("or induction in the recursion"). It is correct, because at a tie both branches of the cell give the same value. |
| 2 | §5 | Minor (exposition) | "Splitting only Y and conditioning on its limiting count" is the right argument: d is monotone under splits and only the first three Poisson probabilities matter. But the reader must supply d_3(X+k) = d_{3-k}(X). |
| 3 | §6 middle range | Minor | μ > 0.2 at x = b holds with margin only 0.0045, and 0.045 < Z(a)² with margin 0.00096. Both are rigorously certified (check_roots.py and my iv), but they leave no slack if anyone "rounds" constants in a rewrite. |
| 4 | §3 hidden-order paragraph | Out of scope | Not re-refereed here. The first audit's issue 2 stands. |
| 5 | Model wording vs ORdős | Scope note | ORdős defines ONL as "the value of the best online policy in the worst arrival order", i.e. min over orders of the order-aware optimum. That is exactly proof.md's indexed/known-order model, so the theorem answers the k = 3 case as posed. For general laws it does not cover a policy that is ignorant of the order (proof.md says so). |

## 5. OFF definition at the source
[ORdős 59](https://ordos-problems.github.io/problems/kunit-prophet-onl-off-adversarial.html), "Statement & Model", fetched 2026-12-20:
> "Let ONL(F,k) be the value of the best online policy in the worst arrival order, and let OFF(F,k)=E[∑_{j=1}^k V_(j)] be the expected sum of the largest k realized values."

The page also says: "the true offline benchmark is the expected value of the best feasible set after all random values are revealed", and "None of these LP-relative theorems automatically yields the desired online-to-offline ratio, because OFF is a nonlinear order-statistic benchmark, not an ex-ante capacity relaxation." **So OFF is the realized expected top-k sum, not the LP.** The first audit's issue 3 is resolved in favour of the result. The page lists the problem as Open, with no posted progress.

Consistency check: [JMZ Table 1](https://arxiv.org/pdf/2107.02058#page=4) gives the LP-relative tight ratio 0.6741 at k = 3. Since LP >= P, any V/P bound must be >= 0.6741, and ρ = 0.68524 is. JMZ Proposition 1 ([p. 19](https://arxiv.org/pdf/2107.02058#page=19)) gives only the k = 2 ceiling 0.6269 against "the offline optimum itself". They write that guarantees relative to the prophet's expected reward "are currently unknown" ([p. 5](https://arxiv.org/pdf/2107.02058#page=5)).

## 6. Prior work
**No hit.** Searches covered "0.6852"/"0.68523" with prophet and k = 3, k-unit/multi-unit prophet against the true offline or top-k realized benchmark in adversarial order (2025-26), and multi-unit prophet secretary. They surfaced only:
- LP-relative tight constants (JMZ: 0.6148, 0.6741, ...);
- static-threshold constants (Chawla et al. [2007.07990](https://arxiv.org/pdf/2007.07990): 0.630 at k = 3);
- limited-flexibility IID results ([2210.05634](https://arxiv.org/pdf/2210.05634): 0.7233 at k = 3, a different model);
- Jiang's stock-based 0.6816 ([2608.12073](https://arxiv.org/pdf/2608.12073)).

None of these is a tight k = 3 constant against the realized top-3. This is a search finding, not a priority claim. The novelty gate re-audit before publishing still applies.

## Files (all in audit-opus/)
iv_lower.py (interval certificates + independent c*), attack2.py (+ attack2_small.log, attack2_blocks.log), test_sec4_exact.py (+ log), test_sec4.py (float version, superseded: cancellation), test_sec5.py, test_poisson4.py.
