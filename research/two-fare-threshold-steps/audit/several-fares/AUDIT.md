SOUND WITH FIXES

*This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

# Audit of several-fares.md, Theorem E (independent AI referee, 23 Dec 2026)

**Verdict.** I tried to break Theorem E and could not. (i) and (ii) follow from the written argument for all k >= 2, all rates > 0 and all p_1 > ... > p_k > 0. The fixes are one missing caveat and wording; no step of the proof has to be changed. No human has read this.

## 1. Hand check
**Setting.** With Psi(D) = sum lam_i (p_i - D)^+, D_n' = Psi(D_n) - Psi(D_{n-1}), Psi(D_0) = 0. The Section 1 argument carries over: F has slope in [lam_1, L_k] on [-d, inf), which gives D_n < p_1, D_n' > 0 for t > 0, D_n < D_{n-1}, limit p_1. So there is exactly one zero for each fare j >= 2, T^{j+1}_n < T^j_n, and T^j_n increases in n. u_n <= g+ iff t >= T^{j+1}_n is right also for n = 0 and for j = k (D_n >= 0 always). F = phi on [-g-, g+] and F >= phi on all of R: checked term by term ((u+c)^+ - c >= u for higher fares, >= 0 for lower ones). F increasing is the only other property used outside [-g-, g+], and it holds.

**Lemma E1.** Correct. Lower bounds on bounded ranges need only one positive continuous term on a compact set; s = 0 is harmless since i >= 1, and mu >= 1 since l >= 1. For large nu: s <= kap nu/y, i_0 = (nu - ys)/(y-1) >= (1-kap)nu/(y-1), and at i_0 + O(sqrt nu) the mean and the index are both between c nu and C nu, uniformly in s; (nu-s)/(s+i) >= (1-kap/y)nu/(C nu). About 2 sqrt(nu) terms of size c nu^{-1/2}. The second sum is the same. kap = 0 gives Lemma 2.3. n = 0 gives the value 1 (Lemma 2.2), so sigma' <= 1.

**Upper bound.** kap = L_j/a_{j+1} < 1, always (logarithmic mean). Part (a) of Prop. 2.4 uses only C1, C2, l, never the initial or boundary data; the exponentials cancel and leave exactly the stated condition with (g+, g-, sigma) for (q, d, sigma0). (A): the rewriting is right (derived again, and checked to 58 digits); ys = L_j T^{j+1}_n <= kap(n+l') <= kap nu, so s < nu, hence n + l - at > 0 and the point is in the positive branch. (B) holds for all n, t >= 0, so it does not matter whether T^{j-1}_n lies before or after the zero of ub_n. Comparison: n = 0 uses g- <= d. On [T^{j+1}_n, T^{j-1}_n] the bracket is >= 0 in both cases (u_{n-1} >= -g- and < -g-), and the claim at n-1 is needed only at times t >= T^{j+1}_n >= T^{j+1}_{n-1}, where it is available. For j = 2 the interval is [T^3_n, inf) and nothing is missing.

**Lower bound.** Part (a) again depends on C1, C2, l only and gives the stated condition. (A') correct, for all t >= 0. (B'): t >= T^{j-1}_n gives n <= a_{j-1}t + l' <= kap'(L_{j-1}t + xl) = kap' x mu; the two parts of the choice of kap' and l >= 2l'/x are each used once. Then n < mu, so the point is in the negative branch; the case at + l < n occurs only for t < T^{j-1}_n, where (B') is not claimed. Comparison: here only F(u_{n-1}) >= phi(u_{n-1}) is needed, true everywhere. The conclusion covers t <= T^{j+1}_n too, since u_n >= g+ > 0 there.

**Independence of the inductions.** True. The upper bound for j uses only the upper bound for j+1, the lower bound for j only the lower bound for j-1. sigma and sigma' do not depend on l, and the conditions on l are closed upwards, so one l serves for both.

**Step widths.** Cor. 2.6 holds where t >= T^{j+1}_n. (2.7) is not needed for (ii). On a compact window, for N large, T^{j+1}_{N+i} < delta_j N + t < T^{j-1}_{N+i-1}; then u_{N+i-1}, u_{N+i} are both in [-g-, g+] and the phi-equation holds on the whole window, which is all that Arzela-Ascoli and the passage to the limit use. The limits lie in S for the rates (L_{j-1}, lam_j). I read Lemmas 3.1 (i),(ii), 4.1, 4.2, Prop. 5.1, Lemma 5.2: they concern elements of S (all j in Z, all t in R) and use no initial value, no n = 0 and no far field of the dynamic programme. The proof of Theorem 1 (ii) then applies.

**Special cases.** k = 2 gives Theorem 1 (kap = 0, sigma = sigma0; the lower constant is slightly worse, sigma'(1/2) in place of 1). Equal neighbouring rates: nothing special. lam_j very small or large: true, but not uniform (rho -> 1 as lam_j/L_{j-1} -> 0, and the condition on l contains 1/(1-rho)).
**Nearly equal fares: the theorem is true but not uniform, and the text does not say so clearly.** See Fix 1. The l of the proof grows like gap^{-2}. It is not useless: in the numbers the delay grows only like log(1/gap).

## 2. Own program
dp.cpp (this folder): fixed point, 704 fractional bits, D_n itself; Taylor series on each piece where the equation is linear, stopped at the rounding level, with every crossing D_n = p_j located by Newton's method and made a step point. There is no step-size error. A 320-bit and a 704-bit run with different steps agree to 3e-91; T_1 = log(3)/2 for (1,1;2,1), and 1e4*(T_100 - T_99 - delta) = 5.313 as in RESULT.md. Order T^{j+1}_n < T^j_n and monotonicity in n hold in all runs.

Width T^j_n - T^j_{n-1} minus delta_j:

| lam; p | fare | delta_j | n=50 | n=200 | n=1000 |
|---|---|---|---|---|---|
| 1,1,1; 4,2,1 | 2 | 0.693147 | -1.9e-3 | -2.8e-4 | -1.7e-5 |
| | 3 | 0.405465 | +1.7e-4 | +1.1e-4 | +1.1e-5 |
| 1,2,1/2; 3,2,1 | 2 | 0.549306 | +1.6e-3 | +1.5e-4 | +7.0e-6 |
| | 3 | 0.308301 | +2.7e-4 | +1.5e-4 | +2.9e-5 |
| 1,1,1; 10,9,1 | 2 | 0.693147 | +1.3e-2 | +1.8e-3 | +1.1e-4 |
| | 3 | 0.405465 | -1.4e-2 | -2.7e-3 | -2.2e-4 |
| 1,1/10,3; 3,2,1 | 2 | 0.953102 | +1.3e-3 | +4.4e-4 | +1.1e-4 |
| | 3 | 0.438559 | -1.5e-4 | -1.2e-5 | -4.8e-7 |
| 1/2,1,3/10,2; 10,5,4,1 | 2 | 1.098612 | -2.5e-3 | -2.7e-4 | -1.3e-5 |
|  | 3 | 0.607739 | +2.0e-2 | +6.4e-3 | +1.0e-3 |
|  | 4 | 0.373607 | -3.3e-3 | -3.9e-4 | -2.0e-5 |
| 1,2,1,3,2; 20,12,7,3,1 | 2 | 0.549306 | +3.5e-4 | +2.6e-5 | +1.1e-6 |
|  | 3 | 0.287682 | -7.2e-4 | -1.9e-4 | -2.1e-5 |
|  | 4 | 0.186539 | -1.6e-3 | -2.2e-4 | -1.3e-5 |
|  | 5 | 0.125657 | -2.5e-3 | -5.8e-4 | -6.5e-5 |
| 1,2,2; 4, 2+1e-6, 2 | 2 | 0.549306 | -5.1e-2 | -3.7e-3 | -1.6e-4 |
| | 3 | 0.255413 | +4.9e-2 | +8.1e-3 | +6.9e-4 |
| 1,2,2; 4, 2+1e-12, 2 | 2 | 0.549306 | **-1.47e-1** | -9.8e-3 | -4.1e-4 |
| | 3 | 0.255413 | **+1.47e-1** | +1.7e-2 | +1.6e-3 |

In the last instance the widths at n = 50 are 0.40274 and 0.40265, next to log(5)/4 = 0.40236, the value for the two fares merged into one; they separate between about n = 60 and n = 120. max |T^j_n - delta_j n| up to n = 1000 is 10.4 for gap 1e-6 and 18.9 for gap 1e-12.

The claim in "Numbers" of 6.4e-3 at n = 200 (1/2,1,3/10,2; 10,5,4,1; fare 3) is confirmed (6.39e-3). At n = 2000 I get +3.80e-04 for fare 3 (text: 3.8e-4). This run was stopped after fares 3 and 4 had reached n = 2000 and fare 2 n = 1122.

**Explicit bounds** (sand.py, own code; constants of the text, sigma and sigma' as 0.99 times a scanned minimum, not a proved infimum): ul_n <= u_n <= ub_n at all grid points with t >= T^{j+1}_n, all j, 0 <= n <= N, 61 times:
- lam = 1,3,12; p = 3,2,1; N = 700: 76,051 points, 14,893 of them with u_n < -g-; no violation. l = 420, 149 (upper, fares 2, 3), 18, 91 (lower).
- lam = 1,2,6,18; p = 9,6,4,3/2; N = 600: 95,355 points, 40,817 with u_n < -g-; no violation. l = 1094, 1094, 69 (upper), 80, 292, 1305 (lower). Where l > N only one sign branch of that bound was met.
Also asserted there: T^j_n in [delta_j(n-l), delta_j(n+l)], (A) at every T^{j+1}_n with n + l - at > 0, (B), (A'), (B') at every T^{j-1}_n with at + l > n. The four rewritings against the definitions of Props. 2.4, 2.5 (ident.py, 60 digits, 12 parameter points): largest relative deviation 3.2e-59.

## 3. The source (arXiv:2403.11443v2, fetched once)
**The conjecture is printed for two classes only.** Model, pp. 1-2: "this is the continuous-time dynamic yield management problem with two customer classes, stationary arrival rates, and a finite horizon." P. 2: "Hodge (2008) conjectures that theta(t) behaves linearly (that is, the function's step widths converge to a finite positive constant) as t -> infinity." Pp. 18-19: "We conclude this work by conjecturing an even stronger statement: as t -> infinity, the step widths of the optimal threshold function theta(t) converge to a finite positive constant that depends on lambda_1 and lambda_2 but not on p_1 or p_2 (assuming p_1 > p_2 > 0)."
On more than two classes, Section 3 ("Suppose now that there are K > 2 distinct customer classes") only generalises the linear policies ("In this K-class setting, we propose a generalization of the beta-LT policy") and bounds their regret. Its condition L_j < beta_j < L_{j+1} is met by the slopes a_{j+1} of Theorem E. It says nothing about step widths of the optimal thresholds for K > 2; it only mentions "the optimal policy of Liang (1999)". So Theorem E must not be announced as "their conjecture for several fares". Hodge's thesis was not read.

## 4. Fixes (several-fares.md)
**The file changed while I was reading.** I read the first version in full; then it was replaced. I then read the new version in full too. The proof is the same; the additions (limit of D_n through G, acceptance rule, range of a_{j-1} and a_{j+1}, "l and l' are integers", source prints two fares only, index m for i, new numbers) are correct as mathematics and already settle my first points (integer l, undefined a_1 and a_{k+1}, acceptance rule, scope of the source). Old texts below are from the second version.

**Fix 1, required (nearly equal fares).** "Nothing is claimed uniformly in them" is true but hides that uniformity fails.
Old: `The O(1) and the speed of convergence do depend on the prices; nothing is claimed uniformly in them.`
New: `The O(1) and the speed of convergence do depend on the prices, and the statement is not uniform in them. For fixed n, D_n depends continuously on the prices, so as p_j - p_{j+1} -> 0 both T^j_n and T^{j+1}_n tend to the threshold time of the problem in which the two fares are merged, whose step widths tend to log(L_{j+1}/L_{j-1})/(lam_j + lam_{j+1}), a value strictly between delta_{j+1} and delta_j. So the limits n -> infinity and p_j - p_{j+1} -> 0 cannot be exchanged, and for nearly equal fares the widths delta_j and delta_{j+1} appear only for large n. In numerical runs the delay grows about like log(1/gap): for rates 1, 2, 2 and prices 4, 2+1e-12, 2 both widths at n = 50 are 0.4027, next to log(5)/4 = 0.4024, while at n = 1000 they are within 0.0017 of delta_2 = 0.5493 and delta_3 = 0.2554.`

**Fix 2, required (status line must be true).** The second version says "read line by line by two further AI referees in separate sessions". This audit was not finished then. The sentence is right only if one other referee has delivered a line-by-line report and this one is counted as the second. I have not seen the other report. If there is none:
Old: `read line by line by two further AI referees in separate sessions; no human has read it.`
New: `read line by line by one further AI referee in a separate session; no human has read it.`

**Fix 3, optional (reason for sigma' <= 1; end cases).**
Old: `sigma' = sigma'(kap') <= 1, l >= 2l'/x, sqrt(2 pi l) >=`
New: `sigma' = sigma'(kap') (<= 1, because n = 0 gives the value 1 by Lemma 2.2), l >= 2l'/x (no such condition if j = 2), sqrt(2 pi l) >=`

**Fix 4, optional (more evidence).**
Old: `That referee did not check the values for n = 2000.`
New: `That referee did not check the values for n = 2000. Another AI referee, with an own 704-bit program without step-size error, gets 6.39e-3 at n = 200 and 3.80e-4 at n = 2000 for that fare, agreement with delta_j in eight instances with three to five fares, and no violation of the explicit bounds at about 171,000 grid points in two instances (three and four fares; sigma and sigma' taken from a scan, not proved).`

**Fix 5, required (stale references).** The current CONJECTURES.md uses the label C2 for a different question (convergence of the offsets), so the title of several-fares.md now points to the wrong item.
Old: `# Several fares: step widths of every threshold (Conjecture C2 of CONJECTURES.md)`
New: `# Several fares: step widths of every threshold (Theorem E)`
RESULT.md, fact 6, says "read by two AI referees"; the remark in Fix 2 applies there as well. Its statement of the theorem is correct. Suggested addition after "whatever the prices": `(not uniformly: see the remark on nearly equal fares)`. The new C2 (offsets) is stated correctly as open; its evidence can be extended to n = 1000 or 2000 with tab.txt.

## 5. Not checked
Priority of the several-fares statement in the literature; Hodge's thesis; Section 6 and 7 of proof.md (not used by Theorem E); the claims in the second version's "Numbers" about the other machine (rates 1, 6, 30; 1072 points) and about RK4 rounding; sigma and sigma' as rigorous infima (only scanned; the proof needs only that they are positive). There are no Lean files for this statement.
