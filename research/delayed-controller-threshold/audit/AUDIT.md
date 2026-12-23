SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

> *Notes added for this page. The extension named at the end is now [crossing-time.md](../crossing-time.md), and item 4 of CONJECTURES.md was dropped, as it is proved there. A second report, by another AI referee, is summarised in [SECOND-READING.md](SECOND-READING.md).*

Read: proof.md sha256 5c3785217847fa040bda497cbea4e2f361402ba8d709293a9391b8736ed8746a, RESULT.md, the working notes, CONJECTURES.md, all programs and logs; the source, arXiv:2508.07268 (PDF, pdftotext).
Conjecture 3.3 is proved in full. No fix below touches the proof of it. Fix 1 corrects a false remark (as literally stated); Fixes 2-7 are scope and wording.

## Required fixes

Fix 1 (proof.md, end of Section 3). Proposition 5.3 (iii) of the source says z(t;w) < z(t;w') "(t > 0)" for z = 1/(1-u). After the larger solution has crossed, 1/(1-u) is negative, or z no longer exists, so the literal statement fails
(b=2, w=0.5, w'=0.9, t=3: z(w) > 0 > z(w')). It is true while both exist.
Old: `Theorems 1-3 prove Conjecture 3.3 completely, so Proposition 5.3 of the paper (blow-up of z = 1/(1-u)) holds without assumption.`
New: `Theorems 1-3 prove Conjecture 3.3 completely, so Proposition 5.3 of the paper (blow-up of z = 1/(1-u)) holds without assumption, where its first comparison, z(t;w) < z(t;w') for w < w', is read for t < T*(w') if w' > g (z(t;w') blows up at T*(w'), and 1/(1-u) is negative after it) and for all t > 0 if w' <= g.`

Fix 2 (proof.md). The example shows that the hypothesis cannot simply be dropped, not that every non-monotone history fails.
Old: `**Proposition 9 (the history must be monotone).**`
New: `**Proposition 9 (the monotonicity of the history cannot be dropped).**`

Fix 3 (RESULT.md, item 8).
Old: `8. The history must be monotone: for beta = 2 an explicit spiked history overshoots at w = 5/3, not at 14/5, again at 4 (check_history.py, exact).`
New: `8. The hypothesis that the history is non-increasing cannot be dropped: for beta = 2 an explicit spiked history overshoots at w = 5/3, not at 14/5, again at 4 (check_history.py, exact).`

Fix 4 (RESULT.md, item 6). State the hypotheses.
Old: `6. General feedback F (Theorem 8): threshold and order for every non-decreasing F and every non-increasing positive history;`
New: `6. General feedback F (Theorem 8): threshold and order for every continuous non-decreasing F with F(0) = 0 and F > 0 on (0,oo), and every continuous non-increasing positive history;`

Fix 5 (proof.md, Theorem 8(a)). w = 0 never overshoots, and g = 0 is allowed.
Old: `(a) There is g in [0,oo) such that w overshoots iff w > g.`
New: `(a) There is g in [0,oo) such that a gain w > 0 overshoots iff w > g.`

Fix 6 (proof.md, proof of Theorem 8(d)). The iterates have v_n = 0 and p_n = oo for t > n, where e_2(v_n)p_n has to be given a meaning.
Old: `The iterates p_n of N_{F_2} from p_0 = oo`
New: `(Where a curve is 0 put e_2(0) = lim_{x->0} e_2(x), in (0,oo] since e_2 is positive and non-increasing; so e_2 p = oo there, the exponential is 0, and the comparison still holds.) The iterates p_n of N_{F_2} from p_0 = oo`

Fix 7 (proof.md, Setting).
Old: `All three are proved here for every b >= 1 (Theorems 2 and 3).`
New: `All three are proved here for every b >= 1 (Theorems 1, 2 and 3).`

Optional: RESULT.md, "This replaces the paper's fit 1-0.79 beta^-0.94": the paper gives the fit for beta in [4,100] only, as a practical estimate; say so.
Optional: "items 7 and 9 rest on that one integrator" may now be updated: item 7 has a second rigorous proof by a different method (env.cpp here), item 9 a second, non-rigorous, confirmation (t4.cpp).

## Status, claim by claim
| Claim | Status |
|---|---|
| (i) | proved, on paper |
| (ii) | proved, on paper |
| (3.7), all t > 0 | proved, on paper |
| (3.9), all t > 0 | proved, on paper |
| Theorem 4 (a),(b),(c), Corollary 5 | proved, on paper |
| Proposition 5b (b = 6) | proved, computer-assisted; I checked the formulas and the integrator, reran it, and confirmed both numbers in quad precision |
| Theorem 7, b >= 2, both bounds | proved, on paper |
| Theorem 7 on [1,3/2] and [3/2,2] | proved, computer-assisted; certified a second time by my own method, all 900 cells |
| Theorem 8 (a),(b),(c) | proved |
| Theorem 8 (d) | proved; convention at v = 0 missing, text in Fix 6 |
| Proposition 9 | proved, exact arithmetic; recomputed with my own Fractions program |

## 1. The statement
- (3.3) is u' = w0|1-u(t-1)|^beta for t > 1, u = w0 t on [0,1], 0 < w0 < 1: absolute value, not a signed power. s = t/tau, w0 = tau v0/l. With v = 1 on [-1,0], (1) gives v' = -w on (0,1], so it is exactly the source's model. The restriction beta >= 1, w0 in (0,1) is the source's.
- Conjecture 3.3 (i): u<1 on [0,T*), =1 at T*, >1 for every t > T*. (ii): w0 in (0,g], u<1 for t >= 0, u -> 1. (3.7): strict, every t > 0, all pairs in (0,1). (3.9): strict, every t > 0. (iii) means both. The quotations in the working notes are accurate and the proof gives
  these quantifiers. Nothing is lost by reading "t > 0" as all times: for beta > 1 u itself stays finite for ever. The blow-up of Section 5 is that of z = 1/(1-u), at T*, hence Fix 1.

## 2. Theorem 1 (checked line by line)
- v_i strictly decreasing on [0,T_i+1): needs v_i(t-1) > 0, true there, and psi > 0. v_i' = 0 only at T_i+1, where the level l_i is excluded. If T_i = oo, G_i(L) = 0 forces L = 0.
- "Largest level with equality": {S_1 >= S_2} is relatively closed in (max l,1] and does not contain 1; its supremum is attained, with equality there. x0 as a mere limit (x0 = max l) is not a case; that limit is used only, and correctly, for l_2 <= l_1.
- At x = 1: S_i = G_i(psi(-1)), strict. (2) with y = 1 gives t_2(x0) < t_1(x0) from strictness on (x0,1].
- t_1(x0) <= 1 uses psi non-increasing; t_1(x0) > 1 uses (2) between x0 and y = H_1(x0) in (x0,1), a level of v_2 since y > x0 > l_2. Both give H_2 >= H_1 > 0. Only G_1 has to be monotone.
- Crossing, l_2 <= l_1, (a), (b), (c): correct, including t = T_2+1 (the weak chain, strict because v_1(t) > l_1) and t = T_1+1 (strict because v_2 has fallen below l_2). (c) starts at t = T_1+1, where v_1-v_2 > 0. No constancy of psi is used.
## 3. Theorem 2
- Lemma 1: q(0+) = w, q continuous on (0,T); at t = 1 q = w v(0)^b/v(1) from both sides. Fine.
- Lemma 2 recomputed: v(1+s) = (1-ws)^B/B, v(2) = B^{-B-1}, the integral is B^{-b}(1-B^{-N})/N, N = B^2-B+1. No overshoot would need B^{2-N} > B-1; at B = 2 this is 1/2 > 1, false. The sign is right.
- Openness, up-set, g(1) = 1/e (half-step bound, liminf q > 0 and finite): correct. (F2) on [0,1) uses v = 1 on [-1,0] and is correct.
## 4. Lemmas 3, 4, Theorem 3
- Lemma 3 at t = 0 gives w int_{-1}^oo v^b = 1; both directions correct for t-1 < 0.
- Lemma 4: p_1 = 1/(1-t) on [0,1); the induction (v_n > 0 before n, 0 from n on) is right; p_n is bounded on compact parts of [0,m) for n >= m, so dominated and then monotone convergence apply; p > 0 because a q from Lemma 1 exists. p(0) = g exactly: p(0) is itself a
  non-overshooting gain and dominates all of them.
- Theorem 3: strict on [0,1) too, since int_{t-1}^{t-1+s} q_b > 0 for s > 1-t.
## 5. Late times
- Lemma 5: levels of z_1, z_2 with A_1 < A_2, D strictly increasing downwards, one sign change of y at t*, y' > 0 on (t*,t*+1) and < 0 after, k < 1. All correct. (z_2(t+h) is defined on the window because t*+h > 0.) I consider this step safe.
- Lemma 6: correct with t0 >= 1 and for discontinuous earlier histories. Theorem 4(b): every bound under (5) rechecked. 4(c): the constants 1/2, 1/4 and the window [t0+1,t0+2] are right. Corollary 5: right, also at b = 1. Prop. 5b: both tail sums rederived.
## 6. Theorem 7
- The whole chain was rederived by hand and is right: v(2), v(3), 1/N - B^{1-B}/b - E B^{1-2B}, 0.4672, 1.37084, 0.3249, 84/243, 7/81, the bracket 1/7+1/3, the lower bound. All logarithmic derivatives are negative for B >= 3. Checked numerically on 2000 values 3 <= B < 63, and v(3), v(4), v(5) at w* for five b.
- certify_dde.py: read in full. Taylor coefficients at the centre are balls, the remainder uses coefficients over the whole element, the hull uses monotonicity after positivity is proved, and the window test is Lemma 6. The enclosures are rigorous. certify_bound.py covers [1,3/2] and [3/2,2] with contiguous exact rational cells; the first uses g(1) = 1/e. Rerun: same output.
- env.cpp (mine): step-function upper and lower envelopes with padded rounding, no series, no ball arithmetic; assumes only that libm pow is accurate to 1e-13. 400 of 400 and 500 of 500 cells certified on a grid of 4000 steps per unit; controls behave.
## 7. Theorem 8, Proposition 9
- (a)-(c) follow from Theorem 1 as stated; (b) constants 1/4, 3/4, 1/3 right; (d) see Fix 6. Prop. 9: v(3) = -0.0828 (5/3), v(1) = -1/5 (4), D = 0.018869, q <= 0.243, 3w v(3) = 0.340 (14/5).
## 8. My integrator
my.cpp: from (3.3), 113-bit floats, Taylor elements with the Euler recurrence for the power, mesh graded to 0, 1 and frac(T*), two meshes. Caution: I had read the author's programs before writing it; it shares no code or formula with them.
- g: 1.1: 0.46018003463681224240049; 1.2: 0.50330254406388467211829; 1.5: 0.58430926245358158589254; 2: 0.66292418154757051844521; 2.5: 0.71335600484769504140569; 2.7: 0.72919936922785594926002; 3: 0.74977345661680142700484; 4: 0.79998780464480202896382;
  5: 0.83333275714995160261245; 6: 0.85714283293819138032830; 7.3: 0.87951807195312016062728; 10: 0.90909090909088038543002. All eight values in RESULT.md agree to every digit printed there.
- (3.7): b = 1, 1.3, 2, 2.7, 5; 17 gains each, with gaps down to 1e-24 (at g +- 1e-20), t to 14 or |v| = 1e8; 480,000 comparisons, none fails (absolute error between two meshes at most 1.5e-25; for the gap of 1e-24 at b = 1.3 the sign therefore rests on the two runs sharing one mesh); the smallest (v_w-v_w')/(w'-w) is 0.0017. One crossing each time.
- (3.9): neighbours 1.2/1.2001, 2/2.000001 and wider pairs, until v = 1e-22: 14,000 points, u and q both ordered. Log-concavity and q >= b q(t-1) hold.
- Regimes: double exponential at g; for w = 0.99 g the slope of v^{1-b}/((b-1)w) at t = 400 is 1.0067 (b=1.5), 1.0031 (2), 1.0000 (5); overshoot at g+1e-20.
- Theorem 1 in general form: 1500 random (G_1, G_2, psi), G_2 not monotone, 1301 with overshoot, no violation (floating point). Theorem 8(d): five pairs ordered.
## 9. Overclaims
RESULT.md separates paper proofs, computer-assisted proofs and evidence correctly. Its printed digits are right. Only Fixes 3 and 4 apply.

## Not checked
Prior work (as instructed). explore_fixedpoint.py, check_claims.py and check_general.py were read, not rerun. The journal version of the source was not compared. 
Reruns in a scratch copy: certify_bound.py, check_history.py, check_threshold.py all pass with the same output. certify_dde.py was used through them; its bisection main was not rerun, its digits were checked with my.cpp.
New result: crossing-time.md (unrefereed) proves item 4 of CONJECTURES.md, T*(w) = log_b log(1/(w-g)) + O(1), with the exact constant structure.
