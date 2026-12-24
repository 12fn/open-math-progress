# Referee report

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *It is an edited copy: only paths, mentions of working files and process details were changed, and this heading was added. Of the referee's programs, eight are published in `checks/`, with assertions added: `r_lemma1` is `referee_lemma1.py`, `r_thmA` is `referee_ratio_rule.py`, `r_common` is `referee_common.py`, `r_thresh` is `referee_thresholds.py`, `r_frailty` is `referee_frailty.py` (it now has a pass or fail), `r_slopes_sym` is `referee_slopes_identities.py`, `r_slopes_num` is `referee_slopes_numeric.py`, `r_interval` is `referee_intervals.py`. The search program `r_attack` is not published. The three planted errors that were "not caught" are caught by the present versions of our programs; `verify.sh` tests this. The present proof.md says "paces" for "slopes" and is set in other notation (theta for th, kappa for kap).*

**SOUND WITH FIXES**

Every theorem is correct as intended. No proof step is wrong. The fixes are one missing half-sentence of proof (F1), missing hypotheses (F2, F4, F5) and wording.
Referee: Claude Opus. No web, no Lean; the source paper was not read. Nothing here says whether the results are new.

| Item | Verdict |
|---|---|
| Facts (a)-(d) on T | Correct |
| Lemma 1 | Correct. Its proof gives a stronger, signed form that Theorem B needs (F1) |
| Theorem A | Correct, for signed finite P, for any real c, and for atoms at c |
| Theorem B, T <= 2(n-1) | Correct |
| Theorem B, "at most n-1 falling stretches" | True, but does not follow from T <= 2(n-1) alone when lam(0) > 0 (F1) |
| Listed baselines, Makeham term | All satisfy the hypothesis |
| Sharpness, all n and a > 0 | Correct; reached numerically for n = 3, 4, 5, 6 |
| 4.1, closed form, "no ratio is safe" | Correct for shares at z = 0 only. Conversion for a start at age 0 is missing (F2) |
| 4.2, both constants, best possible | Correct, and valid for any starting age |
| 4.3 | Correct. The text wrongly suggests it is sharp for n = 2 (F3) |
| General frailty remark | Proved; state y > c = inf supp p (F5). It is sufficient, not necessary |
| Theorem C (5.1-5.4) | Correct for 0 < b_1 < b_2; positivity is never stated (F4) |
| 5.5 construction, all n | Correct; 8 turns certified independently for n = 3 |
| Conjecture 4(n-1), n = 3 | Survives a different attack. Still unproved |
| Odd counts | Explained: their time window ends inside the last falling stretch (F6) |

## Required fixes (old -> new)

**F1. proof.md, section 1.** Theorem B's "at most n-1 falling stretches" needs signs. T <= 2n-2 alone allows n falling and n-1 rising stretches if the rate starts by falling, which does happen for lam = 1+bz (about 78% of my samples with lam(0) > 0).
- OLD: `This gives m+1 ordered pairs with alternating increments, so T(rho) >= m. QED`
- NEW: `This gives m+1 ordered pairs with alternating increments, so T(rho) >= m. The j-th pair for rho has the same sign as the j-th pair for F/G, so also: an alternating chain for F/G never has more rising (or falling) pairs than some alternating chain for f/g ("signed form"). QED`

Section 2, end of proof.
- OLD: `Use (b) and (c). QED`
- NEW: `Use (b) and (c). By the signed form, and because z = N/y reverses the order, the number of falling pairs in an alternating chain for LP/LQ is at most the largest number of rising pairs in one for P[c,y]/Q[c,y]. QED`

Section 3, proof of Theorem B.
- OLD: `the pairs are ordered, so there are at most n-1 increasing pairs.`
- NEW: `the pairs are ordered, so there are at most n-1 increasing pairs; by the signed form of Theorem A the rate has at most n-1 falling stretches in z.`

**F2. proof.md, section 0** (needed by all share thresholds in section 4 and by RESULT item 3). Add after `(If the group rates are written th_i e^(bt) with z = e^(bt), read th_i/b for th_i.)`:
- NEW: `The p_i are the shares at z = 0. For Gompertz with lam = bz that is time minus infinity, not age 0. If the population starts at z = z_0 > 0 with shares pi_i, then p_i is proportional to pi_i e^(th_i z_0). With z = e^(b x), x = age, z_0 = 1 and th_i = (rate of group i at age 0)/b, so p_i is proportional to pi_i e^(th_i). Upper bounds on turns, 4.2 and 4.3 stay valid after a start at z_0 (4.3 with these p_i). For lam = z^a started at z = 0 (Weibull) and for lam = 1 + bz, the p_i are the shares at age 0.`

Section 4.1, add after the bold Gompertz criterion:
- NEW: `Here p_1, p_2 are the shares at z = 0 and the statement is about all z > 0. For a start at z_0 with shares pi_1, pi_2, put Y_0 = pi_1/pi_2 (units th_2 - th_1 = 1): there is no falling stretch after the start iff ln(pi_2/pi_1) + z_0 <= Psi(max(Y*, Y_0)).`

Putting age-0 shares straight into the printed formula gave the wrong answer in 2,976 of 20,000 random cases; the rule above was right in all but 2, both within 0.0011 of the threshold (grid resolution).

RESULT.md item 3.
- OLD: `exactly when p_2 th_2/(p_1 th_1) <= exp(2(rho+1)/(rho-1)), rho = th_2/th_1.`
- NEW: `exactly when p_2 th_2/(p_1 th_1) <= exp(2(rho+1)/(rho-1)), rho = th_2/th_1, where p_1, p_2 are the shares at z = 0 (time minus infinity), not at age 0; proof.md section 0 gives the conversion p_i ~ pi_i e^(th_i).`

**F3. proof.md 4.3 title.**
- OLD: `(Gompertz, any n; not claimed sharp for n >= 3).`
- NEW: `(Gompertz, any n; not sharp for n = 2, where 4.1 is larger by the factor exp(3 theta)/(1+theta), theta = 1/(rho-1); sharpness for n >= 3 not studied).`

At rho = 2 that factor is about 10. RESULT.md, OLD: `Also a sufficient condition on shares (4.3), not claimed sharp.` NEW: `Also a sufficient condition on shares (4.3), not sharp for n = 2.`

**F4. proof.md section 5, first line.**
- OLD: `Rates h_i = a_i e^(b_i t), survival p_i exp(-h_i/b_i), all b_i distinct, mu = population rate.`
- NEW: `Rates h_i = a_i e^(b_i t) with a_i > 0, b_i > 0, all b_i distinct; survival p_i exp(-h_i/b_i), p_i > 0 (weights at t = -infinity; for a start at t = 0 with shares pi_i, p_i = pi_i e^(a_i/b_i)); mu = population rate.`

Same section, OLD: `**Theorem C. Two groups with b_1 < b_2:` NEW: `**Theorem C. Two groups with 0 < b_1 < b_2 (equal slopes: Theorem B, at most 2 turns):`
In 5.5, OLD: `**For any b_1 < ... < b_n` NEW: `**For any 0 < b_1 < ... < b_n`
RESULT.md items 5 and 6: OLD `for all parameters` NEW `for all positive parameters`; OLD `for any prescribed distinct slopes` NEW `for any prescribed distinct positive slopes`.

**F5. proof.md section 3, last paragraph.**
- OLD: `T(rate) <= T(y F(y)/J(y)), J(y) = int_0^y F. In particular **the rate never falls if J(y) is log-concave as a function of log y**.`
- NEW: `T(rate) <= T(y F(y)/J(y) on y > c), J(y) = int_0^y F, c = inf supp p. In particular **the Gompertz rate never falls if J(y) is log-concave as a function of log y on y > c** (y F/J is d ln J/d ln y, so it is nonincreasing; then T = 0, and the rate starts from 0). This is sufficient, not necessary: no law with an atom above c satisfies it, nor any law with an atom at 0 except the point mass there.`

**F6. RESULT.md.**
- OLD: `The true count is even; I take these to be grid-edge effects and did not trace them.`
- NEW: `The true count is even. In all 3 odd cases that a referee's rerun produced, the time window ended inside the last falling stretch (slopes within 11% of each other, window stopped at rate level about 10^5); a longer window gives 4, 4 and 6.`

**F7. proof.md 2, clumsy hypothesis.** OLD: `Q((c,y]) + Q({c}) > 0 for every y > c` NEW: `Q([c,y]) > 0 for every y > c`

**F8. Wording.**
- proof.md, line 3, add: `Everything below is about a mathematical model. Nothing is claimed about real populations, and nothing here is medical or actuarial advice.`
- proof.md 4.1, OLD: `So **no ratio rho > 1 is safe for all shares**: the "largest safe ratio" is 1.` NEW: `So **no ratio rho > 1 rules out a falling stretch for all shares**.`
- RESULT.md item 3, OLD: `So no ratio above 1 is safe for all shares.` NEW: `So no ratio above 1 rules out a turn for all shares.`
- proof.md 5.5 and RESULT.md item 5, the example is now called `the example below` / `a two-group example`.
- CONJECTURES.md 2, OLD: `with a common baseline,` NEW: `with a common baseline as in Theorem B,` (false for arbitrary baselines, which can wiggle).
- No "first" and no claim that the source authors erred was found. Keep RESULT.md's caution on that.

## What was checked by hand
- **Lemma 1.** Both identities for X; (i) and (ii); the y_j lie in disjoint open intervals, so they are strictly ordered; one pair comes from (c, y_0] and one from each [y_(j-1), y_j], m+1 in all; shared end points are allowed by the definition. Jumps in rho do no harm, since only a.e. differentiability of F/G is used. An atom at c must sit in f_0, g_0, as the text does. If one instead lets G(c+) > 0 in the Lemma, it is false (20,906 of 50,000 random cases), so "F = int_c f, G = int_c g" must stay.
- **Theorem A.** y = N/z gives exactly the stated quotient (y^N cancels); y > c iff z < N/c for c > 0; 1+s <= e^s gives domination, also for negative x; each fixed z is in the domain for large N; T(f) <= liminf uses finitely many points only.
- **Theorem B.** Q = (sum p_i delta_(th_i)) * kap has transform M/lam. n pieces and n-1 jumps give at most n-1 rising pairs and 2n-1 pairs. Baselines: z^a (density u^(a-1)/Gamma(a)); B+bz (density e^(-uB/b)/b), which is Gompertz started at age 0; (alpha^2+2 beta z)^(1/2) with alpha >= 0, beta > 0 (density proportional to u^(-1/2) e^(-alpha^2 u/(2 beta))); constant (kap = delta_0). A Makeham term cancels from the weights. The rate bound in 4.2 then refers to the rate without that term.
- **Sharpness.** All exponents, the constants 1/(en) and 3e, the ordering of points, and the gap a(1-eta).
- **Section 4.** Psi, its convexity in ln Y, the root, the closed form, the remark on z <= 0; the two minima in 4.2; in 4.3 the chord bound, Jensen, monotonicity of (rho-x)/(rho-1-x), the minimum at B = k/(1+k).
- **Theorem C.** Every line. Boundaries: m = 2 (E_2 = 4R^2; the lower bound for B_2 is 1+2v+2v^2; 2(m-1)^2 >= m holds with equality); R = 1/8 (discriminant 0, double root at s = 1.4, outside); p = 0; q = 2p and q = 3p (A_1 >= v). At -infinity and +infinity Phi -> infinity; at t_0 mu' > 0. Equal a only moves t_0. A harmless 4v^2 is dropped in B_2.
- **5.5.** Induction on the envelope, no switch at 0, strict fall at each switch, rises at both ends, K -> infinity.

## My programs (written before theirs were opened)
| Program | Result |
|---|---|
| r_lemma1 (exact fractions) | 300,000 step functions: 0 violations, unsigned or signed. N-fold chain, N <= 12: 4,000 cases, 0 violations |
| r_thmA (60 digits) | 1,500 cases, signed P, c = -3, 0, 2 and wide spacings: 0 violations |
| r_common | 40,000 mixtures, n = 2..6, four baseline types: never above 2(n-1) turns or n-1 falls. theta = L^i gives exactly 2(n-1) for n = 3..6, a = 0.2, 0.5, 1, 2.5, 5 |
| r_thresh | 4.1: 4,000 random (rho, a), 0.001 either side, 0 mismatches. 4.2: 0 violations, falls seen within 0.5% and 0.012% of the two bounds. 4.3: 60,000 cases at the bound, no fall |
| r_frailty | gamma (0.3, 1, 5) and uniform ([0,1], [1,3], [1,1000]): criterion holds, rate rises. Two-point laws: criterion fails; rate falls in 3 of 4 cases |
| r_slopes_sym (sympy) | all identities of sections 4 and 5 true |
| r_slopes_num | the inequalities on dense grids including the boundaries; 60,000 two-group samples, at most 2 falls |
| r_interval (own integer interval arithmetic) | two-group example: 4 turns, all printed decimals right. Three groups, b = 1, 2, 3, K = 20000, eps = 1/20, 1/2000: 8 turns |
| r_attack (C) | see below |

**Search for a counterexample.** Method: write F = ln(sum w b h) - ln Var, and minimise |c| over levels c at which {F < c} has 2n-1 pieces; restarted evolution search with step control in t. n = 2: 2.7 million evaluations. n = 3: 42 million evaluations, 72,000 restarts, 8 minutes on 4 cores. No set of 2n-1 pieces was found, and not at any level c either, so there was not even a near miss. This is floating-point evidence, not proof. The search box was slope gaps e^-5 to e^4 and log-levels -2 to 16.

One bug of my own, fixed: an unsorted grid in r_lemma1 first showed 592 false violations.

## Planted errors
Theirs (all five pass unmodified in a scratch copy; shortened run times for two):
- Caught: check_common (variance x1.1; Psi constant), check_def (missing /rho), check_slopes (E_1 coefficient), check_slopes_def (missing /b).
- **Not caught:** check_slopes with b_i dropped from the slope formula used for counting; check_thresholds_def with 4 replaced by 4.2 in the bound; check_thresholds_def with b_2 dropped from Phi. My programs cover all three points. RESULT.md should not lean on the "convexity" check alone.

Mine: caught in r_lemma1, r_thmA, r_common, r_thresh, r_slopes_num, r_slopes_sym, r_interval, r_attack. r_frailty prints patterns with no pass/fail; the planted error shows only by reading them.

RESULT.md's table should say that baselines 1+bz and linear rate were never tested by the author's programs (r_common now does).

## Related known results (from memory, not looked up)
- Monotone l'Hospital rules: Gromov's lemma (Cheeger-Gromov-Taylor); Anderson-Vamanamurthy-Vuorinen; Pinelis's l'Hospital-type rules, which also treat oscillation patterns. **Lemma 1 is probably routine next to Pinelis.**
- Ratios of power series: Biernacki-Krzyz; later unimodal versions by Yang, Chu, Wang. Ratios of Laplace transforms: Yang-Tian (monotone and unimodal cases). **Theorem A with T <= 1 is probably known.**
- Karlin's total positivity and variation diminishing, Schoenberg, Descartes' rule for Laplace transforms. These bound the crossings of each level, which gives T <= 1 results but not directly T <= m for m >= 2.
- Post-Widder inversion (the N-fold integral limit).
- Mixture failure rates: Glaser; Gurland-Sethuraman; Block-Savits and co-authors; Vaupel-Yashin; Finkelstein.
- Davenport-Schinzel sequences (order 2 gives at most 2n-1 envelope pieces, which matches 5.5).

## Not checked
Novelty; the source paper; the counts "240,000", "210,000", "102,241" in RESULT.md and CONJECTURES.md (seed and run time not recorded; my 300 s rerun gave the same picture, maximum 4 and 8); n >= 4 with different slopes.
