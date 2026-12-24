# Referee report

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *It is an edited copy: only paths, mentions of working files and notes on how the jobs were run were changed or removed. EXTENSION.md, by the same referee, is now part of [proof.md](../proof.md): E1 is section 7, E2 is section 8 and E3 is section 9. Conjecture 1 is Theorem F there. The certificate of the referee for the family $`N\ge 60`$ is published as `checks/family_certificate_3.py`, tidied; the other programs of the referee are not published. The checks of the page were changed after this report, and the planted error that was missed (item 10) is now caught.*

*Written by an AI referee (Claude) in a session of its own. It covers sections 1 to 6.*

**SOUND WITH FIXES**

I found no wrong step in any proof. One claim is not supported by the reason given (F1), one conjecture is now a theorem (F2), one number in CONJECTURES.md is out of date (F3); the rest is wording. The quoted step (M = 2) can be removed (EXTENSION.md, E1).

| Item | Verdict |
|---|---|
| Lemma 1 and consequence | Correct |
| Theorem A, "only if" | Correct |
| Theorem A, "if" | Correct; the quoted M = 2 theorem is no longer needed, see EXTENSION E1 |
| Table N = 3..59 | Correct, all 57 rows, own exact program |
| Family N >= 60 | Correct, re-proved by a different certificate |
| M > 3 by tiny centres | Correct |
| Lemma 2 | Correct |
| Theorem B | Correct. Its last sentence needs F1 |
| Theorem C | Correct, both cost conventions |
| Theorem D | Correct, including step 3 |
| 101-centre example | Correct: loss 4.0936385 % |
| Theorem E | Correct |
| Conjecture 1 | Proved in EXTENSION E2, unreviewed |

## Fixes

**F1 (required). "No N_0 for all rho".** The families of Theorem A let C grow with N. So Theorem A gives no uniform N_0 over (rho, C) together, but says nothing about C fixed, which is how the sentences read. The stronger statement is true (EXTENSION E3: M = 3, C = 7, workloads (1-1/N^2, 2, 2), every large N), but it needs that proof.

proof.md, Theorem B. Old: `By Theorem A no N_0 works for all rho, even with M = 3.`
New: `By Theorem A no N_0 works for all pairs (rho, C), even with M = 3.`

RESULT.md, item 2. Old: `By item 1 there is no N_0 good for all workloads. So "right for large N" is true with the network fixed, and false uniformly.`
New: `By item 1 there is no N_0 good for all pairs (workloads, C), even with three centres. So "right for large N" is true with workloads and C fixed, and false uniformly over them.`

If E3 is accepted after its own review, the sentence can instead say: `Even for M = 3 and C = 7 no N_0 works for all workloads.`

**F2 (required once E2 has been reviewed). Conjecture 1.** It follows from the concavity of two-centre throughput.
CONJECTURES.md, item 1. Old: `*Conjecture:* if all rho_i are equal, the balanced allocation is optimal and greedy finds it, for all N and C.`
New: `*Now proved (referee's EXTENSION, E2; to be reviewed; may be known):* if all rho_i are equal, the balanced allocation is optimal and greedy finds an optimal allocation, for all N and C.`
RESULT.md. Old: `- See CONJECTURES.md: greedy for equal workloads; the size of the largest loss.`
New: `- See CONJECTURES.md: the size of the largest loss.`
"Greedy finds an optimal allocation", not "greedy finds it": once every centre has N servers, extra servers go anywhere.

**F3 (required). Largest loss with three centres.** CONJECTURES.md, item 4. Old: `Largest loss seen with three centres by hill climbing: about 0.37 % at N = 3. An earlier search reached 0.564 %.`
New: `Largest loss seen with three centres: 0.71 % at N = 10, C = 7, workloads (4825, 9999, 10000), where greedy ends at (2,2,3) and (1,3,3) is better.`
(Exact fractions, every step strict: loss 0.7102 %, smallest step margin 4e-6. My search was short; larger values may exist.)

**F4 (recommended). Remove the quoted step.** After review of E1, put it in section 2.
proof.md. Old: `**M = 1** is trivial. **M = 2** is the theorem of Shanthikumar and Yao, cited from their abstract, not reproved. The "if" part of Theorem A rests on it for M = 2, N >= 3.`
New: `**M = 1** is trivial. **M = 2** is the theorem of Shanthikumar and Yao (abstract read). A proof, for any choice at ties, is given below.` (then E1 with its corollary)
RESULT.md. Old: `(M = 2 is the 1988 theorem, cited. N <= 2 is proved here.` New: `(M = 2 is the 1988 theorem; a proof is included. N <= 2 is proved here.` Also delete weak step 4: `4. M = 2 is quoted from an abstract.`
If E1 is not used, say that the quoted theorem is assumed to cover every choice at ties and all N.

**F5 (required, small). Heading of Theorem D.** Only a limit is proved; no network with loss 1/19 is shown.
Old: `## 5. Theorem D: greedy can lose 1/19, so no guarantee above 18/19 holds`
New: `## 5. Theorem D: the loss of greedy comes arbitrarily close to 1/19 (or exceeds it), so no guarantee above 18/19 holds`

**F6 (small). C >= M.** proof.md, section 0. Old: `Add the remaining C-M servers one at a time` New: `Add the remaining C-M servers (C >= M throughout) one at a time`

**F7 (small). Ties for N = 2.** Old: `Ties are between equal workloads and do not matter.` New: `Ties are between equal workloads, or occur when every centre has two servers, and do not matter.`

**F8 (small). Theorem B, "passes through all levels v in order"** has no reason given. Old: `so it passes through all levels v in order, and by the next step`
New: `so it passes through all levels v in order (when all of B has been upgraded, c_i - 1 < v' rho_i for every c_i >= 2, where v' > v is the new minimum, so c = base(v')), and by the next step`

**F9 (small). Theorem C.** RESULT.md, item 4. Old: `can miss the best profit by an unbounded factor, already with two centres of equal workload: ratio at least N(N-3)/(2(N-2)) at price 1/(N+1).`
New: `can miss the best profit by a factor that is unbounded as N grows, already with two centres of workload 1: ratio at least N(N-3)/(2(N-2)) at price 1/(N+1) for every server, N >= 4.`

**F10 (small). Numbers of certificate 1.** The smallest gap 5e-7 looks worrying but comes only from the stopping rule. Old (proof.md): `there every gap for N >= 400 is above 0.004.` New: `there every gap for N >= 400 is above 0.004. A third program (referee, exact polynomials in 1/N, no cells) gives gaps above 0.004 for all N >= 60.`

**F11 (small).** checks/check_limit_constants.py, docstring. Old: `s <= 12 term by term` New: `s <= 60 term by term`.

**F12.** `Read by its author only` in proof.md and RESULT.md needs changing after this review.

Wording otherwise good: the rule is defined in RESULT.md, "not advice for factories" is there, no use of "first" as a priority claim, no statement that the source authors were wrong, and the conjecture is said to be a conjecture. A summary that quotes item 2 must keep "workloads and C fixed".

## What was checked

**1. Lemma 1.** By hand. H is positive and log-concave as a convolution of positive log-concave sequences; H has zeros only with no other centre, treated apart. p_N against p_{N-1}: likelihood ratio nondecreasing on 0..N-1, plus an atom at N, so all tails for 1 <= t <= N are strictly larger, because p_{N-1}(0) > 0. A jump of r at t = N only is therefore enough: "not constant on 0..N" is the right condition. Consequence: r = ((c+1)/c)^{(n-c)^+} is nonconstant on 0..N iff c < N; for M = 1 directly.

**2. N = 2, M = 2.** N = 2 by hand. The rule starts at one server per centre and adds where TH rises most, as in the note's restatement; I did not see the source. Proof for M = 2 in EXTENSION E1: 1904 exact cases, greedy with all ties.

**3. Table.** Own exact convolution: 57 rows, greedy path strict at every step (smallest relative margin 2.2e-6), listed end points, alternative strictly better; the listed alternative is the true optimum for N <= 20. Global balance solved exactly with random routing (not cyclic) for N = 3, 4, 5, 6: same fractions as printed in RESULT.md. Largest loss in the table 0.17 %.

**4. Family.** (a) A_2/A_1 = 92.5/13 = 7.115 < 7.2, B_{s+1} = 9B_s + f_{1,2}(s+1). (b), (c), (d) and the server counts by hand. S <=_lr S_o and monotonicity in eps are right (the ratio of the two l laws is const^s). Certificate 1: lower sums use l at e0 and v at e1, upper sums the reverse, quotients nl/dh and nh/dl; correct. The cells come from bisection of [0,1/60], so there are no gaps. Tail: f_1 <= x^n, f_2 <= 2(y/2)^n for c >= 2; at eps = 1/60, x = 0.5455, y/2 = 0.6136 < 0.62; v_s in [0,1] needs integer N, which is the case. E(S_o-4)^+ = 0.70947 at 1/60.
Own certificate: truncate at s = 45, multiply by (1-5 eps)^45, so each J is a quotient of polynomials with rational coefficients; all Bernstein coefficients on [0,1/60] of the numerator of J_worse - J_better - 0.005 are positive, in one piece, for all nine inequalities; truncation error below 3.2e-4 per inequality. So all gaps exceed 0.0046.
Whole greedy path run exactly for N = 60 to 65, 67, 71, 80, 97: ends at (1,3,N-1), no tie occurred. Tie removal: right; finitely many strict inequalities for each N, and the rational function is not zero.

**5. M > 3.** Right. All other gains differ by O(delta) from their three-centre values, the tiny ones are O(delta^2), and each best gain is positive.

**6. Theorem B.** All expansions rederived: the N^{-2} coefficient beta(m-1), the (1-TH) formula for m = 1, sign of g, the case of all centres bottlenecks (H a polynomial), M = 1. For m = 1 there is only one bottleneck, and upgrading it raises v, a leading-order gain, so the exponentially small terms matter only when choosing which bottleneck stays last. Case kappa < 1+1/d: valid for any multiplicity of kappa, as it is the same for X and Y. kappa = 1+1/d: multiplicity differs by one, right.
Lemma 2 line by line: E I^2 = c-D(1+delta) from E[n g(n)] = a E[g(n+1); n < c]; E I(I-1)/2 = sum_k E(I-k)^+; strict because the k = c term is 0 < D; (*) follows with room delta(cD+D^2); c = 1 and t -> 1/d are covered since a-c < c/d < 1. Numerically phi_c < 0.57 for all c, d tried (d < 60, and c up to 1500).
Exact test: 2503 random networks (M = 2, 3, 4), N up to 140, all ties followed: greedy always optimal, no failure at any N, so this alone is a weak test. As a control, the table networks N = 3..11: greedy fails only at the listed N, and is optimal at all other N tried to 260.

**7. Theorem C.** By hand, both conventions. At N = 4 the bound is 1, at N = 3 it is 0; harmless.

**8. Theorem D.** Step 1 now follows from E2 for all s. The program argument is right too: numerators have degree at most 4, so the closed forms hold well before s = 8. Step 2: an early upgrade of the light centre is harmless, since step 4 needs only "light >= 2". Step 3: rederived; kappa_K/u_0 = (1+o(1))/(K sigma^2) for both kinds, d_0 enters both factors alike and leaves only O(K^{-2}); the total error is o(1/K) against 0.00051/(K sigma^2), so the sign is settled for large K, with no explicit K. N = floor(nu K) moves z_K by O(1/K) only. Direct check at (1; 3,...,3), own program: relative excess of the light gain over the heavy gain is 1.28e-3, 7.6e-4, 2.9e-4, 2.45e-4, 2.18e-4 at K = 100, 300, 1000, 3000, 10000 (limit 2.085e-4). The light centre wins at every K tried. Constants: 2.4687425, 2.4682278, nu = 5.3831227, L_4(19/6) = 5.3764237. Steps 4 and 5 correct; 4K+1 servers in all.
101 centres: own path (smallest relative margin 1.166e-5), light centre upgraded at (1; 3,...,3), end (2; 4^99, 3); final loss in exact integers 4.09363845659 %. R* = 3.167035, 1-3/R* = 0.052742 agree with CONJECTURES.md.

**9. Theorem E.** Every line. g_j > o_j gives c_j = g_j-1 >= o_j, which is what a_j < c_j/2 needs. i = j is covered: gain_j > 7/15 and gain_j <= 7/15 clash. The comparison N > T_o sum rho_i and "gain_i <= gain_j" are right. This was a hand check; I reran their program but wrote none of my own for it.

**10. Planted errors**. All 14 programs pass unchanged. 20 errors planted, at least one in each program: 19 caught. Not caught: leaving out the tail in family_certificate.py. That is expected, as the tail is about 1e-6 and only makes the bounds wider, but the program gives no warning.

**11. Conjecture 1.** Proved, EXTENSION E2.

**12. Wording.** See fixes.

**13. Theorems that may make parts routine (from memory, unverified, for the audit of prior work).**
- Shanthikumar and Yao 1987 (Management Science; concavity of throughput in servers) and 1988 (the source): may contain E1.
- Shanthikumar and Yao 1986-88, likelihood-ratio order and "equilibrium rate" comparison in closed product-form networks: Lemma 1.
- Dallery and Stecke 1990 (Oper. Res.), allocation of servers and workloads in closed networks: may contain E2.
- Yao and Shanthikumar, Schur concavity / majorization / arrangement orders for closed networks: E2.
- Stecke and Morin 1985, balanced workloads.
- Gordon 1990, Harrison 1985, partial-fraction forms of G(N); Reiser and Kobayashi generating functions; McKenna and Mitra asymptotic expansions: the expansions in Theorem B.
- Jagers and van Doorn; Harel and Zipkin; Harel: convexity of Erlang loss and delay formulas; Dyer and Proll 1977 and Weber 1980 on marginal allocation of servers: Lemma 2 and Theorem E.
- Fox 1966, greedy marginal allocation for concave functions; Boxma, Rinnooy Kan and van Vliet 1990, machine allocation in manufacturing networks.
- Gibbs conditioning / equivalence of ensembles with local limit theorems (Dobrushin and Tirozzi; Malyshev and Yakovlev; Fayolle and Lasgouttes): Theorem D, step 3; Whitt's fixed-population-mean method: the averaged model.

## Not checked
- The source paper and arXiv 2007.06687 (not opened); so the credit "optimality for two centres and the conjecture" is not confirmed by me.
- Novelty.
- No explicit K for Theorem D and no explicit N_0 for Theorem B (none is claimed).
