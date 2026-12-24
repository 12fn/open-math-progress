# Second referee report: at least half in the closed network

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *It is an edited copy: only paths, mentions of working files and notes on how the jobs were run were changed or removed. The draft it speaks of is now sections 10 and 11 of [proof.md](../proof.md), and "the base" is the rest of this page. Theorem 1 is Theorem H, Theorem 2 is Theorem I, Lemma 1 is Lemma 3 and Lemma 2 is Lemma 4. (0.1) is (10.1), (2.4) is (10.5), (3.1) to (3.5) are (10.6) to (10.10), (I) is (10.11), (4.1) is (10.12), and P1 is the criterion P(d). Draft sections 1 to 6 are now 10.2 to 10.8 (section 1 became 10.2 and 10.3), section 7 is 10.9 and section 8 is 11. The programs were tidied and renamed: `check_pairs_1.py` is `check_half_pairs_float.py`, `check_pairs_2.py` is `check_half_pairs_exact.py`, `check_one_server_1.py` is `check_half_constants.py`, `check_one_server_2.py` is `check_half_sections.py`, `check_end_to_end.py` is `check_half_end_to_end.py` and `check_fixed_rate_rule.py` is `check_open_comparison.py`. The loops that could run for ever now stop with an error. The programs of the referee are not published. EXTENSION.md, by the same referee, has been read by nobody else; it is not published and nothing on this page uses it. Section 10.10, the paragraph "Another way" in section 11, `check_half_failing_networks.py` and `check_three_rules.py` are later than this report.*

*Written by an AI referee (Claude) in a session of its own.*

**SOUND WITH FIXES**

Theorem 1 (greedy >= 1/2 best), the corollary on exchanges and Theorem 2 with its corollary are correct as stated. I found no wrong step in Theorem 1. The one gap in an argument is M = 1 in Theorem 2, and one sentence closes it. The other fixes are wording, scope and references.

Referee: one AI agent (Claude). Every section was read by hand. My own programs were written from the definitions; the Pair Lemma certificates, Lemma 1, Lemma 2, the coupling table, sections 3, 4 and 6 and Theorem 2 were all written before I opened the programs of the draft. No source paper was fetched. The credit to Shanthikumar and Yao is taken from the text.

## One line per item

| Item | Result |
|---|---|
| (0.1), y_c | correct |
| Lemma 1 | correct. k2 is always finite (p has finite support). k1 = 0 gives t1 in (-1,0), no problem. N < c is covered (k2 < c). Signs of delta and h correct |
| Lemma 1, "Use" | correct for M >= 2 only. For M = 1, N >= c one has y = c (fix 1) |
| Lemma 2 | correct; coupling table, mirror map, k_2-k_1 = s and min(k_1,k_2) all verified symbolically |
| Section 2 | correct line by line, including M = 3 (g(s) = min(N-s,c)/rho is concave), t* < N, N >= m0+1, strictness |
| Pair Lemma | correct |
| (3.1)-(3.5) | correct. In (3.1) the bracket does not depend on lam, only the law does |
| Section 4 | correct, b = 1 included |
| Section 5 | correct and complete; reproduced independently. One claim about what is "checked exactly" is not true (fix 4) |
| Section 6 | correct; every constant recomputed |
| Section 7 | correct; the heading says something else (fix 2) |
| Theorem 2 | correct; the proof needs a sentence for M = 1 (fix 1) |
| Fixed-rate rule | correct; needs a sentence for infeasible rates (fix 3) |
| Corollary of section 8 | correct for every network, N = 1 and C = M included |
| Section 9 / code | runs reproduce; one check has no power (fix 5) |

## 1. Attack on Theorem 1

Worst greedy/best found: **0.959064**, the base's own network (workloads 50 and 157 x 100, N = 580, C = 401), recomputed with my program. Nothing is near 1/2. These are searches, not proofs.

| Search | Worst ratio |
|---|---|
| M = 3 to 6, N <= 24, C <= 18: all allocations enumerated, all ties followed (relative tolerance 1e-15), 7 workload families plus hill climbing, about 980,000 networks | 0.98734 (N = 14, C = 10, workloads 0.9956, 2.062 x 3) |
| Groups of equal centres (1 to 3 light centres, up to 50 heavy per group, N <= 300), hill climbing, about 15,000 networks. "Best" is from local search, so true ratios could be lower | 0.97109 (N = 80, C = 49) |
| Averaged model (sum L_c(rho t) = N), up to 4 groups of up to 60 centres, hill climbing, 7.6 million networks | 0.96084 |

All bad networks are of the type of base Theorem D: one light centre gets a second server and one heavy centre stays at 3 instead of 4. Nothing below 18/19 = 0.9474 was seen.

## 2. Lemmas 1 and 2

- Exact fractions: Lemma 1 on 1500 random birth-death chains with nonincreasing births and on 1790 centres of random networks; Lemma 2 on 500 networks, M = 2 to 5, N <= 14. No failure.
- H(m-1)/H(m) is the throughput of the others, nondecreasing in m by log-concavity, so births are nonincreasing in k.
- "The centre with rate TH_n is good" needs TH_0 = 0, concavity and monotonicity; concave and >= 0 on all n gives monotone. The induction closes.

## 3. Section 2

- Identity (2.4) with a random K, E_P g = T, and g concave and nonincreasing: exact on 300 random networks with M = 3, 4.
- The alternative A was open to greedy: before the step the servers are (a, b), and both (a+1, b) and (a, b+1) are single additions.
- i != j exists because centre j satisfies E_B n_j <= 2x, so the others must exceed twice their sum.
- m0 <= t* uses g(m0) >= g(E S) >= T, right for concave nonincreasing g.

## 4. Sections 3 and 4

- (3.1), (3.2), (3.4) (both forms of P1, monotone in d and in lam), exact, a <= 5, b <= 7, 12 values of lam. (3.3) and (3.5), exact, a <= 8. No failure.
- (I): exact on 4312 triples (b <= 14, d <= b+13, q from 1+1e-6 to 3 with points on both sides of sqrt 2); for b >= 2 the left side fell in q every time, smallest gap 0.5625. For b <= 14 and s <= 16, r_s <= r_{s-1} was also checked from the definition.
- (4.1), the case e = 0 and X_0 < (1+sqrt2)eta: exact for all 2 <= b < 60; largest ratio 0.738 at b = 2.

## 5. Section 5

- The covering argument is right: u is computed at the left end l1, P1 and r_u at the right end l2, r_s at the left end. So every lam in the cell, every y > y_a > Y and every u' >= m0+1 is covered. Floors are taken of a smaller number, the safe direction.
- My certificate (adaptive bisection, different cells) passes for all a = 2 to 39 with relative margin 1e-9 on sums of positive terms. The tail starts at b <= 87, so b <= 86 is treated by cells, as claimed. Smallest margin 9.8e-4 at a = 18; program 1 has the same value.
- My integer version passes for a = 2, 3, 7, 20, 39.
- Rerun: check_pairs_1, check_pairs_2, check_one_server_1, check_one_server_2, check_end_to_end reproduce the stored logs byte for byte. check_fixed_rate_rule passes; it has no stored log.
- Planted errors. u lowered by 2, numerator (a,b) instead of (a+1,b), and lam range too wide: caught by both programs. In program 1 a much too wide lam range makes d1() loop for ever instead of failing; it does not pass. y_a too small: caught in program 2; in program 1 it also hung. Numerator (a+1,b+1) passes in both; my reading is that this plant makes the inequality easier, so it does not show a fault, but I did not prove that. The constant 2.41 lowered to 1.7 in check_one_server_1 is caught.

## 6. Section 6

- All constants recomputed: 41/78 = 0.52564; 2.3369 < 2.34; 1.9024 > 1.9; 2.9159 < 2.917; 1.5327 < 1.5333; 0.29878 <= 0.2988; 0.98765 >= 0.9876; exponential 0.6494 < 0.65; 1.1084 < 1.11; 2.9/4.01 = 0.7232 > 0.72. The table 2 <= d <= 60: below/above >= 4.16, probability margin >= 0.3908. First 14 terms at d = 60: 55.0 > 20.
- 6.4: theta^{(z)^+} <= theta^z, and theta^{-m} eta^{-(m-b)^+} turns the M/M/(b+1) weights with load lam a into the M/M/b weights with load xi. J is finite as xi < b.
- 6.5: with a+e jobs and m <= e one has n_i >= a, so births are exactly lam a. Conditioning goes the right way.
- Direct test in long double, a = 40 to 45, 60, 100, 300, b on both sides of a up to about 3a, lam up to 0.999999 of its bound, 9801 cases, y at y_a: P1(d), monotonicity from a+d-1, 6.2, 6.3, R_e <= r_{a+e}, R_e nonincreasing up to b, r_u < R_e, and the Pair Lemma itself for 25 values of u. No failure.

## 7. Sections 7 and 8

- Section 7: b = c_j - 1 >= o_j >= 1, so c_j >= 2 and the move is allowed. M = 2 follows from concavity in k.
- L_c is continuous and increasing from 0 to infinity on [0,c), so lam_N and y*_N exist and are unique. (N-y)^2 = P_N(y) y < N gives y*_N > N - sqrt(N).
- The convexity needed is L_c - L_{c+1} >= L_{c+1} - L_{c+2} for every c > y, from the first stable c on. Tested in double precision for c < 40, 40 loads each. The corollary does not use it; only the method of computing does.
- Theorem 2 tested on 400 random networks with M = 1 to 4 and N <= 25, over every allocation, and on 300 networks with M <= 12 and N <= 60. Marginal allocation plus bisection gave the largest lam_N each time. The equality case is right for N = 1, 2, 5, 20, 60.
- Agreement with the base: Theorem D has N = floor(nu K) -> infinity and greedy's loss tends to at least 1/19, while the fixed-rate rule's loss is below 1/sqrt(N). No conflict: they are different rules. For N = 1 the corollary says 1/2 >, true but empty. For C = M there is only one allocation.

## Required fixes (old text -> new text, proof.md)

**Fix 1 (section 1, "Use", and section 8).**
Old: "*Use.* In a closed network the law of n_i is of this kind"
New: "*Use.* In a closed network with M >= 2 centres the law of n_i is of this kind"

Old: "*Proof.* Lower bound. Let T = TH_N."
New: "*Proof.* Lower bound. For M = 1, TH_N = min(N,c)/rho: if N >= c, then lam_N < c/rho = TH_N; if N < c, then L_c(N) >= N gives lam_N <= N/rho = TH_N. Let M >= 2 and T = TH_N."

**Fix 2 (section 7 heading).** One exchange is not enough for the proof.
Old: "**Corollary (one final exchange or none).**"
New: "**Corollary (allocations that no single move improves).**"

**Fix 3 (section 8, fixed-rate rule).**
Old: "(L_c(y) is convex in c, a known fact), and t is found by bisection."
New: "(L_c(y) is convex in c for integers c > y, a known fact). If the starting numbers add up to more than C, no allocation is stable at rate t and t is too large. The largest t for which the smallest sum is at most N is found by bisection. The corollary below does not use the convexity, only that lam_N is largest."

**Fix 4 (section 5).** Neither program checks Y > a-1, and it is not used.
Old: "(Y > a-1, L_a(Y) < 2Y checked exactly)"
New: "(L_a(Y) < 2Y checked exactly)"

**Fix 5 (section 9).** Part (1) of check_end_to_end.py has worst ratio 1.0 in its log: none of its 500 networks is one where greedy fails, so it is no evidence for Theorem 1.
Old: "check_end_to_end.py: see its header and RESULT.md."
New: "check_end_to_end.py: identity (2.4), Lemma 1 and the strict gain of the exchange on 1094 networks that satisfy the hypotheses, and section 6 again. Its part (1) compares greedy with the best allocation on 500 small networks; greedy was optimal in all of them, so that part does not test the bound."

**Fix 6 (section 4, last line).** RESULT.md says nothing about this, and a = b = 1 is not the only obstacle (EXTENSION.md).
Old: "(At a = b = 1, lam = 1 there is equality for all s. This is why 2 is the limit of this method, see RESULT.md.)"
New: "(At a = b = 1, lam = 1 there is equality for all s. With a constant below 2 in place of 2, lam > b would be allowed for a = 1 and every b, and then r_s grows without bound. So 2 is the limit of this method. It is not claimed that 1/2 is the best constant.)"

**Fix 7 (references and status).**
Old: "By base EXTENSION E1 (or by the 1988 theorem) M >= 3."
New: "For M = 1 there is one allocation, and for M = 2 greedy is optimal (base, section 7, Corollary (b)). So M >= 3."
Old: "TH(k,C-k) is concave in k (base, E1)"
New: "TH(k,C-k) is concave in k (base, section 7, Corollary (a))"
RESULT.md is out of date: it calls goals 2 to 4 "in progress" and leaves out Theorem 2. Update it.
Add a log for check_fixed_rate_rule.py; there is none.

Suggested, not required: in section 0 or 9 say that the worst ratio known is about 0.959 and the infimum is at most 18/19 (base, Theorem D), so readers do not take 1/2 for sharp.

## Known results that may make parts routine (MEMORY ONLY, nothing looked up)

- Lemma 2: concavity of the throughput in the number of jobs: Shanthikumar and Yao, "Second-order properties of the throughput of a closed queueing network", Math. Oper. Res. 1988. Likely the same statement.
- Convexity of L_c(y) in c: Rolfe 1971; Dyer and Proll, Management Science 1977 (marginal analysis for M/M/c); Weber 1980.
- Closed against open with equal mean population: Whitt, "Open and closed models for networks of queues", 1984. Theorem 2 should be compared with it first.
- Bounds on closed throughput: balanced job bounds, Zahorjan et al., 1982.
- Server allocation in closed networks: Dallery and Stecke, about 1990.

## Not checked

Novelty; the 1988 paper and the other sources; sections 2 to 6, 8 and 9 of the base; the integer version of my certificate for a other than 2, 3, 7, 20, 39. No Lean files exist here.
