# Referee report: Feldman's bandit with many arms

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

> *The report is by an AI referee (Claude) and is edited: mentions of working files, notes on how the session ran and paths on our computer are removed, and nothing else is changed. `check_thmB.py` is now `checks/check_several.py`, and `EXTENSION.md` is not published. Its stopping example and its three-arm example are in `README.md` and `proof.md`, and its item 3 is in `CONJECTURES.md`. The programs `own_tree.cpp`, `own_regret.cpp`, `ties.py` and `three_arms_any_prior.py` are in this folder; `own_stop.cpp`, `stop_example.py`, `stop_small.py`, `search_ext.py` and `explore1.cpp` are not published.*

**Verdict: SOUND WITH FIXES**

The theorem and both halves of the conjecture hold. I found no error in the proof or in the Lean statements. One side claim is false: the optional-stopping conjecture (CONJECTURES.md, item 1) has a two-play counterexample that can be checked by hand. The other fixes are wording.

| Claim | Verdict |
|---|---|
| `Feldman.one_good_arm`, `one_bad_arm` (conjecture, both halves, all m, k, n) | SOUND, Lean-checked, definitions say what is meant |
| `Feldman.greedy_optimal` (one special arm, finite laws, any utility with (C) or its reverse) | SOUND, Lean-checked |
| `FeldmanOdds.greedy_optimal` (several good arms, g > 0, finite odds) | SOUND, Lean-checked |
| proof.md Section 2 (general laws, g > 0, p_j < 1) | SOUND, every line checked by hand |
| proof.md Section 3 (all laws, p_j in [0,1]) | SOUND on paper; one phrase to tighten (F4) |
| Theorem as "play the arm most likely to be good" for several good arms | TRUE, but one tie case is not argued (F1) |
| Converse "(C) cannot be dropped" / "rule fails for one play" | SOUND WITH FIX: needs a prior that separates the arms (F2, F5) |
| Corollary 2 (discounting, random horizon) | SOUND on paper; say what is maximised (F6) |
| Counterexample 80/81 against 1 | SOUND, recomputed |
| CONJECTURES.md item 1 (stopping allowed) | **FALSE**, see EXTENSION.md (F7, F8, F9) |
| CONJECTURES.md item 2 | harmless, no claim |
| RESULT.md evidence figures | first two reproduced exactly; third is time-boxed, not reproducible as a count |

## 1. Lean
Both files compile (about 4 s each, Lean 4.33.1). Axioms: propext, Classical.choice, Quot.sound. No sorry, native_decide, added axiom, local notation or local instance.

What the theorems state, in plain mathematics:
- **one_good_arm.** I a finite nonempty set of arms, 0 <= beta <= alpha <= 1, k and n any naturals, w : I -> R any real weights (no sign or sum condition), pi and pi' any maps from finite win/lose strings to I. If, for every string l of length < n, pi(l) has the largest w_j * P(l | j is the alpha arm, pi used), then sum_j w_j P_j(pi' gets >= k wins in n) <= sum_j w_j P_j(pi gets >= k wins in n), where under P_j arm j wins with chance alpha and all others with beta.
- **one_bad_arm.** The same with 0 <= alpha <= beta <= 1 and "smallest" instead of "largest". Here j is the bad arm, so smallest means most likely to be good.
- **Feldman.greedy_optimal.** Finite result set X, f, g >= 0 (sums to 1 not needed), v : X -> M, M a commutative monoid, phi : M -> R, s = 1 or -1, and s * sum_x (f(x)-g(x)) phi(u+v(x)) >= 0 for every u in M. Extra hypotheses "no arm is special, all arms have law h_k", with any real weights z_k, are allowed. Largest (s=1) or smallest (s=-1) weight is optimal against every pi'.
- **FeldmanOdds.greedy_optimal.** Finite X, f >= 0, g > 0, c_r >= 0, w_j >= 0, sum_x (f-g) phi(u+v) >= 0 for every u. The weight of "exactly S good" is c_|S| prod_{S} w_j. Always playing a largest odds w_j (multiplied by f(x)/g(x) after x) is optimal against every pi'.

Points asked about:
- Strategies as functions of results only: enough, because past arms are determined by past results and the strategy. Randomised strategies are mixtures of these; this is on paper only.
- `EU` peels the oldest result first, and so does `post`; the orders agree.
- `post l j` is the joint weight of "j special and history l" (for w >= 0), so with no z-terms its sum is P(l). It is all zero exactly on impossible histories, where `Greedy` then asks nothing. No hidden assumption.
- In FeldmanOdds, `Greedy` can ask something on impossible histories (exactly two of three arms good, two arms already shown bad). Harmless: changing a strategy there does not change its value.
- Ties: any tied arm may be chosen, history by history. Comparison is with all strategies, including ones that depend on k and n.
- alpha is the law of the special arm in both halves.

## 2. Proof on paper
- Interchange identity (1): correct, needs only that the two updates and the two pay-offs commute.
- Base (3): U^b_0 - U^a_0 = (b-a) E_1(T) c(u) recomputed; E_1 >= 0 and is nondecreasing in T because c_r >= 0.
- Rule_{n+1} uses Mono_n only. Mono_{n+1} uses Rule_{n+1}, Mono_n, Cross_n. Cross_{n+1} uses Rule_{n+1}, Mono_{n+1}, Cross_n. No circle.
- Mono_{n+1}, T-step: Cross_n with (a, b rho; b, a rho): a <= b, a rho <= b rho, T <= b. Correct. Change b before T, so that k leads throughout.
- Mono_{n+1}, different leaders: y (arm l raised to w_k) has k and l both leading; w -> y and y -> w' both move the right way (w_k <= w'_k <= w'_l). Correct, also for ties and k = l.
- Cross, reduction and step: the case A' <= B' is Mono; otherwise (2). The two brackets satisfy A <= B', A' rho <= B rho, T <= B' and A' <= B, A rho <= B' rho, T <= B. Correct.

## 3. General laws
The class proved: any F, G on the line, singular or not; phi measurable with phi(u+Y_1+...+Y_r) integrable for all u, r <= n and all independent Y_t with laws in {F,G}; (C) for all u; all p_j in [0,1], c_r >= 0, not all weights zero. phi may be unbounded. Strategies are measurable.
- f_e - g_e = (1-e)(f-g), so (C) survives. p^e keeps strict order and ties.
- Uniformity: each remainder term is at most one of the 2^n fixed product densities at every point, so the bound does not depend on the strategy. Correct.
- The limit is used only for the first move, then induction on n. So ties or zero weights at the limit do no harm.

## 4. General pay-offs
(C) enters only through (3), so only at funds reached after exactly n-1 plays. I tested the remark with (C) imposed only there: 12,000 cases, no failure. For win/lose games (C) is (a-b)(1{u+1>=k} - 1{u>=k}) >= 0 for every k, including goals already reached or out of reach (then everything ties).

## 5. Several good arms
P(i good) - P(j good) = (p_i-p_j) * (nonneg. factor), so the largest p_j is always a likeliest good arm. The reverse fails when the factor is 0: one bad arm, p = (0, 1/2, 2/3): arm 1 is surely bad, arms 2 and 3 are both surely good but have different p. Then exactly one of i, j good has probability 0, the prior is unchanged by swapping i and j, and both plays have the same value. So the theorem also holds for "an arm most likely to be good"; the text does not say this (F1). Exact test: 1,732 such ties, all with equal values. Lean covers it for one special arm (weights), not for FeldmanOdds.

## 6. Counterexample
P(bad) = 4/9, 4/9, 7/9, 3/9. The first greedy choice (arm 4) is strict. After a loss, arms 1, 2, 3 tie at 1/3 and all give 80/81; after a win nothing matters. Arm 1 then 2 gives 1. A smaller example with three arms is in EXTENSION.md, item 3.

## 7. My programs (written from the definition; the two regret and tie programs after reading the statements)
- `own_tree.cpp`: full histories, exact integers; at every history of positive probability every likeliest arm must be optimal. 3,692 win/lose cases (m = 2 to 6, n up to 8, all k, both halves, near-ties, chances near 0 and 1, zero weights): no failure. 12,000 general pay-off cases and 2,931 cases of prior (P): no failure. Arbitrary pair priors: 78 of 3,000 fail, as expected. Optimal values equal a literal enumeration of all strategies in 6,105 small cases.
- `own_regret.cpp`: Rule, Mono, Cross for R_0 to R_3, m = 3, 4: 48,000 cases of each of Mono and Cross, no failure. Outside the hypotheses of Cross: dropping T <= B' fails for every prior; dropping A <= B' or A' <= B fails with one bad arm and with general c, but not with one good arm (there E_1 is constant).
- Author's programs rerun: 2,398 + 2,500 cases, second program agrees on 2,386 + 2,500.

## 8. Source wording
I read only one sentence quoted from the paper: the rule "maximizes the probability of at least k wins in the first n games for all k, n". Covered: each k and n separately, against all strategies; any prior; one good or one bad arm. The notes I was given disagree on the setting (one good arm, or both); the result covers both. If the paper also allows several good arms, only priors (P) are covered.

## 9. Nearby results (from memory, not searched)
Berry and Fristedt 1980: reaching one goal before another. That game stops at a goal or at ruin and is path-dependent, so there is no conflict. My program confirms that the rule fails there: pay-offs +1/-1, win chances 10/11 and 3/11, weights 3:7, 5 plays, stop at +1 (ruin at -3 plays no part). For independent arms with two common laws and discounted expected pay-off, the claim agrees with the Gittins index, which is then nondecreasing in P(good). Rodman 1978, as I remember it, has the expected-value case for one special arm.

## 10. Planted errors
- Lean, caught (does not compile): EU ignoring results, EU reading history backwards, EU without pay-off; post with f, g exchanged, post without update; Greedy reversed, Greedy not asked at the last play; pWins with laws exchanged or "at most k"; the same kinds in FeldmanOdds (EU, post, Greedy, BV).
- Lean, NOT caught: `Greedy` with length <= n (a stronger request, still true); `pWins` with k < t instead of k <= t (true too, since k is arbitrary). Only reading finds these; I read both and they are right.
- Programs: wrong law for one arm or reversed rule in dp.py is caught by its own assertion; wrong history in check_tree.cpp gives MISMATCH. In own_tree.cpp a reversed rule is caught by the main test; a wrong law is missed by the win/lose test and caught by the literal enumeration.

## 12. Fixes

**F1**, proof.md Section 1. Old:
> In general, for i, j with p_i >= p_j, P(i good) >= P(j good): the difference is a nonnegative multiple of p_i(1-p_j) - p_j(1-p_i).

New:
> In general, for i, j with p_i >= p_j, P(i good) >= P(j good): the difference is a nonnegative multiple of p_i(1-p_j) - p_j(1-p_i) = p_i - p_j. If P(i good) = P(j good) although p_i > p_j, the multiple is 0, so "exactly one of i and j is good" has probability 0. Then exchanging i and j does not change the prior, and playing i or j now has the same value. So the theorem also holds for every strategy that always plays an arm most likely to be good.

Also old:
> With exactly one good arm, or exactly one bad arm, the arm with the largest current p_j is an arm with the largest posterior probability of being good.

New:
> With exactly one good arm, or exactly one bad arm, an arm with the largest current p_j is an arm with the largest posterior probability of being good.

**F2**, proof.md. Old:
> For n = 1 the value of arm b minus that of arm a is c(u) times a nonnegative number, which is positive when p_b > p_a and the prior is not degenerate. So the rule is optimal for all funds u only if (C) holds, as for two arms.

New:
> For n = 1 the value of arm b minus that of arm a is c(u) times a nonnegative number, which is positive when p_b > p_a and "exactly one of a and b is good" has positive probability. So if c(u) < 0 for some u, the rule fails for one play from u under every such prior with b a largest p (for one good arm: every prior that is not uniform). Hence the rule is optimal for all priors and all funds u only if (C) holds; for two arms this is known (Chen, Lin and Zhang).

**F3**, RESULT.md (two-arm case not credited). Old:
> Checked in Lean (`one_good_arm`, `one_bad_arm` in lean/Feldman.lean; standard axioms only).

New:
> Checked in Lean (`one_good_arm`, `one_bad_arm` in lean/Feldman.lean; standard axioms only). The two-arm case is known (Chen, Lin and Zhang, doi:10.1017/jpr.2023.24, arXiv 2206.00821), as are k = 1 and k = n for all m (Nouiehed and Ross). Only the abstract of Nouiehed and Ross was read.

**F4**, proof.md Section 3. Old:
> (results where both p_i f and (1-p_i) g vanish have probability zero and are ignored)

New:
> (results after which all weights vanish have probability zero and are ignored; strategies are assumed measurable)

**F5**, RESULT.md item 2. Old:
> If this fails at some fund u, the rule fails for one play from u.

New:
> If this fails at some fund u, the rule fails for one play from u, for every non-uniform prior on one good arm.

**F6**, RESULT.md item 4. Old:
> 4. Discounting and an independent random horizon follow at once.

New:
> 4. Discounting and a random horizon independent of the game follow at once, on paper only: the rule maximises sum_t d_t E phi_t(fund after t plays), d_t >= 0, each phi_t as in item 2. Games that end when a goal or ruin is reached are not covered, and the rule can fail there (Berry and Fristedt 1980).

**F7**, CONJECTURES.md: replace item 1 (from "1. **Stopping allowed.**" up to the line before item 2) by:
> 1. **Stopping allowed: false.** If the player may stop after any play and keep phi(fund), the rule can fail even when playing on is optimal. Two arms, at most two plays, the aim is a final fund of at least 1. The good arm pays +2 with probability 2/3 and -1 with 1/3; the bad arm pays +1 with probability 1/3 and -1 with 2/3. Arm 1 is the good one with probability 2/3. Starting with arm 1 succeeds with probability 19/27, starting with arm 2 with 20/27. For pay-offs 0/1 and nondecreasing utility stopping never helps, and the theorem applies.

**F8**, RESULT.md, Evidence. Old:
> - code/search_ext.py: optional stopping, about 560,000 random cases (m = 2, 3; n <= 4), no failure. One program only.

New:
> - code/search_ext.py: optional stopping, a random search that found no failure, but failures exist (CONJECTURES.md, item 1).

**F9**, RESULT.md, Open. Old:
> - Stopping allowed (CONJECTURES.md).

New:
> - Stopping allowed: the rule can fail (CONJECTURES.md). For which laws and utilities does it hold?

Wording otherwise fine: both halves are stated, no "first", a clinical disclaimer is present, and the Lean/paper split in proof.md Section 5 is accurate.

## Not checked
The two source papers and the literature (no web). explore1.cpp was read in part and not run. The author's "about 560,000" is a time-boxed count.

Files: own_tree.cpp, own_regret.cpp, own_stop.cpp, stop_example.py, stop_small.py, ties.py, three_arms_any_prior.py, EXTENSION.md.
