# Referee report: for which priors is the likeliest good arm the best one?

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

> *The report is by an AI referee (Claude) and is edited: paths on our computer and notes on the running of the programs are removed, links are adapted, a title is added, and nothing else is changed. `base/proof.md` and "the base proof" mean the proof on the [earlier page](../../feldman-bandit-many-arms/proof.md). `EXTENSION.md`, the programs of the referee and the search programs named under "Not checked" are not published. "Item" numbers are those of the draft. The programs in [checks/](../checks) now compare their output with recorded values, and the four planted errors that were not caught then are caught now.*

**Verdict: SOUND WITH FIXES**

AI referee, no human review. No theorem is wrong. Two arguments have a gap or a false sentence that is easily repaired (A.3, Theorem F *Ties*), one statement is wrong in degenerate cases (thresholds in Theorem G), and three sentences overstate or misdescribe a search.

## Verdict by statement

* Lemma 1 (card game): correct.
* Section 3, all 12 claims: correct. In the step N to N+1 the order W, Rule, T, A1-A3, S1-S2, C1, C2, Sp, J has no circle. W uses only N-card claims; J with r <= 1 uses W, A2, A3 at N+1; Sp uses N-card claims and Rule at N+1. Ties, zero values and r = 0 are covered.
* Theorem A.1 (sufficient, zero weights allowed): correct. (M) is kept by every observation. phi is used only through (C).
* Lemmas 2 and 3, Theorem A.2: correct.
* Theorem A.3 (from W itself): correct, one missing sentence (fix below).
* Theorem B (HTP necessary): correct. Positivity of W is really used (full support, p_l < 1), and a < 1 is stated and needed.
* Theorem C (four rounds): correct, both numbers reproduced; the comparison is with the best strategy that starts with the likeliest pair. (P) and (C) hold.
* Theorem D (two rounds): correct, the cases are exhaustive.
* Theorem E (three rounds, m = 3; computer-assisted): correct. The four starting cones cover everything and both certificates pass my own verifier.
* "Smallest" for equal rounds: shown, given Theorem E. (m = 2 and r = 1 by the base proof, r = m trivial, two rounds by D, three rounds by E.)
* Theorem F: statements correct. The tie argument states a false general fact: (1,1,0) with exponents (3,1,0) and (2,2,0) has equal averages 1/3, although the entries differ and neither average is 0. True for the lists that occur (fix below).
* Theorem G: (Fac), Mono, Cross (three cases, exhaustive), expectations and limits correct. The threshold sentence is false when stopping never helps or always does (fix below).
* All counterexamples (items 5, 6, 8, 9, unequal rounds): every fraction reproduced.

## What I checked

By hand: every proof in proof.md. By my own programs, written from the definition before I opened the author's, all in exact arithmetic unless stated:

* A.1: 51,215 random cases (up to three-valued laws, atoms, zero densities, zero weights, non-monotone phi, worst choice in ties), 0 failures.
* A.3 from W itself, chances 1/2 and 1/3, luckiest choice in ties: all 32 violating W with entries in {1,2} fail by n = 13. With entries in {1,2,3}, 801 of 954 fail by n = 17. The other 153 show nothing up to 17; the theorem promises some n, not a small one.
* Theorem C: 1114026, 1114033, 1113014 over 1119744, and 51716544 against 51717184 over 51883209. Theorems D and E: 23,444 random cases, 0 failures.
* Theorem E: own verifier (own double description, own polynomials), 2 x 2525 leaves accepted; four damaged inputs all rejected.
* Theorem F: all fractions, 14,251 random cases, 0 failures. Theorem G: all fractions, 28,099 random cases, 0 failures of the rule or of the thresholds.
* Unequal rounds: 15213/81 against 15215/81, and 6872734507 against 6872993311 over 354294000.

Author's programs rerun: every count in RESULT.md that I compared came out as printed (check_rule, check_small, check_claims, check_from_start, check_two_rounds, check_three_rounds, batch, stop, unequal, many_laws scan). Regenerated certificates are identical to the stored ones. No weakened test found.

## Planted errors (one at a time, in scratch copies)

* Caught (exit with a failed assertion): batch_examples / rounds_exact (2 plants), rounds_tree, check_two_rounds (2), check_three_rounds (2, and a damaged certificate file), three_rounds_link, many_laws (wrong count of wins in the first program), stop_examples, unequal_examples / batch_exact (2), check_rule, check_claims (3), check_small.
* three_rounds.py solving the wrong inequality in mode 2: prints "pass", but its certificate is then rejected by check_three_rounds.py. So the pair catches it.
* **Not caught, 4 plants:** many_laws.py, second program, best instead of worst choice in ties (prints "pass"; so the test does not show that it sees the worst tie, but my own runs used the worst tie); three_arm_examples.py (it printed another W and exited normally), check_from_start.py part (b) (nothing is asserted), stop_claims.cpp with a dropped factor E(z) (0 failures, exit 0). None of these carries a proof: item 5 is checkable by hand and I recomputed it, A.3 is proved on paper, stop_claims is evidence only. stop_claims does find failures where it should (one good arm, phi = -exp(-u)). Suggested: assert the expected output in three_arm_examples.py and check_from_start.py.

## Attack on the conjectures

No counterexample. Floating point, my own programs, about 25 minutes of computing. The losses seen were rounding size (below 1e-12) everywhere except in the controls.

* **Conjecture 1, m = 4:** 83.3 million cases, cards from 0 to very large, at most 3 cards, most starts with an exact tie for the lead. The priors were drawn from every equality pattern that (HTP) allows for W > 0 (19 patterns, see EXTENSION.md), not from chosen families. Control: priors without (HTP) failed in 1.2 of 19.7 million cases.
* **Conjectures 1 and 2, m = 5:** about 21.8 million cases: two exchangeable blocks (1+4, 2+3), an independent arm next to two blocks (1+3, 2+2), and type (P) with extra weight on one single. (HTP) was tested on a grid of tilts. Controls without (HTP) failed (292 of 17,196); the last family had no control.
* **Conjecture 4:** one good arm and independent arms, m = 3 with 4 rounds, m = 4 with 4 rounds, independent arms also m = 3 with 5 rounds: 821,550 cases.
* **Conjecture 5:** three rounds, general (P), m = 4 (r = 2, 3) and m = 5 (r = 2, 3): 1,450,350 cases. Control: with four rounds, m = 3 and general (P) the same program finds failures (38 of 77,550), as Theorem C says.
* **Conjecture 6:** phi = u and exp(u), m = 3 to 5, 3 to 5 plays, laws with 2 or 3 values: about 241,000 cases. Control: phi = -exp(-u) with one good arm fails (4,530 of 1.46 million).

The searches for conjectures 4 to 6 are effectively random: a climb on the loss has no slope while the loss is 0. So this is modest evidence. Zero weights were tried only through card value 0 and, for general (P), some c = 0. A first version of my rounds program had a bug (it used the weights from the start of the round) and reported false failures. I corrected it, compared it with my exact program on one game, and use only results that the bug does not touch.


## Known theorems nearby (from memory, not searched)

Two-armed bandit with two known laws: Feldman (1962). Independent arms without stopping or with it: Gittins index and optimal stopping. Muirhead's inequality and Schur convexity do most of Theorem F (b). Farkas' lemma stands behind the certificates of E. Exchange arguments with a coupling are standard for D and for the card game. The mean map of an exponential family gives the tilt in A.2 and B. I do not know from memory a statement of (M) or (HTP); that is no evidence that none exists.

## Not checked

* No literature search.
* The author's explorer programs (adv, batch*, block*, claims, setclaims, cluster3, plusone, mclimb, stop_climb, stop_inv) were not audited; only conjectures use them. Of these I read four.cpp, mclimb.cpp and stop_climb.cpp in part.
* base/proof.md was used as already refereed.
* The 153 priors above were not run beyond n = 17.

## Exact fixes

### proof.md

(A.3, "Then all are nearly tied")
Old: `Here o_k has its starting value, so`
New: `Every move lowers the h of the moved arm in total, so after each move every o is at most its starting value. Here o_k still has its starting value, so p_k is bounded below; as the arms are nearly tied, p_i and p_l, and hence o_i and o_l, are bounded below too. So`

(Theorem F, *Ties*)
Old: `Suppose another arm ties with this choice and leads to exponents that are not a permutation of the same list. Then equality holds in Muirhead's inequality for almost every vector. For such a vector either all entries are equal, or both averages are 0, that is, all their monomials vanish. In the first case only the total number of plays`
New: `Suppose another arm ties with this choice and leads to exponents that are not a permutation of the same list. After t >= 1 wins the lists are (t+1, 0, ..., 0) and (t, 1, 0, ..., 0); the difference of the averages is half the average of (p_i^t - p_j^t)(p_i - p_j), so all entries are equal for almost every vector. After losses only, the levels are c and c+1, and the difference is half an average of q_i^c q_j^c (q_i - q_j)^2 times the powers of the other arms. If it is 0 for a vector whose entries are not all equal, then some entry is 0 (c >= 1), or fewer entries are nonzero than either list has positive exponents (c = 0), so all monomials of both lists vanish. So for almost every vector either all entries are equal, or both averages are 0. In the first case only the total number of plays`

(Theorem F, scan)
Old: `By scans of all 70 triples of chances with denominators up to 6 there is no failure for n = 4 with k = 1, 4, as proved, 8 triples fail for k = 2 and 3 triples for k = 3.`
New: `By scans of the 70 cases (x/d, y/d, z/d) with d >= x > y > z >= 0 and d <= 6 (64 different triples), with the luckiest choice in ties, there is no failure for n = 4 with k = 1, 4, as proved; 8 cases (7 different triples) fail for k = 2 and 3 cases (2 different triples) for k = 3.`

(Theorem G, statement)
Old: `More exactly, there are thresholds 0 < theta_1, theta_0 = infinity, theta_1 >= theta_2 >= ..., for the odds w = p/(1-p), such that with n plays left it is best to stop`
New: `More exactly, if E phi(u + X^F) > phi(u) > E phi(u + X^G), there are thresholds infinity = theta_0 > theta_1 >= theta_2 >= ... > 0 for the odds w = p/(1-p), such that with n plays left it is best to stop`

(line 3 (status))
Old: `> AI-generated, read by its author only. No human review, no referee, not in Lean.`
New: `> AI-generated. No human review, not in Lean. Theorem E is computer-assisted. Not advice on clinical trials.`


### RESULT.md

(item 5)
Old: `5. **Smallest failure found** (least total weight, entries <= 5, n <= 3, for every choice in ties; checkable by hand):`
New: `5. **Smallest failure found among strictly positive weights** (least total weight, whole-number entries <= 5, W(empty) = W(all) = 1, n <= 3, four pairs of win chances (1,0), (1/2,0), (1,1/2), (2/3,1/3), for every choice in ties; checkable by hand):`

(Weakest step)
Old: `is new and also has no second reader.`
New: `is not in the earlier proof and also has no second reader.`
