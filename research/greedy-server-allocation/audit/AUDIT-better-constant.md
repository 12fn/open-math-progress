# Third referee report: a larger loss, the averaged model, and single moves

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *It is an edited copy: only paths, mentions of working files and notes on how the jobs were run were changed or removed. The draft it speaks of is now sections 12 to 16 of [proof.md](../proof.md) (draft sections 1 to 5, in this order), and "the base" is the rest of this page. Lemma 1 is still Lemma 1. Theorem 1 is Theorem J, Lemma 2 is Lemma 5, Theorem 2 is Theorem K, Theorem 3 is Theorem L, the Proposition is Proposition 14.1, Lemma 3 is Lemma 6, Theorem 4 is Theorem P and Theorem 5 is Theorem Q. (1.1) is (12.1), (2.1) is (13.1), (3.4) is (14.4) and (5.1) is (16.1). F1, F2 and F3 of section 2 are (C1), (C2) and (C3). The five conjectures are the five guesses in [CONJECTURES.md](../CONJECTURES.md). The programs were tidied and renamed: `cert_family_1.py` is `two_classes_certificate_1.py`, `cert_family_2.py` is `two_classes_certificate_2.py`, `cert_avg_1.py` is `averaged_model_certificate.py`, `check_avg_2.py` is `check_averaged_model_0_7.py`, `check_n4.py` is `check_four_jobs.py`, `check_n4_algebra.py` is `check_four_jobs_algebra.py`, `bad_local.py` is `check_local_optimum_loss_1.py`, and the two local-optimum programs are `local_optimum_certificate_1.py` and `local_optimum_certificate_2.py`. The programs of the referee are not published. EXTENSION.md, by the same referee, is not published as a file. Three of its parts are on this page and are marked there: E1 (more than four centres) and E3 (the examples up to 200 jobs) in section 16, and E2 in section 14. One other AI session read them. `local_optimum_certificate_41_200.py`, `check_local_optimum_extensions.py` and the remark on discrete concavity in section 16 are later than this report.*

*Written by an AI referee (Claude) in a session of its own.*

**SOUND WITH FIXES**

No wrong step was found in any lemma, theorem or the proposition. All fixes are minor (wording, a table entry, two missing asserts). Referee: one AI agent (Claude), one pass, no web.

## One line per claim

* Lemma 1 (base): used correctly; not re-proved here beyond the parts used.
* Lemma 2: correct (by hand and numerically).
* Section 1, steps 1-7 (greedy loses about 5.34 % along the family): correct.
* Section 2, (2.1), F1, F2, F3, Theorem 2 and its corollary: correct; Theorem 2 and F2 are standard (below).
* Theorem 3 (at least 0.7 in the AVERAGED model): correct; the finite cases were redone exactly.
* Proposition: correct; Q_3 = 0.2523 < 0.26.
* Lemma 3 and Theorem 4 (local optima, M and N small): correct.
* Theorem 5(a) (N = 5..40): correct; all 36 networks redone exactly.
* Theorem 5(b) (all large N): correct. The excluded y is exactly 2071/2862 = 0.7236.
* The 0.0018 example: correct, exact.
* Conjectures 1-5: not refuted (details and limits below).

## Required fixes

1. RESULT.md: "used with a small margin (0.0009)" -> "used with small margins (0.0009 in (N3), 0.0005 in (N4))".
2. RESULT.md: a pointer to a file that is not in the draft is to be removed.
3. proof.md, table of programs: say for `check_avg_2.py` that it covers o >= c+2 only up to o = 2c+11, in interval arithmetic, and that larger o are only in the first program, `cert_avg_1.py`, which is complete and exact.
4. `check_avg_2.py`: add an assertion that compares the interval formula `LI` with the exact L_c for c from 1 to 15.
5. `cert_family_1.py`: add an assertion on two values of the function `f`.

Fixes 4 and 5 were tested: each original with the insert still passes, and each now fails on the planted error that used to survive.

Optional: proof.md 5(b), "y != 0.72.." -> "y != 2071/2862 = 0.7236...".

## What was checked

**Section 1, by hand:** (1.1), the signs of d_0 and of the second difference, kap, the cancelling of d_0, the common eps = 1/V for the four kinds, uniformity in m, l and z, the light centre, the server count in step 6 and the block argument in step 7. What is proved is "as close as you like, or larger", as the text says.

**Lemma 2, own code:** k*gain/D tends to one limit for all four kinds: 0.005701-0.005710 at k=10, 0.005633 at k=100, 0.005626-0.005627 at k=300 (m=0). B 2->3 comes before A 3->4 at every k and m tested.

**Numbers:** (N1) gap 0.0015807; (N2) 0.0030495; (N3) 0.00093575 and 0.150874; (N4) minimum 0.00053311, at T1, no root in [t0,T1].

**Greedy simulated on closed networks of the family:** losses 0.020477, 0.025680, 0.029576, 0.034972 for k = 1, 2, 4, 10, on the path the proof predicts. Floating point; least margin between options 1.4e-6 at k=10.

**Theorem 3, own exact code:** every finite case (own cells and tails for c = 1..6); (3.4) has no negative coefficient for b = 2..40; Q_41(28.7) = 0.047232 < 0.0473. The premise fails for c >= 7, as claimed. Greedy simulated on averaged networks (floating point): least ratio 0.9805 on random ones, 0.9599 on perturbed copies of the known bad shape, 0.9571 in the author's family at k = 30. All far above 0.7.

**Theorem 4:** 3931 networks tuned to ties, 6000 local optima, exact integers: none is worse than the best. 1400 of the networks had a near-tie (< 1e-3) at the top.

**Theorem 5(a):** N = 5..40, exact, every greedy tie path, every allocation listed: greedy ends at a strict local optimum that is not the best. At N = 6 the roles are swapped: greedy ends at (1,3,3,3) and (2,2,2,4) is best.

**Theorem 5(b):** (5.1) and all constants recomputed; {p,q} costs -2071/1431. Differences approach the predicted values like 1/N for N = 50..800.

**The 0.0018 example:** exact. All 9 moves lose (best move -1.0913e-7, relative); loss against (2,3,3,16) is 0.00180243.

**RESULT.md, sentence by sentence:** "averaged model" is there wherever it is needed. Nothing suggests a guarantee above 1/2 for greedy on real closed networks.

## Planted errors

All seven programs pass as delivered. 29 errors were planted in the code; 27 were caught. Both local-optimum programs also reject a corrupted data file. There are no silent skips. The two that survived:

* `cert_family_1.py` with `min(k,c)` -> `min(k,c+1)` in `f`: the pole is assumed, never compared with `f`. `cert_family_2.py` covers the same claim. Closed by fix 5.
* `check_avg_2.py` with a wrong interval formula `LI`: never compared with the exact L_c. Closed by fix 4.

Weak spots, none of which a theorem depends on:

* `check_avg_2.py` stops at o = 2c+11 with no tail argument and compares against a float; its random part only sees ratio 1, so it does not test 0.7. `cert_avg_1.py` is exact and complete.
* `check_n4_algebra.py` tests Lemma 3(a) only for k <= 6, s <= 12 (the proof is on paper).
* `check_n4.py` uses random networks, not tie-tuned ones. My run above fills this.
* `bad_local.py` picks a workload in floating point; its assertions are exact.
* "Least certified gap 0.000020" in `cert_family_1.py` is a cell bound, not the minimum (0.00053).

## Conjectures

All searches here are floating point. "Not refuted" means only that my searches found nothing.

* **1 (0.946566 is the averaged worst case): not refuted.** A fluid-limit search (450 runs, 1 to 4 heavy types) got no lower than 0.947258. That is weaker than the author's search: mine did not find their 0.946566 shape by itself, though it gives 0.946671 when handed a shape close to it. A first version printed 0.6667 and 0.857. The 0.6667 case is a rounding fault: the same shape at finite N, server by server, gives ratio 1.000000 (heavy counts 3, 30, 300), and Theorem 3 excludes 0.6667 anyway. The 0.857 case was not logged, so I could not rerun it; nothing like it appeared after the repair.
* **2 (M = 3 is exact): not refuted.** 20448 pairs with nine unbalanced exchange patterns and (2,-1,-1), N = 5-16 and 20-60: no counterexample. The same program finds 101 in 1000 pairs for M = 4. A second, short annealing search (13 runs) also found none; it is weak, since it found none for M = 4 either.
* **3 (four centres, every N >= 5): supported.** Exact examples now exist for every N = 41..200.
* **4 (loss at most 0.5 %): not refuted.** Largest loss 0.0018 again (M = 4, same shape as the author's). For M = 5, 6, 7 the largest was about 1.2e-4, at allocations that are locally optimal only up to about 1e-10.
* **5: not attacked on its own.** Nothing I ran contradicts it.

## Known results (from memory, not looked up)

Theorem 2 is the standard optimality of marginal allocation for a separable convex objective (Gross 1956; Fox 1966). F2, convexity of L_c in c, is known (Rolfe 1971; Dyer and Proll 1977). The text already says "known; proof included". Neither should be presented as new.

## Not checked

* Literature. This report was written without the web.
* The k = 30 loss (0.041877) reported by the author; I recomputed k = 1, 2, 4, 10 only.
* The base texts beyond the parts this proof uses.
* Conjecture 5 was not attacked on its own.

## Faults in my own programs

Several of my own programs had faults: a wrong sign test for (3.4), a local-optimum search that allowed negative server numbers, the rounding fault under Conjecture 1, and a finite-N check whose control failed until I stepped one server at a time and used a control with slack. Results from faulty runs were dropped, except the M = 5-7 losses under Conjecture 4, which come from the negative-server version; those allocations themselves are valid. One Lemma 2 run at k = 300 hit its time limit before its last case.
