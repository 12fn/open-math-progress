# Referee report 2: sections 9 and 12 (Theorems 6 and 8)

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

*Edited before publication: local paths, names of working files and process details were removed or replaced, and the layout was adapted. The findings were not changed. The referee is an AI agent (Claude), "the author" is the AI agent that wrote the proofs. Programs in `code/` that the referee wrote are not published. Programs of the author that the report places in `code/` are now in [`checks/`](../checks), and the `.pkl` data files are now JSON files in [`data/`](../data).*

**Verdict: SOUND WITH FIXES.** I derived every step of sections 9 and 12 again and found no gap. The fixes are wording and one rounding slip; no statement changes.
Conditional on sections 0 to 5 (in particular existence for R0 > 1, Theorem 1, and no nontrivial solution for R0 &lt;= 1, Theorem 3), which I took as given.
What the two sections themselves prove is "at most one nontrivial solution".

## Status, line by line

| item | mark | remark |
|---|---|---|
| (9.0), dot system, w1', zi', both forms of z', L', lam' | proved again | also compared with my own integrator |
| 9.1 (a)-(f) | proved again | (a), (b) all rates; (c) needs r &lt;= s; (d) needs c > r, d > r; h &lt;= i needs s >= r |
| 9.2 vdot, u0dot >= 0 | proved again | Q >= k: all rates. Q &lt;= k: source th Q(s-r u0)+k w1 needs r &lt;= s |
| 9.3 (a), (b) | proved again | needs s >= 10r; margins 2/7 r, 1/9 against 1/7, 9/11 against 0.8 |
| 9.4 | proved again | 0.9194 &lt;= 0.92; 2.27 >= 2.2; 1.2012 &lt;= 1.21 |
| 9.5 (T > 0 for al = 0, 1 at every solution gives at most one) | proved again | f1 = 1 is met at most once per ray, exactly for slopes C > C0, so the curve is connected; f2 has negative derivative along it at every solution. Uses only vdot, u0dot >= 0 |
| 9.6, identity (9.2), q crosses once | proved again | all rates |
| 9.7 (Q >= k) | proved again | the shape holds for all rates; the constants need s >= 10r |
| 9.8 (9.4), (a), (c) | proved again | need only 0 &lt; H &lt; r and Q &lt; k; (c) needs its condition M1^2 > 0 (it fails numerically without it) |
| 9.8 (b), (d)-(g) | proved again | need s >= 10r. (g) uses W1 &lt;= 2e-4, which (d) proves but does not state: fix 3 |
| Theorem 6 | proved again, given sections 0-5 | |
| 12.0 facts reused | proved again | every reuse of 9.1, 9.2, 9.5, 9.6, 9.7 (shape), 9.8 (9.4),(a),(c) is justified for r &lt;= s |
| 12.1 crossing lemma and (12.1) | proved again | one sentence of the proof should be replaced: fix 1 |
| 12.2 Q >= k, hbar &lt;= H | proved again | m >= 2 is really used (H &lt; k/2) |
| 12.3 Phi >= 0 | proved again | |
| 12.4 (i)-(ix) | proved again | (vii): 1.59 should be 1.58, fix 2 |
| 12.5, 12.6 | proved again | 0.02625 (k/A)H Pi\* gained against 0.00888 lost |
| Theorem 8 | proved again, given sections 0-5 | |
| all constants of 9.4-9.8, 12.4-12.6 | recomputed (interval arithmetic) | correct as rounded except fix 2 |
| check\_thm8.py, check\_thm8\_count.py | rerun, new seeds, pass | evidence only; weak spots below |
| check\_thm9.py, check\_thm9\_count.py, check\_thm9\_alg.py, check\_limit.py | rerun, pass | evidence only; the proofs of sections 11 and 13 are not my part |

## Where the margins are smallest (12.4-12.6), true values against the claims

Found by search over (r &lt;= s, b, Q, k) (code/margin.py, code/alg.py, code/ineq.py); found minima, not proved ones.

- 12.6, b z A/(kH) after the first maximum: true 0.70 (r = s, both large, Q small, k large); claim 0.02625. For ee > 0 true 1.28.
- 12.4 (i) A/om: true 3.59 (r = s near 1, b = k = 1.41, Q near 0); claim sqrt 7 = 2.65.
- A a\*: true 17.2 (ee > 0), 10.4 (ee &lt;= 0); claims 1.71 and 4.15. (iv) (d+k)/A: true at most 2.11; claim 3.
- gain/loss: claimed factor about 3; true value at least 4e14. The tightness is only in the estimate.
- Genuinely sharp (margin goes to 0 only in a limit): hbar &lt;= H, T >= b E\_N[z], Phi >= min(Qk,k^2). These are proved without rounding.

## My own numerics

- code/site\_b1.py: 12-dimensional linear system for the site and its two parameter derivatives; validated in code/t0.py (identity (0.1) to 7e-12, T against finite differences to 2e-10).
- code/ineq.py: 6,500 random (Y,k); in about 5,700 m was solved from m E\_N[h] = k (the only equation the proofs use), the rest are non-solutions. No inequality violated.
  Smallest T/hbar 1.07e-4. 12.1 with about 21,000 random admissible psi: no failure; with the order reversed the test reports 300 of 300, with the mean made negative 174 of 300, so the test can fail.
- code/count.py, my own count of solutions, gamma = 0, n from 3 to 50, stiff sets included:
  r &lt;= s: 170 sets, 79 with R0 > 1 (one solution each), 91 with R0 &lt; 1 (none).
  r within 5% of s: 70 sets, 60 with one, 10 with none.
  r > s (outside the theorem): 200 sets, 176 with one, 24 with none. T > 0 for both al at every solution. Smallest T/hbar 0.0047.
  My first r > s run flagged 33 sets: my walk stopped one ray before the crossing. Corrected; none is left (both outputs are kept). In five very stiff r &lt;= s sets (b/s from
  about 7e3 to 1e6) my computed Y(C) steps back between two of the first rays, always at Y &lt; 5e-7, by up to a factor 240 (log Y step -5.5). I looked at three of them (code/nm.py): on the slopes I sampled f1 decreases in Y on
  every ray until rounding takes over (an error of about 1e-11 in F-I is divided by Y), and those first rays have slopes only a factor 1+1e-5 or so above C0, where f1-1 is just as small.
  So I read this as rounding, not a second branch (9.5 excludes one); no crossing of f2 = 1 was recorded there. It means that the count does not test the curve below Y of about 1e-6 for such stiff sets.
  A count on a grid cannot exclude a pair of crossings between two neighbouring rays; only the proof does. (The r &lt;= s and near r = s runs used count.py before that correction; they had no flagged set.)

## Their programs with planted errors (code/plant.py, code/out\_plant.txt, code/out\_extra.txt)

Caught

- check\_thm8.py: dropped term or wrong th in the derivative matrix; a rate changed by 2% in the site matrix; r = 4s; hbar &lt;= 0.9H; Lam = s+1+k; (12.2) with half of D^2.
- check\_thm8\_count.py: F changed by 5%; a wrong power of p in f2; b changed by 5% in one row; rays cut off; three crossings that cover 3 grid rays.
- check\_thm9.py: dropped derivative term; b changed by 2%; h\* &lt;= k/26 weakened to h\* &lt;= k; complex pairs never sampled. check\_thm9\_alg.py: K >= 2 instead of 25.
- check\_limit.py: lam without L; n1 = 1 at finite m; G dropped from T.  
Not caught

- check\_thm8.py passes when complex pairs are never reached, when Q >= k is never reached, and when every set is skipped. The counters are printed, but nothing asserts that they are nonzero (check\_thm9.py does this).
- check\_thm8.py passes with the gain constant 0.026 raised to 0.75, the source 1/8 raised to 1/2, B2 lowered by 100, A/om >= 3, and T without lam. These are true stronger statements at the sampled
  points or slack one-sided tests, so a pass says little about the constants.
- check\_thm8\_count.py, check\_thm9\_count.py: the weight s n replaced by s m in G1 is NOT caught, in 90 sets either. A wrong G1 therefore passes. My program takes G1 from section 0 and checks it by identity (0.1).
- check\_thm8\_count.py: passes when one ray in three fails. check\_limit.py: passes when all crossings are ignored.
- check\_thm9\_alg.py: passes with 0.7 lowered to 0.005; the ratio there is 1e20, so the test is not sharp.  
Silent skips

- check\_thm8.py: trajectories cut at p > 1e-9 and pairs with |om^2| &lt; 1e-9 S^2 are not counted; the other skips are printed (3,410 of 12,000 draws have h\_inf below the eigenvalue accuracy).
- count checkers: draws with R0 outside (1.003, 200) are mostly dropped, |R0-1| &lt; 0.003 always, and rays without a point become NaN, all uncounted. So only 2 of 190 sets lie below the threshold.
- check\_limit.py: R0 > 1 with no crossing on the grid is accepted and not counted.

## Fixes (old -> new)

1. 12.1. OLD: "chi increases on [0,aM], since at a critical point with chi &lt; 0, chi'' = m h' chi-psi' &lt;= 0 (a strict minimum would be needed before the zero; if psi and h are constant on an
 interval, chi' = (B+mh)chi-psi shows that chi' keeps its sign there)."  
 NEW: "chi increases on [0,aM]: w = chi' satisfies w' = (B+mh)w+(m h' chi-psi'), and the bracket is &lt;= 0 on [0,aM) because chi &lt; 0, h' >= 0, psi' >= 0 there (jumps of psi upwards lower w). If
 w(a0) &lt;= 0 for some a0 &lt; aM, then w &lt;= 0 on [a0,aM), so chi &lt;= chi(a0) &lt; 0 up to aM, against chi(aM) = 0."
2. 12.4 (vii). OLD: "ee > 0: >= 1.59g\*0.31" NEW: "ee > 0: >= 1.58g\*0.31" (1/0.63 = 1.587; the comparison still holds with room).
3. 9.8 (d), end of the list. ADD: "In all cases also W1 &lt;= 2e-4 (ee &lt;= 0: 0.43e^{-10.17}; ee > 0: 0.42e^{-7.9}, as sqrt(bk) &lt;= Gs; om^2 &lt;= 0: smaller)."
 9.8 (g). OLD: "k+1.21hs+mh &lt;= 3.25k." NEW: "k+1.21hs+mh &lt;= 3.25k, as W1 &lt;= 2e-4 by (d)."
 (With only the stated W1 &lt;= 0.0132 k/Gs the factor is about 3.39 and the conclusion still holds.)
4. Optional. M1 is a function in 11.1 and a number in 9.8 and 12.4: rename one. In 12.0 say that of the two equations only f2 = 1, that is m E\_N[h] = k, is used.
5. check\_thm8.py, before the last print: assert that the counters 'Q&lt;k', 'Q>=k' and 'Q&lt;k, complex pair' are positive. check\_limit.py: count or refuse R0 > 1 without a crossing. Count checkers: compare
 G1 with identity (0.1) at one point per set, and count dropped rays.

## What I would publish

- As theorems today, once sections 0 to 5 are confirmed by their referee and with fixes 1 to 3: Theorem 6 and Theorem 8.
- Only as "claimed, not verified" as far as my part goes: everything resting on sections 11 and 13 (Theorems 7 and 9), and the corollary of section 10, which I did not read as a referee.
- The counts for r > s are evidence only.

## Not checked

Sections 0 to 8, 10, 11 and 13 as proofs; whether section 0 states the model of the source paper correctly (paper not fetched); novelty; gamma > 0; no formal (Lean) check. My numerics are floating point, not certified.
