# Referee report: the constant in ClipAudit (referee: Claude Opus)

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

*Edited for publication: local paths, mentions of unpublished files, process details and guessed pronouns were removed or replaced. Nothing else was changed. The text quoted as "Old" and "New" belongs to the earlier draft.*

**Verdict: SOUND WITH FIXES.** No error in a theorem about (7) or G, and every number I recomputed agrees. One statement is false as written: the zero-ballot case of the rule "at least" (fix 1). The other fixes are a boundary point, clarity, credit and wording.

## 1. One line for every item
| item | verdict |
|---|---|
| Identity (1) | correct |
| Theorem A (even n, fair-walk bound) | correct |
| Theorem B (odd n, b>sqrt 2) | correct; the restriction is needed |
| Theorem C (tie is worst; invalid ballots; more candidates) | correct once "no comparison before the first valid ballot" is added (fix 1); (i)-(iii) correct. Rivest already states the tie and several-candidate claims (fix 5) |
| Staircase, section 5 | correct; every alpha is covered, not only grid points; one garbled sentence (fix 3) |
| Lemma 5 | correct (true constant about 0.952; 1.12 is generous) |
| Lemma 6 | correct |
| Closed end b>=4.5 | correct |
| Theorem 1 | correct; own scan agrees |
| Exceptions n=1, n=3 | n=3 correct for ">", one endpoint missing for "at least" (fix 2) |
| Sharp lower ends | correct; both failures reproduced |
| Theorem 2 | correct |
| Theorem 3 | correct, both directions |
| Table of first/last failures (0.002, 0.001) | all eight entries reproduced; "none" rows reproduced to 10^6 |
| Section 7a (all alpha: 350/333, 352/335) | correct; "exactly when" omits n=1 (fix 4) |
| Exact risks 1.0272, 1.1468, 1.5914 | reproduced (1.02718, 1.14680, 1.59137) |
| Corollary 4 | correct |
| Theorem 5 (G) | correct, parts (i)-(iii); own scan and own closed-end check agree |
| Percentages 5.4, 14.2, 6.9 / 5.7, 16.5, 12.2 / 32 | reproduced (section 5) |
| Conjecture 1 | n values are slightly off; can be settled, see a further file by the referee (not published) |
| Conjectures 2-4 | plainly labelled; one rounding slip (fix 8) |

## 2. Required fix
**Fix 1. Rule "at least" before the first valid ballot.** With a+b=0 the test 0>=b*sqrt(0) is true, so the literal rule "at least" accepts A at once (this happens whenever the first ballot drawn is invalid, and for v=0). Theorem C is then false for that reading. Rivest's own rule (3) is strict, so it is not affected.
- proof.md, section 4. Old: "Let v be the number of ballots for A or B, the walk moving only on them; the rule compares a-b with beta sqrt(a+b)."
  New: "Let v be the number of ballots for A or B, the walk moving only on them; the rule compares a-b with beta sqrt(a+b), and only once a+b>=1. (For the rule "at least" this must be said: 0>=beta*sqrt(0) is true.)"
- proof.md, section 4. Old: "(v=0: no comparison ever stops.)"
  New: "(v=0: no comparison is ever made.)"
- RESULT.md, "The rule". Old: "stop and accept the leader when (votes for A minus votes for B) >= b sqrt(votes for both)."
  New: "once at least one vote for A or B has been drawn, stop and accept the leader when (votes for A minus votes for B) >= b sqrt(votes for both). (Rivest's rule has > here.)"

## 3. Smaller fixes
**Fix 2. n=3, left endpoint.** proof.md, section 6, Exceptions.
Old: "so the formula is false exactly for alpha in (0.3177...,1/3) [">": beta(3,alpha)=sqrt 2>F]."
New: "so the formula is false exactly for alpha in (a,1/3), a=Q(0.4740)=0.3177..., for the rule ">" [beta(3,alpha)=sqrt 2>F]; for "at least" the point alpha=a, where F=sqrt 2, is an exception too."

**Fix 3. Garbled sentence.** proof.md, section 5.
Old: "The same argument holds verbatim for n_1<=n even when F is evaluated at n_1 only, because F increases with n."
New: "So F is needed at n_1 only and the risk at n_2 only: F increases with n, and so does R_n."

**Fix 4. n=1.** proof.md, section 7a.
Old: "So it holds for all alpha exactly when n is even and <=350, or n is odd and 5<=n<=333."
New: "So for n>=4 it holds for all alpha exactly when n is even and <=350, or n is odd and <=333."

**Fix 5. Credit.** Rivest says in section 4.1 that a tie is the worst case for two candidates, and argues for several candidates in section 6 (footnote 1 credits Philip Stark).
- RESULT.md, "Not new". Old: "Whether items 2 and 3 are in the literature was not checked here."
  New: "That a tie is the worst case, and the step to several candidates, are already stated in Rivest's paper (sections 4.1 and 6, the latter with credit to Philip Stark); item 3 supplies a proof covering every number of invalid ballots. Whether item 2 is in the literature was not checked here."
- proof.md, after Theorem C, add the same first sentence.

**Fix 6. Checks at fixed times (suggested).** proof.md, end of section 4, add: "If the rule is tested only at some of the times t (batches), the accepting event is contained in the one above, so the bound still holds."

**Fix 7. Two things about the checking programs that should be said.** RESULT.md, "Weakest steps", add:
"- check_large.py and check_largeG.py do not read cert_large.txt and cert_G_large.txt; they prove the range n>10^6 again with their own boxes. Those two files are records only.
- check_fail.py prints gaps and the first n but does not stop on them; the log must be read (gaps [], first 354 and 335)."
Better: assert both in check_fail.py: after the loop `assert not gaps and R[0][0]==(354,335)[e]`.

**Fix 8. Rounding.** CONJECTURES.md, item 4. Old: "ln(80743)/2.878=3.92". New: "ln(80743)/2.878=3.93" (3.9258).

**Fix 9. Conjecture 1, positions.** CONJECTURES.md, item 1. Old: "0.004446... (near n=10772) and over odd n (S_n=+1) 0.004596... (near n=11973)". New: "0.00444643960 (n=10774) and over odd n (S_n=+1) 0.00459611449 (n=11975)". The failures quoted in Theorem 1 at 10772 and 11973 are true; they are just not the extreme ones.

**Fix 10. "32%".** This is the value at n=100 and alpha=10^-10. It keeps growing as alpha falls (42% at 10^-13), without bound for fixed n because beta<=sqrt((n+1)/2).
- RESULT.md. Old: "At very small alpha it is wasteful (32% high at 10^-10)." New: "At very small alpha it is wasteful: 32% high at n=100, alpha=10^-10, and for fixed n the excess has no bound as alpha -> 0."
- proof.md, section 9. Old: "For very small alpha G is wasteful: up to 32% at alpha=10^-10." New: the same sentence.

## 4. Wording
No sentence says "Rivest was wrong" outright and none concerns a real election. These come too close, or can be read as advice:
- RESULT.md. Old: "[Rivest] fitted it to simulated values and proves nothing about it."
  New: "[Rivest] fitted it to a table of simulated values (n from 100 to 3,000,000, alpha from 0.01 to 0.5), says that the constant 1 makes it an upper bound for the values in that table, and asks for a proof of a simple formula."
- RESULT.md. Old: "so on all of Rivest's range [0.01, 0.5]". New: "so for every alpha between the smallest and largest in Rivest's table, 0.01 to 0.5". Same change in proof.md, Theorem 1 ("hence on Rivest's whole range [0.01,0.5]").
- RESULT.md, heading of item 4. Old: "**Where (7) fails.**" New: "**Outside that range.** Every failure below has alpha<0.0046, less than half the smallest alpha in Rivest's table; the paper makes no claim there."
- RESULT.md, item 5. Old: "What it adds is that it is true everywhere, and grows like ln ln n." New: "What it adds is a proof for all n>=100 and all alpha in (0,0.5], and growth like ln ln n."
- proof.md, section 0. Old: "F is a safe constant for the rule". New: "with the constant F the risk is at most alpha for the rule".
- proof.md, section 0. Old: "the infimum of safe constants" and "only "every b>beta is safe" is true". New: "the infimum of the constants with risk at most alpha" and "only "every b>beta has risk at most alpha" is true".
- proof.md, section 4. Old: "computed for a tie with all n ballots valid is safe for every number of invalid ballots". New: "computed for a tie with all n ballots valid, keeps the risk at most alpha, in this model, for every number of invalid ballots".
- proof.md, section 9. Old: "By Theorem C, G is then safe for any number of invalid ballots and further candidates (G>1)." New: "By Theorem C the risk with constant G is then at most alpha for any number of invalid ballots and further candidates (G>1)."
- "Corrected formula" (RESULT item 5, proof section 9) suggests that (7) was a mistake. New: "Another formula, proved for all n>=100 and all alpha".

## 5. What I checked
**Source** (arXiv:1701.08312v1). Formula (7), the odd-n convention (sum +1), sqrt(a+b) and the range of the table are quoted correctly. The abstract has ">=", equations (1) and (3) have ">"; the author treats both.

**By hand.** Every proof line by line: ratios (2), (3) and the small cases t<=8; Theorem C's three ratios; chord slope, cosh identity, total variation and Berry-Esseen step in Lemma 5; Harris step and monotone h in Lemma 6; the constants in all closed ends; Theorem 2 at n=30000; the cone and Cramer steps in Theorem 3; the transfer in Corollary 4; dD/du, discriminant and dD/dz in Theorem 5.

**Own programs** (fair walk times path ratio; and a direct walk without replacement).
- Exact path counts in integers against the floating program: no difference (49 values of n, 10 thresholds, both rules, both odd conventions).
- (7): every n from 4 to 20000, then blocks to 10^6: no failure with alpha>=0.005. All alpha at every jump, n=4..300: no failure; n=300..3000: failures for exactly the even n>=352 and odd n>=335.
- Largest risk/alpha over all alpha: n=333: 0.98351; 335: 1.00082; 350: 0.98344; 352: 1.00183 (one jump, alpha=2.1e-10); 354: 1.0215.
- Failures reproduced: n=10772 at 0.00444621 and 0.0044462, n=11973 at 0.00459591 and 0.0045959.
- G: every n from 100 to 3000, all alpha: no failure, worst ratio 0.98895 (n=101, b=sqrt 2); blocks to 10^6 (b in steps of 0.02): no failure.
- n>10^6: own fair-walk table to T0=4194304 at 257 thresholds; every author value I could compare at n=10^6 and T0 lies between my neighbours (250 rows of free_table, 960 of freeG_table). Risk/alpha at most 0.991 for (7) with b<4.5 and 0.970 for G with b<11; closed ends clear.
- beta(100,1/2)=1.1547 (=2/sqrt 3); the jump to sqrt 2 is at alpha=0.40882.
- Percentages on the same 119 cells, with my own betas: G 5.39, 14.23, 6.93; (7) 5.67, 16.51, 12.16; G at n=100, alpha=1e-10: 31.8.

**Author programs, by reading.** Program A: every operation rounded outward; comparison in 128-bit integers; dropped mass added to upper bounds and left out of lower bounds; exp, log and quantile come from interval arithmetic, not libm. Program B: the a-priori error bound is sufficient. A and B share no table (freeG_table.txt is read by largeG.py, and by check_freeG.py only to compare). All B programs share progB.py, and both sides share Lemmas 5 and 6. Files: chains start at 1/2, no missing link, each parity covered to the end (10^6 or 10^6+1).
check_G.py accepts a chain that stops at G>=11-1e-5; harmless, as the smallest end value in the files is 11.0106.

## 6. Planted errors (scratch copies, reduced runs)
| planted in | caught? |
|---|---|
| dpA.cpp: wrong denominator; ">" for ">=" | yes, by check_cert and check_G |
| dpA.cpp: dropped mass not counted; rounding downward in upper mode | no. Harmless here: B re-proves each certificate line, and the effect is below its slack |
| freeA.cpp, freeG.cpp: threshold one step late | yes (all rows) |
| freeA.cpp, freeG.cpp: dropped mass not counted | no; harmless, the second programs use B's own table |
| stair.py, stairG.py: rounding the wrong way; F or G taken at the wrong end of the block | yes |
| normcert.py (0.0775 for 0.075), gform.py (+0.001) | yes |
| progB.py: weight g too small | yes by check_cert; **not by check_G**, which never compares B's risk with A's |
| large.py: tail set to 0; largeG.py: Berry-Esseen term removed | **no**; check_large and check_largeG are separate proofs and compare nothing |
| closedG.py: 121 changed to 161 | no; the second check is a separate grid |
| failall.py: start at 400 | **no assertion** in check_fail; visible only in the printed "first 400" |
| check_ranges.py: claimed end moved by 2, either way | yes |

| altered certificate | caught? |
|---|---|
| cert_small, cert_mid_0, cert_mid_1, cert_G_small_0/1, cert_G_mid_0/1: alpha' lowered by 1e-6 relative, threshold +3e-6, block lengthened, line removed, block removed | yes, every one |
| cert_fail: alpha times 3 or divided by 3 | yes |
| cert_fail: line removed | **printed as a gap, but the program still ends "ALL OK"** (fix 7) |
| cert_large, cert_G_large: lines removed, one line garbage | **no; no checker reads them** (fix 7) |
| free_table, freeG_table: values changed by 1e-6 relative | yes, except 3 of 14 rows at b=4.51 for a change upward in free_table, which is the safe direction |
| betatab, betatab_odd: last digit changed by 1 | yes |

No uncaught error affects a stated result: B's own proof stands in each case, and my own programs agree in the ranges listed in section 5. Suggested: let check_G compare B's risk with A's, as check_cert does.

## 7. Trivial, classical, simpler?
- Tools (Ville, Harris, Berry-Esseen, Darling-Erdos) are classical, and RESULT.md says so. Theorems A-C are short and elementary. No novelty search was made.
- I found no shorter proof of the main theorems and no better formula of the shape tried. A further file by the referee, which nobody else has read and which is not published, sharpens Theorem 1 and settles Conjecture 1 to about 3e-11.

## 8. Not checked
- The full author runs were not repeated; the planted tests used reduced runs. The author's logs for the full runs were read.
- My scans use ordinary floating point. They are evidence, not certificates.
- G on 3000<n<=10^6: b grid of 0.02, so a failure confined to a narrower window would show only through the unresolved margin, which was clear.
- My n>10^6 checks use Lemmas 5 and 6 beyond T0 (plus a crossing-rate estimate that does not).
- (7) fails for every n from 3001 to 30000: author's certificate only.
- The constants quoted from Shevtsova, and the citations arXiv:2008.08536 and 1810.08240 eq. 11, were not opened.

Some of the referee's programs are in [programs/](programs/).
