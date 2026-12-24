# SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

*Second report on the shoe part. "proof.md" in it is now [shoes-every-n.md](../shoes-every-n.md), and the programs it names are in [checks-every-n](../checks-every-n).*

# Shoes, every number of colours: blind referee report, 23 December 2026

Read by a Claude agent on our other machine. Object: a copy of the draft, read only. My exact program for small numbers of colours was written before I opened the authors' programs, but after I had read about the first third of proof.md. No step of the hand proof is wrong. The full certificates pass here. The fixes concern the claim that everything was certified twice, one missing half-sentence in Theorem 1, and small things in the programs.

| Part | Verdict |
|---|---|
| Statement against the source question | SOUND WITH FIXES (Fix 2) |
| Section 2, tools | SOUND |
| Section 3, only one colour in S | SOUND (first program); the second program had a hole (Fix 1a) |
| Section 4, Lemma 4 and the windows | SOUND |
| Section 5a, n = 2..3000 | SOUND, full range rerun |
| Section 5b, Lemma L, n >= 3000 | SOUND |
| Section 6, no zero weight | SOUND; first program rerun on samples, own certificate on the full range; the second program had a hole (Fix 1b) |
| Section 7, U0 to U4 | SOUND |
| Theorem 1 and Corollary 2 | SOUND WITH FIXES (Fix 2) |
| Theorem 3 (speed) | SOUND; constant recomputed with mpmath, their ball arithmetic not rerun |
| Theorem 4 (second question) | SOUND; computed part rerun with their second program only |
| "Certified by two programs" (status line, RESULT.md, Section 9) | NOT TRUE as written (Fix 1); true after the repairs made here |

## The source question
Arratia and DeSalvo (v2, Section 9.2) write: "we do not have evidence for the analog of Conjecture 2". Conjecture 2 says that for every n the maximum of D over distributions on n + 1 colours is reached by some p(n, x). Left shoes come at times 1, 3, 5, …, right shoes at 2, 4, 6, …, and Y is the colour at the first time a left-right pair exists. proof.md uses the same definitions. One difference: in the paper's (18), x lies in [1/(n+1), 1). See Fix 2.

## Is there a gap in n? No.
| Step | Ranges |
|---|---|
| Section 3 | 2..200 one by one (b >= 0.01; needed: 0.0165 at n = 200, more below). n >= 200 with b >= 0.005 settles 200..2000 (needed: 0.00522). n >= 2000 with b >= 0.001, and U2 for b <= 0.001 |
| Sections 4 and 5 | 2..3000 one by one; n >= 3000 through eps <= 0.0184, U1 and Lemma L. The change at 3000 uses M_n >= M_3000 and Lemma 4 down to eps = 0.018 < 1/sqrt(3000) |
| Section 6 | m = 1 (U0), 2..10100 one by one, m >= 10^4 (U4) |

The recorded outputs contain every n of 2..3000 and every m of 2..10100, all OK.

## Hand proof
**Section 5 first.** I rederived all of it.
- 5a: the interior critical point and (5.1); the split by (a, b'); the derivatives of L_i; the three cases i = 4, 5, 6 (equality at w = sigma²/4 for i = 6); negative association; both uses of Jensen; the bound for the mean of nu and its monotonicity in V; the range of s and V; the tail and the cut.
- 5b: the word sorting; the factor 1/6 as an average of the fourth derivative; Q' and Q''''; the regrouping; both neighbour inequalities; all indices, k = 4 included; the brackets 6k(k-1), k(k-1)(2k+14), -2(k+1)k(k-1); the cases k <= 3; the bound for Lambda.

Numerical tests against the definition:
- (5.3): 700 cases, no violation, largest ratio 0.06. (5.2): no violation.
- The bound of 5a lies above the true second derivative at 70 random points with unequal weights. The true ratio in (5.1) was at most 0.014 at the ten points tried near the maximiser, so there is much room.

**The rest.** I checked by hand: (2.1); (3.1) to (3.2); threshold, weight count, split; the derivative and the tail in Lemma 4; the formula for Z and Phi; the comparison of sum and integral in Section 7 (loss at most b0 times the upward jumps); U4 term by term; the expansion in Lemma 5; all of Section 10: Lemma A, Lemma B, coin, convex order, (10.2), (10.3), both sign cases for a_M. All correct.

**Own numbers.**
- Search from the definition over all distributions on 2 to 5 colours (194 starts): every start ends at p(n, x), with D = 0.03865597, 0.06698055, 0.08321106, 0.09429961.
- (2.1) agrees with the chain in exact fractions for 60 random distributions.
- c* = 1.562239440914718, l* = 0.1998086740531323, kappa' = 0.29012716563677835. sqrt(n)(l* - M_n) for n up to 16384 extrapolates to 0.29010.

## Programs, line by line
**Interval class iv.h.** Every operation rounds outward. The own exp has a valid remainder. 20,000 random tests against exact fractions gave no violation. The library's exp and log are used only for cell edges and box centres, with slack 1e-12 and 1e-9. No lgamma. No assert.

**certS, certC, certZ, certU, certM.** They compute what proof.md says. Limits on boxes and widths lead to FAIL, not to a silent pass. If d_n were too large, the windows of certC and certZ would shrink and the test would pass wrongly, so I checked d_n: the routine stays below the true D at 24 points, and my own maxima M_n for n = 200, 2000, 3000 and 10050 agree with the printed digits of the values that certS and certU use (nine digits for n = 2000, 3000, 10050).

**Planted faults.**
| Fault | Result |
|---|---|
| certC: target 4x² instead of 8x² | FAIL at n = 20, 300, 3000 |
| certC: negative association removed | FAIL at n = 20, 300, 3000 |
| certC: d_n raised by 0.002 | passes, as explained above |
| certZ: one coefficient of Phi doubled, or one tripled | FAIL |
| certS: one of the two large colours dropped, or threshold switched off | FAIL |
| certS, all n >= 200: d = 0.178 instead of 0.18034 | passes |
| certS, all n >= 200: d = 0.175 | FAIL |

So the margin in Section 3 for n >= 200 is at least 0.002 in D. It is less tight than Section 9 suggests.

## Findings

**Fix 1 (medium; the theorem does not depend on it). Two computed parts were not certified by the second program.**

(a) *Section 3, n = 2..114.* Mode `S` of ref_cert.cpp starts at b = 0.9999/sqrt(18.5(n+1)). That is enough only for c <= 4.18. For small d_n, c can be larger: up to 6.72 at n = 2, where b >= 0.0850 is needed and only b >= 0.1342 was covered. Repair: in `partS`, after the loop for `cm`, add
`if(n>0) bmin=.9999/sqrt((n+1)*(1+cm*cm));`
With this line it passes for n = 2..114 ([ref_fixed.cpp](ref_fixed.cpp), run here).

(b) *Section 6, m above about 3086.* Mode `Z` treats blocks of m with one window and uses Lemma 4 inside the block. Lemma 4 is certified only for eps >= 0.018, that is m <= 3086. Repair: [myZ.cpp](myZ.cpp), which needs neither Lemma 4 nor U1, passes for all m = 2..10100.

Replacement for the third sentence of the status line of proof.md: "Every computed part was certified by two programs that share no code, except the constants of Section 8, where the second computation gives floating-point values only (Section 9). For n <= 114 in Section 3 and for m > 3086 in Section 6 the second program first covered too little; the referee repaired the first and wrote a new program for the second, and both pass."

In RESULT.md replace "each computed step by two programs, except the constant in item 3" by "each computed step by two programs, two of them after a repair by the second referee, except the constant in item 3".

**Fix 2 (low). The range of x in Theorem 1.** The paper's family needs x >= 1/(n+1). Replace "is some p(n,x), 0<x<1, up to the names of the colours" by "is some p(n,x) with 1/(n+1)<x<1, up to the names of the colours". Add at the end of Section 6: "For n = 1 name the heavier colour special; equal weights give D = 0. For 2 <= n <= 10100 the certified windows have x(n+1) >= 1.48. For n >= 10^4, c >= 1.13 gives x/q = c/sqrt(n) > 1/n, so x > 1/(n+1)."

**Fix 3 (low). Exit codes.** certS, certC, certZ and certU return 0 also when they fail; certC and certZ print no summary; certS prints "ALL OK" for an empty range. Return the number of failures and print the number of n done.

**Fix 4 (low). certU, comment on the U3 tail.** c goes up to 2.4, not 2.1, and e^{-1.2t} is not shown for tiny rho and very large t. Replace by: "tail t>=40: H<=(4 s^4(2.4+1.42+2s)+6s^3) e^{-1.1t}, decreasing, < 1e-9 in total" (the value is about 7e-11).

**Fix 5 (low). Second program, threshold table.** `Rho::cell` and `Rho::direct` use the bound for Y_a only at the upper end of the x-cell. No reason is given why this is the worst point. 83,709 random tests found no violation. Use an interval for x, as certS does, or add a proof.

**Fix 6 (low). certD.py.** The centre of a box is rounded, but the radius is not enlarged for it, so neighbouring boxes can miss a sliver of about 2^-100. Take the radius as the larger distance from the centre to the two ends. second_D.cpp has no such sliver.

**Fix 7 (cosmetic).** iv.h says that only + - * / sqrt are used; certS and certM also use library exp and log for cell edges. certS refers to "part 4" and "Lemma M", which are now Section 3 and Blanking. In Section 9 the row "q+sigma <= 1" says "none" for the second program, but mode `L` tests it on every box.

## Shorter proofs
1. *The condition q + sigma <= 1 in 5a is not needed.* Put the factor max(1, q+sigma)^3 into the tail bound. The exponents that occur are k-3, k-2 and k-1. Then cutcond.cpp and the argument for n >= 61 can go.
2. *Section 5a can stop at n = 1150.* Lemma L already works from there with the window of Section 4 (second program, mode `L`, ratio at most 0.88). That saves more than half of the certC time.
3. *Section 6 without Lemma 4 and U1.* For a block [m1, m2], X - Y(x, 1/m) <= X(c_hi) - Y(x_lo, 1/m1) with x_lo taken at eps = 1/sqrt(m2). The tail is at most 8 E(1-w_k)^k times the geometric rest. All of 2..10100 took 344 s.

## What was rerun
One process, one thread, nice 19, each piece at most 300 s, no pause needed. Total 3,537 s.

| Program | Range | Time | Result |
|---|---|---|---|
| certS | n = 2..200, **full** | 26 s | OK, same output as recorded |
| certS | n >= 200 and n >= 2000, **full** | 16 s, 126 s | OK |
| certC | n = 2..3000, **full**, 14 pieces | 2,260 s | OK, same output as recorded |
| certM, certU, cutcond | **full** | 167 s, 297 s, 1 s | OK |
| certZ | m = 2..300, then every 47th: **509 of 10,099 values** | 300 s | OK, same lines as recorded |
| [myZ](myZ.cpp) | m = 2..10100, **full** | 344 s | OK |

After that, as separate small runs: second_D.cpp in full (OK, 192 + 5251 boxes), and the repaired mode `S` for n = 2..114 (287 s in three runs, OK; one run was cut at n = 69 and continued at 70).

**Not rerun:** certZ on the other 9,590 values (I estimate about 3.5 hours for all of it; myZ covers them); certD.py and const.py (python-flint is not installed here); the other modes of ref_cert.cpp; the authors' check and search scripts.

Own programs published here: [exact.py](exact.py), [myZ.cpp](myZ.cpp), [ref_fixed.cpp](ref_fixed.cpp). The others were working files. No one is claimed to be first here; I did not search the literature.
