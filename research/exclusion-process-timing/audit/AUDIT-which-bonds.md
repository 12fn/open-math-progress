# Second referee report: which bonds can gain?

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *It is an edited copy: only paths, names of working files, notes on how the jobs were run and one remark from memory about a published current were changed or removed. The programs have the names of this page. The letters of the draft became numbers in [proof.md](../proof.md): P is Theorem 10, Q is Theorem 11, R is Theorem 12, T is Theorem 13, U is Theorem 14, G is Proposition 16; Conjecture G is part of C4 in [CONJECTURES.md](../CONJECTURES.md). Conjecture S (one store of any capacity never gains) was proved by this referee in an addition to the report; it is now Theorem 15. The larger gains in the report are now used in Proposition 16. The programs of the referee are not published.*

*Written by an AI referee (Claude) in a session of its own. It covers sections 10, 11, 12 and 14 of the proofs and the matching conjectures.*

**Verdict: SOUND WITH FIXES.** No mathematical error found; no counterexample to any conjecture. The fixes are wording, plus one missing assertion in a program. Conjecture S has a short proof (in an addition to this report, which nobody had reviewed at that time).

| item | verdict |
|---|---|
| Theorem P, Step 1 (formula) | sound |
| Step 2 (four rows) | sound; own exact code gives the same four values |
| Step 3 (entry and exit, L>=4) | sound; every limit checked by hand and by exact numbers |
| Lemma E | sound, including the second application |
| Step 5 (all pairs) | sound |
| Lemma S | sound |
| Theorem Q | sound; own exact verifier |
| Theorem R | sound; own exact verifier, all eleven certificates |
| Theorem T | sound; p and "small" need a word (F1); L=4 polynomial sampled, not recomputed in full |
| Theorem U | sound; "small" needs a word (F2) |
| Proposition G | sound; own exact numbers; one guard missing (F6) |
| C1, C1', C3, C3', G | not refuted |
| S | not refuted, and provable |

## 1. Theorem P
- **Step 1.** Rederived by hand. The four rows were recomputed in exact fractions with each of the four bonds as counting bond: c/J = 5.9906e-3, 5.9615e-3, 5.1039e-3, 4.9146e-4.
- **Step 3.** (a) The inner motion is acyclic, its eigenvalues are real, and iw-A_in is invertible. (b), (c) Correct, including the bound on |h^e|. (d) A constant C contributes C/(iw), which is imaginary because C is real. The four
  weights and the sum S are right. No exchange of limits is hidden: w is fixed before e, so only continuity of the inverse at A_in is used, and the integral representation is used only for the limit operator. Uniformity in w is not needed and not claimed.
  Exact numbers at L=4,5,6 for e down to 1e-6: pi, h, each kernel and c/e^2 converge to the stated limits, with an error linear in e. "Then e small" is needed: at L=4, Lam=16, w=0.1, c is still negative at e=1e-2 and positive from about 1e-3.
- **Lemma E.** The coupling holds for time-dependent rates because the comparison process uses the maximum u. The constant 2u^2/R is right (blocked exit has rate at most u and probability at most u/R, and |s|_1 counts it twice).
  The contraction is that of the fixed m-site chain, so it does not depend on R. In the second application the first R is already fixed, and the u needed is the maximum rate at the other end bond; legitimate.
- **Step 5.** Every pair for L=3..30 (4956 pairs) falls in a case and the base chain fits. For all 52 pairs with L<=6, c>0 exactly at R=10^6. At R=10^3 some {0,3} pairs with a bond in front are negative, so "large R" cannot be relaxed casually.

## 2. Lemma S, Theorems Q and R
The form sum x^mu y'G y with x>=0 is enough on the simplex. All a_b(t)>=0 are covered, because (i) is multiplied by a_b(t). My verifier (written before opening `storage_certificates.py`) confirms all 13 certificate files
exactly: chain, J, c = gradient, identity after the repair, positive definiteness. The rate sets agree with the text. Multiples (change of time unit) and mirror images (particles and holes) are fine.
storage_certificates.py asserts what it needs about each file, but only prints which bonds vary and which rates are used; I compared these with the theorem by hand.

## 3. Theorems T and U
- **T.** Own symbolic run: N has 15 terms (L=2) and 1915 (L=3), all of one sign. At L=4 their N equals my exact value from the definition at 9 random rational points; I did not recompute all 511178 and 546299 terms independently.
  Sign counts re-read from the polynomial. The one coefficient +4 is absorbed: 4*7*9=252>=16 and 4*2*76=608>=16. Different Fourier modes do not interact at order eps^2; "bounded" suffices for convergence. The division is by |p(iw)|^2>0.
- **U.** Own leading minors for L=2..5: all non-zero with non-negative coefficients. (1,..,1) is in the kernel of rows and columns.

## 4. Proposition G
Own exact values: gain >= 2.2339788e-3 (L=4), >= 2.6931221e-3 (L=5). Lemma E carries any strict bound to larger L, so 0.22 % and 0.26 % are right.

## 5. Attacks on the conjectures (searches, not proofs)
| conjecture | search | result |
|---|---|---|
| C1 | 9094 climbs, L=3..7 (L=7: 133 only), rate ratios up to 10^7 | 621 double-precision "gains" up to 3.8e-9 at extreme rates; all 621 recomputed in 300-bit ball arithmetic, all negative |
| C1' | exact sign at 3694 points, L=5,6,7 (L=7: 150), rates 2^-15..2^15 | all negative. The floating ascents drift into rounding noise at extreme rates; only the top few of each were recomputed exactly |
| C3, C3' | 14959 climbs with pulses, L=4,5,6,7,9 (L=9: 99), total mass 0.02 to 30, free and equal means; seven structured orders | never above the bound |
| G | L=3..8 | larger gains than reported, but below 0.4 % (table below) |
| S | 20687 climbs (two seeds, 320 s), capacities 1..15 | eight "gains" up to 4.5e-10, all negative in ball arithmetic; now provable |

A climb that ends at a gain below about 1e-8 in double precision proves nothing; I list these because an unchecked reader could take them for counterexamples.

Best gains found, now with rigorous enclosures for the pulse protocols: 0.1111 % (L=3), 0.2255 % (L=4), 0.3263 % (L=5), 0.3825 % (L=6), 0.3884 % (L=7), 0.3290 % (L=8, short search).

## 6. Planted errors
| program | planted | caught by itself | rest |
|---|---|---|---|
| two_bonds_exact.py | 4 | 4 | |
| storage_certificates.py | 4 | 4 | |
| one_inner_bond_exact.py | 4 | 2 | alternating sign dropped; power of w off by one: both caught by one_inner_bond_check.py |
| equal_rates_exact.py | 3 | 3 | |
| pulses_exact.py | 3 | 2 | averages rounded down by 1 %: the program then prints a gain of 1.2 % and passes; pulses_check.py does not compare with it (by reading), so nothing catches it (F6) |

Corrupted certificates: a wrong c, J, varying set, rate or V is caught by both verifiers. Two changed G entries pass storage_certificates.py. Such a change is absorbed by the repair step, and the repaired identity and positive definiteness are still asserted, so no false claim gets through.
In one of the two (an entry with its sign flipped) my verifier, whose repair is different, refused. That is a difference in how much repair is tolerated, not a hole.

## 7. Required fixes
**F1, proof.md, Theorem T.**
* Old: `computes Re g_k(iw-A)^{-1}Q_k pi=F N/(d^2|p(iw)|^2) exactly, F and d polynomials with positive coefficients.`
* New: `computes Re g_k(iw-A)^{-1}Q_k pi=F N/(d^2|p(iw)|^2) exactly, F and d polynomials with positive coefficients and p(s)=det(s-A)/s, which is not zero at s=iw.`
* Old: `(The size of "small" depends on v and the rates.)`
* New: `(Computer-assisted, exact. The size of "small" depends on v and the rates; it is not estimated.)`

**F2, proof.md, Theorem U.**
* Old: `As above with the Hermitian part H(w) of (g_i(iw-A)^{-1}Q_j pi)_{ij}.`
* New: `As above with the Hermitian part H(w) of (g_i(iw-A)^{-1}Q_j pi)_{ij}; here p(s)=det(s-A).`
* Old: `So H(w)<=0 with kernel spanned by (1,..,1), for every w != 0. QED`
* New: `So H(w)<=0 with kernel spanned by (1,..,1), for every w != 0. QED (Computer-assisted, exact. The size of "small" depends on v; it is not estimated.)`

**F3, RESULT.md, item 1.**
* Old: `1. **Every pair (Theorem P).** For every L>=3 and every pair of bonds some protocol that varies only these two rates (sinusoidal) has J_per>J_av.`
* New: `1. **Every pair (Theorem P; four cases computer-assisted, exact).** For every L>=3 and every pair of bonds some protocol that varies only these two rates (sinusoidal, small variations; how small is not estimated) has J_per>J_av. The gains are small: the coefficient c/J is between 0.0005 and 0.006 in the four exact cases, and it is multiplied by the square of the small amplitude.`

**F4, RESULT.md, items 3 to 5.**
* Old: `3. **One inner bond (partial).** Any amplitude: no gain at nine sets of rates for L=3 and at equal rates for L=4 (Theorem R). Small variations: always a loss, for all rates, L<=4 (Theorem T).`
* New: `3. **One inner bond (partial; computer-assisted, exact).** Any amplitude: no gain at nine sets of rates for L=3 and at equal rates for L=4 (Theorem R). Small variations, how small is not estimated: always a loss, for all rates, L<=4 (Theorem T).`
* Old: `4. Small variations around equal rates always lose, L<=5 (Theorem U).`
* New: `4. Small variations around equal rates, how small is not estimated, always lose for L<=5, unless all bonds vary by the same function (Theorem U; computer-assisted, exact).`
* Old: `5. **Size (partial).** Gains above 0.22 % for every L>=4 and above 0.26 % for every L>=5 (Proposition G).`
* New: `5. **Size (partial; computer-assisted, exact).** The gains are small. Some protocol gains more than 0.22 % for every L>=4 and more than 0.26 % for every L>=5 (Proposition G).`

(Item 4 as written is false for a common factor in all rates, where J_per=J_av; Theorem U itself has the exception.)

**F5, CONJECTURES.md, G.**
* Old: `0.22 % (L=4), 0.27 % (L=5). Searches with a fixed number of pulses; larger L was hardly searched.`
* New: `0.22 % (L=4), 0.27 % (L=5); the referee found 0.326 % (L=5), 0.382 % (L=6) and 0.388 % (L=7). No search shows that the largest gain has been reached.`

**F6, pulses_check.py.** So that the averages in pulses_exact.py are compared with something.
* Old: `assert J/Ja-1>{4:.0022,5:.0026}[L]`
* New: `assert J/Ja-1>{4:.0022,5:.0026}[L] and abs(J/Ja-1-{4:2.23398e-3,5:2.69312e-3}[L])<1e-6`

and in pulses_exact.py

* Old: `assert g>BOUND[L]`
* New: `assert g>BOUND[L] and abs(fl(g)-{4:2.23398e-3,5:2.69312e-3}[L])<1e-7`

(Both edited lines were run and pass; pulses_check.py gives 2.233947e-3 and 2.693081e-3.)

Optional. CONJECTURES.md, S: once the addition has been reviewed, move S to the proved statements. storage_certificates.py: assert the expected varying bonds and rates per file. (Both have been done.)

Wording otherwise fine: "a mathematical model; no advice for cells or roads" is there, and "first" is never used as a claim.

## 8. Known theorems that make parts routine (from memory, not searched)
- Matrix-product stationary law and current of the open exclusion process (Derrida, Evans, Hakim, Pasquier): J_av at equal rates, (L+2)/(2(2L+1)).
- Attractive coupling (Liggett): (T1), (T2), Lemma E.
- Second-order (linear response) perturbation of periodic Markov chains: Step 1, Fourier modes.
- Gammoids and their rank (Perfect; Mason): Theorem 4 and the proof of S.
- Storage functions and dissipativity (Willems), sum-of-squares certificates on the simplex (Polya, Handelman): Lemma S.

## 9. What was not checked
- Novelty: no search.
- N at L=4 in full with independent code (9 points only); C1' beyond the listed exact points.
- storage_check.py, two_bonds_check.py, equal_rates_check.py and the search program: run or read, not audited line by line. Every other proof and check program ran unchanged and passed.
- one_inner_bond_exact.py was run through my own test, not from the command line for every (L,k).
- Sections 0 to 9 of the proofs were taken as refereed; I used (T1), (T3), Theorems 2 and 4 and Proposition 7.
- Extensions C1 (L=3, all rates) and C3 (L=4): not attempted.
