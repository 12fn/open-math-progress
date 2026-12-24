SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

> *Notes added for this page. The report is edited only to remove mentions of working files and process details. Its folder `code/` is now [checks/](../checks/). The referee's own programs are not published; the second exact program on this page, `certify2.py`, was written by the session that built the page. Fix 11 is applied with one change: the exact set is `delta(t1) <= d < delta(t2)`, because two windows may touch.*

All theorems, lemmas and propositions survive. I found no false mathematical claim. The fixes are one wrong pointer, one missed printed slip in the source, one misleading definition of T\*, a few one-line proof gaps, one evidence claim without saved output, and wording.

## Verdict per item
| Item | Verdict |
|---|---|
| Source quotation, reading of the conjecture | Correct. Exact words "I conjecture that τ_\*=τ^\*." (Section 5.3) |
| Section 0, (0.1), (0.2) | Correct, including g2 >= 1/q and H'(1) = -1 |
| Lemma 1 (i), (ii) | Correct. V', B, B' at B = 0 and the chain for rho < 1/3 recomputed by hand |
| Theorem 1 | Correct. One sentence missing (Fix 2), one wrong pointer (Fix 1) |
| Critical dispersal | Correct |
| Theorem 2 | Correct. Ties need a word (Fix 4) |
| Theorem 3 | Correct. The ratio needs a definition (Fix 5) |
| Proposition 1 | Correct |
| Theorem 4, moment lemma, corollaries, 9/73, 3/11, 2/3 | Correct, constant 32/9 sharp, equality case included. One "<" should be "<=" (Fix 6) |
| Proposition 2 | Correct, also when S has eigenvalue 0 (only I-S is inverted) |
| Theorem 5 Steps 1, 2, 3 | Correct |
| Theorem 5 upper bound | Correct; "with multiplicity" needed (Fix 7) |
| Proposition 3 and both remarks | Correct |
| Section 6 (slips in the source) | Both are real; a third one was missed (Fix 8) |
| Table, all nine examples | Certified again by my own exact program: 2,2,2,2,2,2,2,2,3 windows at least |
| RESULT.md | Matches the proofs except Fixes 3, 9-13 |
| CONJECTURES.md | Item 1's evidence is not all on file (Fix 14) |

## 1. Source
- The model has two patches, S = [[1-d,d],[d,1-d]] (eqs (7), (20)), gamma_i = exp(-m_i tau)(1+theta tau a_i alpha_i/beta_i), and a separate m_i in each patch (Section 2.3: "per-capita mortality rate m_i in patch i").
- The only hypothesis is (1/2) sum theta a_i alpha_i/beta_i > (1/2) sum m_i. tau_\* and tau^\* are defined by r > 0 on (0,tau_\*) and r < 0 beyond tau^\*. So the conjecture says "exactly one sign change", as proof.md reads it. A tangency would break it too, and Theorem 1 counts tangencies.
- It is fair to say that the printed conjecture covers unequal mortality: the m_i are never set equal in the hypothesis. The one figure uses m = (.1,.1), and proof.md and RESULT.md say so.
- lambda decides persistence: the source says that the dominant eigenvalue of (20) is e^r, r > 0 gives permanence, and r < 0 gives global stability of the consumer-free state.
- Reading issue: this needs r = ln lambda. Formula (19) as printed is a weighted mean of logs, is never larger than ln lambda, and has a different sign in 1,032 of my 20000 random draws. So the sentence "they do not affect its use of the sign of r" must name the reading (Fix 8).

## 2. Hand check: points looked at hardest
- **(1.1), Lemma 1(ii).** With y^2 = Q-rho^2, X = s^2, the rho^2 terms of 4y(y-s)(log V)'/r cancel, the rho^4 coefficient is 3, and the rest is 1+4rho^3-3y^4+4y^3s-s^4, so B is right. At B = 0, 2rho^2 C - 12rho^4(1+rho)^2 = 2rho^2(1+rho)^3(1-3rho), as printed. The chain gives 1/9 = 27/243 against 4/243. V = m therefore has at most two solutions, and a double one is the only one.
- **Rolle at an endpoint.** The lemma counts zeros of f'' in the interior. If f had a triple zero at t = 0, the stated "at most 4" would not follow from that alone. The theorem is not affected: only f(0) = f'(0) = 0 is used, and then k interior zeros still force k zeros of f'' inside. Fix 2 closes it.
- **Case A.** If q g1(T1) >= 1, then lambda > q g1 >= 1 up to t0 and H(g1(t0)) = 0, so f(t0) = 1+c2 t0 > 0. Correct.
- **Theorem 2.** The identity for -tZ', the mean condition, the reduction to N(v), and N(v0) >= 0, N' >= 0 are all right. Z' > 0 is strict, so the crossing is simple. At t = T\*_1 and t = T\*_2 the sign of lambda-1 is clear.
- **Theorem 3.** C1+C2 = -4 is right. For e > 0 lambda > 1 on an interval before t1, so there are at least three crossings, and Theorem 1 caps them.
- **Theorem 4.** x_i <= u holds for every i because (1-pi_i)/pi_i <= (1-p)/p. The interpolation error has the right sign. E(1/w) <= h uses only sum pi_i c_i >= m. (3.4) is exact, and both K/W > 1+t/3 and K <= t^2/2 are strict, so kappa^2 eta > 32/9 is strict and the threshold itself gives a single switch. Converse: c_i >= 0 and strict mean condition are both right. S >= 0 is respected for d > 1.
- **Theorem 5 Step 2.** The order of choices is eta, (L0,v0), a, y0, D. It is consistent, because gam depends only on a and n. det(M - a y^2) = a y^3 needs exactly s = n^2/a. gam(0+) = a recomputed: the coupling is n and the gap is s(n+1)/n. th_{n+1} depends on n only.
- **Upper bound.** Total sum (n-j+1) = (n+1)(n+2)/2, minus 1, minus the zero at t = 0. Two windows that touch share a double zero, hence "with multiplicity".

## 3. My own programs (all written before opening theirs)
- **Theorem 1:** 91,306 random systems, counting crossings for all d in (0,1) at once from the extrema of 1/delta. Never more than 3 (mean c > mean m) or 2 (mean c < mean m).
- **Theorem 2:** 25,185 systems satisfying the hypothesis. Z was increasing in every one.
- **Theorem 4:** about 21,000 draws at or above the threshold or with d >= 1, always one switch. One apparent violation was a grid artefact: that crossing comes before t = 1e-9 (redone with 50 digits). Constructed failures at 99.9%, 99%, 70% and 20% of the threshold, for six laws pi, were all confirmed with 60 digits.
- **Table:** exact fractions, my own enclosure of exp, positive test vectors u with SGu > u or SGu < u. All nine pass, with column sums exactly 1 and irreducibility checked.
- **Hierarchy:** the recursion of Step 2 carried into S = I - eps^2 L with all entries positive, 900 digits. Sign patterns give 2, 3, 4 windows for n = 3, 4, 5. The troughs h - 1/2 = -.0436, -.0222, -.0133 agree with gam(1) - a.
- **n = 3, three windows:** none found. Weak-dispersal limit: 5.6 million systems, 4.6 million of them with two windows. Real model at small eps: 5.7 million systems, 4.6 million with two windows. The control finds 3 windows for n = 4 and none above 1 for n = 2. This is evidence only, and supports W(3) = 2.

## 4. Their programs
certify.py does prove strict inequalities. The exp bounds are rigorous (alternating tail, outward rounding). "-" uses the M-matrix pivot test with upper bounds, and "+" uses a negative leading minor with lower bounds. Column sums and symmetry are exact. It asserts S >= 0 but never tests irreducibility; every tabulated S has all entries positive, so nothing fails today (Fix 15).

Planted errors:
| Program | Planted change | Result |
|---|---|---|
| certify.py | clean | runs clean |
| certify.py | one c lowered by 1e-5 | passes, rightly: the changed system is still a true example |
| certify.py | d changed .105776->.106 | caught |
| certify.py | 9th Taylor factor wrong | NOT caught: no self-test of the exp enclosure (margins are larger than the error) |
| certify.py | column sum off by 1e-9 | caught |
| certify.py | 4-patch edge removed | caught |
| certify.py | reducible S offered | NOT caught: irreducibility is not tested (Fix 15) |
| check_algebra.py | clean | runs clean |
| check_algebra.py | C wrong | caught |
| check_algebra.py | K/W form wrong | caught |
| check_algebra.py | T3 cubic wrong | caught |
| check_hierarchy.py | clean | runs clean |
| check_hierarchy.py | edge weight doubled | caught |
| check_hierarchy.py | edge weight 5% off | passes: the test has slack; not an error in the theorem |
| check_theorems.py | clean | runs clean |
| check_theorems.py | sufficiency constant 9->8 | NOT caught at random; the matching change 9->10 on the other side is caught, so the constant is pinned from one side only |
| check_theorems.py | sufficiency constant 9->6 | caught |
| check_theorems.py | necessity constant 9->10 | caught |
| check_theorems.py | Theorem 2 condition reversed | caught |
| check_theorems.py | Theorem 1 bound 3->2 | caught |
| simulate.py | clean | runs clean |
| simulate.py | theta 1% off | caught |

So the inequalities rest on certify.py being read, which I did, and on my independent exact program, which agrees on all nine examples. limit_climb.py rerun by me: n = 4 best score .269, n = 5 best .218 (4 restarts each, positive = 3 windows), so the claim in CONJECTURES.md is true, but its output was not saved.

## 5. Standard or trivial parts, shorter proofs, effect size
- Standard: (0.1) and the monotonicity in d (reduction principle), the polynomial upper bound in Theorem 5 (Polya-Szego), Step 1 and Proposition 2 (perturbation theory), the moment lemma (a Chebyshev-Markov type bound by interpolation). Proposition 1 is calculus.
- The substance is Lemma 1, Theorem 2, the sharp constant in Theorem 4, and Step 2(b) of Theorem 5.
- I did not find a shorter proof of Lemma 1. The plain Polya-Szego count gives only 6 nonzero crossings for Theorem 1, so some such lemma is needed.
- A tidier form of Theorem 4: with y_i = 1/g_i - 1, lambda < 1 iff all y_i > -d and sum pi_i y_i/(y_i+d) > 0. It holds for every sign of q. Optional.
- The effect-size paragraph is honest about the small cases, but the ratio-10 figure belongs to an example that is not in the table, and the largest table row is left out (Fix 12).

## 6. Fixes (old text -> new text)
**Fix 1, proof.md, Theorem 1**
Old: `Both bounds are attained (Theorem 3, and Section 3).`
New: `Both bounds are attained: three crossings in Theorem 3; two crossings with c1+c2 < m1+m2 whenever some c_i > m_i and d is small enough (paragraph "Critical dispersal").`

**Fix 2, proof.md, proof of Theorem 1**
Old: `(or on the closure of J, where f is still smooth).`
New: `(or on the closure of J, where f is still smooth; if the endpoint is a zero of order at least 2, then at most 2 zeros lie in the interior, and this is all that is used below).`

**Fix 3, proof.md Section 2 and RESULT.md: T* is a delay, not a lifetime**
Old (proof.md): `how long patch i alone would persist.`
New: `the longest delay at which patch i alone would persist.`
Old (RESULT.md): `a second window needs the patch that alone would persist longer to have the strictly lower mortality`
New: `a second window needs the patch that alone would persist up to the longer delay to have the strictly lower mortality`
Old (RESULT.md, item 3): `the longer-lived patch has mortality >= the other's`
New: `the patch that alone tolerates the longer delay has mortality >= the other's`

**Fix 4, proof.md, proof of Theorem 2**
Old: `On (0,T*_1) both g_i > 1, on (T*_2,infinity) both < 1.`
New: `On (0,T*_1) both g_i > 1, on (T*_2,infinity) both < 1. If T*_1 = T*_2 this already gives at most one crossing, whatever the mortalities.`

**Fix 5, proof.md, after Theorem 3**
Old: `So the infimum of m1/m2 over failures of the conjecture is 1 and is not attained; the least c1/c2 is 1 and is attained.`
New: `So, writing each ratio as larger over smaller, the infimum of the mortality ratio over all cases with more than one crossing is 1 and is not attained; the least ratio of the c_i is 1 and is attained.`

**Fix 6, proof.md, Theorem 4, q < 0**
Old: `Otherwise 1-t < qe < 0`
New: `Otherwise 1-t <= qe < 0`

**Fix 7, proof.md, Theorem 5, upper bound**
Old: `W windows with lambda > 1 near 0 give at least 2W-1 crossings, so`
New: `W windows with lambda > 1 near 0 give at least 2W-1 crossings counted with multiplicity (two windows that touch share a zero of even order), so`

**Fix 8, proof.md Section 6 and RESULT.md last section: third printed slip, reading, tone**
The map printed just above (18), and (18) itself, have d and 1-d interchanged against (7), (9) and (20). In all 20000 random draws (18) equals the patch-1 share for dispersal 1-d, not d.
Old heading (proof.md): `## 6. Two slips in the source (they do not affect its use of the sign of r)`
New: `## 6. Notes on three printed formulas (with r = ln lambda, the reading stated after (20), none affects the source's results used here)`
Append to that section: `In (18), and in the map printed just before it, d and 1-d are interchanged relative to (7), (9) and (20); since the conjecture is for all 0 < d < 1, nothing here depends on this.`
Old heading (RESULT.md): `## Slips in the source`
New: `## Notes on three printed formulas`
Old (RESULT.md): `it should be ln(y g1 + (1-y) g2) = ln lambda.`
New: `we read it as ln(y g1 + (1-y) g2) = ln lambda, which is what the text after (20) states.`
Append (RESULT.md): `Formula (18) has d and 1-d interchanged relative to (20). None of this affects the question studied here.`

**Fix 9, proof.md, Theorem 2: tone**
Old: `In particular the source's conjecture is TRUE when m1 = m2.`
New: `In particular the single switch conjectured in the source holds when m1 = m2.`

**Fix 10, RESULT.md, plain statement: tone**
Old: `the conjecture is **true for equal mortality** (the case the paper illustrates) and **false in general; every counterexample needs unequal mortality**.`
New: `the conjectured single switch is **proved for equal mortality** (the case the paper illustrates) and **does not extend to every pair of unequal mortalities; all exceptions have unequal mortality**.`

**Fix 11, RESULT.md, item 2**
Old: `Two windows iff d lies between a local minimum of delta and a later maximum.`
New: `If mean c > mean m, there are two windows iff delta(t1) < d < delta(t2) for some t1 < t2.`

**Fix 12, RESULT.md, effect sizes**
Old: `Effect sizes are often tiny: |log lambda| per period is about .04 at mortality ratio 10, .0016 at ratio 5 with equal c,`
New: `Effect sizes shrink quickly as the mortalities approach each other: at the four listed delays of the first row |log lambda| per period is at least .19 (mortality ratio 1000); it is about .04 at ratio 10 (the example of code/simulate.py, not in the table), .006 at ratio 5 with c = (0, 6.475), .0016 at ratio 5 with equal c, 2e-4 for 10 equal-mortality patches,`

**Fix 13, RESULT.md: status and internal names**
Old: `**Read by its author only.** No referee, no second reader.`
New: `**Checked by one independent AI referee (all proofs by hand, all nine examples by a separate exact program).** No human reader yet.`
Old: `[working name] example the same at`
New: `the first example of the table the same at`
In code/certify.py: `'[working name]: m=(10,1/100) c=(50,1/10) d=3/10'` -> `'ratio 1000: m=(10,1/100) c=(50,1/10) d=3/10'`, then regenerate certify_out.txt. proof.md, first line: same change of status.

**Fix 14, CONJECTURES.md, item 1 (and append the n = 4, 5 runs to code/limit_climb_out.txt)**
Old: `26 restarts, best score about -0.804 (three windows need a positive score). The same program does find 3 windows for n = 4 and n = 5.`
New: `20 restarts (code/limit_climb_out.txt), best score about -0.804 (three windows need a positive score). The same program finds 3 windows for n = 4 and n = 5 (4 restarts each, best scores .269 and .218).`
Old: `Not tested: n = 3 away from the limit; n = 4 with 4 windows.`
New: `A referee's separate random search found no third window for n = 3, in the limit or away from it. Not tested: n = 4 with 4 windows.`

**Fix 15, code/certify.py (hardening)**
Old: `assert all(x>=0 for r in S for x in r) and`
New: `assert all(x>0 for r in S for x in r) and`
(All nine S pass; this proves irreducibility.)

## 7. Wording
No sentence claims to be first, and none gives advice on real populations; RESULT.md disclaims both. The sentences that could read as "the author was wrong" are covered by Fixes 8, 9 and 10. "The author called the matter open (a conjecture, not a claimed theorem)" is good and should stay near the top of anything published.

## 8. Not checked
- No novelty search (by instruction). I did not open the arXiv version, only the published text.
- Polya-Szego Part V, Problem 75 is cited from memory; I did not look the page up. The count itself is the standard one.
- W(3) = 2 remains a conjecture. Ring and lattice dispersal untouched.
