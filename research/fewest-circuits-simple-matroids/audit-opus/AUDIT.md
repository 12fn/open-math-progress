SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Referee: AI agent, 2026-12-23, independent of the author. No error found in any theorem. The fixes are one missing sentence in a proof, one wrong count, and three loose sentences in RESULT.md.

## Status per theorem
| Statement | Status |
|---|---|
| Theorem 1 (S_q >= 0, every simple matroid, every q >= 1) | proved |
| Theorem 2 (S_q >= T'_q in odd rank) | proved; one small gap in Prop. 9 (v = 5), closed in Fix 1 |
| Theorem 3 (values, exceptional ranges) | proved (uses Theorem 2, so also Fix 1) |
| Theorem 4 (uniqueness) | proved (uses Theorem 2, so also Fix 1) |

## The conjecture as printed
Both sources were opened with the fetch tool. 1998, section 3: the minimum "is attained precisely for the following configurations". The 2013 survey repeats it as Conjecture 1. No range of m is given.
Odd n, as printed: n independent vectors, "one extra vector" in [u_{n-1}, u_n], the rest "divided as evenly as possible" over [u_1,u_2], ..., [u_{n-2},u_{n-1}], "with lower indices having precedence".
So the plane [u_{n-2},u_{n-1}], which shares u_{n-1} with the 3-vector plane, is a smallest one. This is exactly P_{k+2} (+) lines with k smallest, and conj(n,m) is right. I recomputed it by dealing out vectors one at a time.
For odd n the text needs m >= n+1; conj(n,n) = 0 is the author's (harmless) addition, and proof.md says so.
"Precisely" can only mean uniqueness of the configuration. It fails for some small even cases ((6,10), (8,13), (8,14), and m = n+1), and the 1998 paper itself lists several minimisers for 7 vectors in R^3.

## What I ran (own programs, none of the author's code)
1. **Exhaustive search far beyond the author's 8 points.** If M has no coloop, some point e has c(M\e) <= c(M)(1 - 3/m), because circuits have at least 3 points. So all simple matroids with at most conj(n,m) circuits come from a pruned list on m-1 points by single-element extension
   (all linear subclasses of hyperplanes), plus coloops. With pruning off, the class counts are the known 2, 4, 9, 23, 68 (rank 3) and 3, 11, 49 (rank 4). Representable or not makes no difference.
   Result: the minimum equals Theorem 3 in every case with n < m and
   rank 3, m <= 18; rank 4, m <= 18; rank 5, m <= 19; rank 6, m <= 19; rank 7, m <= 20; rank 8, m <= 19; rank 9, m <= 15 (stopped there by hand). Nothing lies below the formula.
   The minimisers agree with Theorem 4 wherever it speaks, including K4, F7 and the ties. This is one program, but it shares nothing with the author's.
2. **Search for violations at larger or odder places.** 4915 matroids: PG(2,2), PG(2,3), PG(3,2), AG(2,3), AG(3,2), part of PG(2,5), M(K4..K6), M(K33), Petersen, R10, Dowling rank 3 and 4, Reid, Vamos, truncations, random line-closed sets over GF(2,3,5,7), random sparse paving matroids.
   S_q >= 0, and S_q >= T'_q in odd rank, for every q up to m+2. No violation; the bounds are attained for q = 2..7. No long annealing at large m was done; item 1 and the hand check made it pointless.
3. **Ranges.** The best sums of one plane and lines, for odd n = 3..25 and m < 5n+40. Deficits (all simple matroids; the first range is also the real one):
   n = 3: 1 at 6; 3 at 7. n = 5: 1 at 10-11; 3 at 12-13; 2 at 14. n = 7: 1 at 14-16; 3 at 17-19; 2 at 20-21. n = 9: 1 at 18-21; 3 at 22-25; 2 at 26-28. Both ends match Theorem 3 in all cases.
4. **Integer lemmas.** (T), Lemma 1 (57760 lists) and Lemma 2 (190590 multisets of groups), q <= 10, with x and sums beyond N: no violation.
   Proposition 11: exact maximum of Lambda under (1) against R for k = 3..11 and q = g+4..g+69 (594 cases). Always Lambda < R; the least slack is 1 at (k,q) = (3,5), 2 at (4,7), 3 at (5,10), then 32 and more.
5. **delta of planes**, by listing all extensions: F7 8, F7 minus a line 9, K4 5, two 4-lines 7, P_5..P_10: 3, 5, 8, 12, 17, 23. All at least the bound of Lemma 8.
6. The author's four programs, rerun in a scratch copy, all pass.

## The proof, step by step (hand check)
- **Lemma 1.** Pascal steps hold for negative arguments with C+. For i < 0 all C+ terms vanish. Capping a, c at i is right as C(0,2) = 0. The difference is w(w-1)/2: checked. Induction with x+b for x: checked. The second bound holds for every x; "N-x >= 2" is not needed.
- **Lemma 2.** After lists of length 1 are dropped, e2 >= 1, and B >= 1 for z >= 3, so E_g >= 1. f is affine in each E_g separately, so its maximum over the box is at a corner; corners mixing 1 and B are what the formula with (a,b) covers. Both cases recomputed.
- **Lemma 3, weighted Theorem 1.** Weights of circuits in (iii): C\e = X, so C determines X and then D; if e is in C the weight is x times as large, which only helps. Summing over transversals gives prod Y^g, that is W(M',Y). Types (i), (ii), (iii) meet one, two, at least three classes. The 4-sets in (ii) are circuits. The final identity was recomputed.
- **Lemmas 4, 6.** Q|F = M|F because Z is skew to F. The parallel case is included in delta. C = A u D, so different A (and different D) give different C. In the extra term each circuit meets exactly two classes in two points each, so it is in none of the other counts; classes whose lines pass through points of L are handled by the choice of a, which needs |L| >= 3 and nothing else.
- **Lemma 8, Prop. 9, Cor. 10.** All identities recomputed (X(2), X(3), X(b+1)-X(b), the factor (v-3)(v^2-7v-6), h(q+2) = T_q). v = 4, 6, 7, 8 are fine; v = 5 has the gap in Fix 1. For v >= 8, tau <= v(v-1)/6 is enough (at v = 8 the factor is 2 > 0, then increasing).
- **Prop. 11.** (1) with Lemma 8 forces q >= g+4. Split (2), both cases of (3), k = 3 (q = 5, q >= 6, second case), k >= 4 (q = g+4, g+5, larger, second case) and R were recomputed by hand. "M/L simple" (III) and "some heavy plane" are complementary, so nothing falls between them. (III) in rank 3 gives M/L of rank 1, in rank 4 rank 2; both are covered by Theorem 1.
- **Theorem 2.** M/L is simple in (III), so no si() is needed; minors keep "no F7-minor". T'_4, T'_5, T'_6 are below all other values as claimed.
- **Lemmas 12, 13, section 7.** Checked, including m = 7t+1 with q = 7. Leaving q = 5 out of Lemma 13 is right: uniqueness is false there for real vectors (4 or 5 minimisers, see [all-minimisers.md](../all-minimisers.md)). m = tq+2+j is unique for m > n; n = 2, n = 3, m = n, m = n+1 are fine.
- **Vectors.** K4 is e1, e2, e3, e1-e2, e2-e3, e1-e3: real, rank 3, no two parallel; with lines of 4 or 5 points in independent planes it spans R^n. A matroid with an F7-minor is not representable in characteristic other than 2. Right as stated.

## Required fixes
**Fix 1 (proof.md, Proposition 9, last lines).** tau <= 2 is stated for v = 5, but the quoted bounds give only tau <= 3.
Old: `v = 5: tau <= 2, c = 5 - tau >= 3 = f(5), equality for two 3-point lines sharing a point, P_5.`
New: `v = 5: two 3-point lines share a point and cover all 5 points, so any further line has at most one point on each of them, hence at most 2 points; so tau <= 2, c = 5 - tau >= 3 = f(5), equality for two 3-point lines sharing a point, P_5.`

**Fix 2 (RESULT.md, "Checked by computer").** The class counts for 1..8 points are 1, 1, 2, 4, 9, 26, 101, 950, sum 1094.
Old: `(1093 with at least one point, isomorphism classes; 950 on 8 points)`
New: `(1094 with at least one point, isomorphism classes; 950 on 8 points)`

**Fix 3 (RESULT.md, Prior work).** The survey repeats the theorem unchanged at m = 6. Its remark about P. Sellers concerns the list for 3, 4, 7 vectors, not m = 6.
Old: `The n = 3 statement fails at m = 6; the 2013 survey
  (doi 10.18514/MMN.2013.479) credits P. Sellers with pointing out a missing configuration, and asks the question for simple matroids (Problem 2).`
New: `The n = 3 statement fails at m = 6 (K4). The 2013 survey
  (doi 10.18514/MMN.2013.479) repeats it without that correction; it credits P. Sellers with a configuration missing from the 1998 list for 3, 4 or 7 vectors, and asks the question for simple matroids (Problem 2).`

**Fix 4 (RESULT.md).** The sources read do not contain the (3,6) example; the 2015 paper only restricts the range to m >= 8.
Old: `The case (3,6) is not new, see below; (5,10), (5,11)`
New: `We have not seen the case (3,6) stated in print, but the later paper of Szalkai and Tuza restricts the n = 3 formula to m >= 8, so it may be known; (5,10), (5,11)`

**Fix 5 (RESULT.md).** The conjecture includes uniqueness, so "true for all m when n is even" is too strong as written.
Old: `So the 1998 conjecture is true for all large m (indeed m >= (5n-1)/2 for the value), true for all m when n is even, and false for every odd n on the short range in 2.`
New: `So the 1998 conjecture is true, uniqueness included, for m >= 2n (n even) and m >= 3n-1 (n odd). Its value is right for all m when n is even, and for all m outside the short range in 2 when n is odd; on that range it is false for every odd n.`

Optional (proof.md, Prop. 11, case q = g+4). Old: `(proof of Lemma 7: the extension point is not parallel to a point of L)`
New: `(proofs of Lemmas 4 and 7: the extension point is parallel to a point a of L only if a lies on that line; directly, u, u' and any two points of L form a circuit)`

## How strong is it
Known before: rank 3 for m >= 8 and real rank 4 for m >= 24, values and minimisers. New, subject to the separate prior-work search: every rank >= 5; rank 4 for m < 24; all simple matroids (this answers the circuit half of Problem 2 of the 2013 survey, except the minimisers for m < 2n); the exact exceptional ranges.
Large m is not the easy part: a stability argument would give only a huge threshold. The closed inequality c >= C(q,2)m - C(q+1,3)n with its half-page weighted induction is the best thing here; even n follows from it at once. Odd n needs sections 3-5.

## Extension
[all-minimisers.md](../all-minimisers.md) (unrefereed at the time of this report) gives all minimisers for every m >= 2n, odd n: unique for all simple matroids, including m = (7n-5)/2, and the exact list of 5 (or 4) for real vectors when (5n-1)/2 <= m <= 3n-2.

## Not checked
Prior work (separate job). The 2011 rank-4 paper and the 2004 paper (not opened). Exhaustive lists beyond the sizes above. Minimisers for m < 2n. The guesses in CONJECTURES.md about finite fields. No Lean files exist. Refused by the tools: nothing except one `sleep` command.
The programs (enum2.cpp, lem.py, mat.py, conf.py) are in the folder [programs](programs/).
