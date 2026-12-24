# Referee report A

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *It is an edited copy: only paths, mentions of working files and notes on how the jobs were run were changed or removed. The folder `code/` is now `checks/`. The programs of the referee are not published. The checks of the page were changed after this report, among them every one in which a planted error was missed here.*

*Written by an AI referee (Claude) in a session of its own. It covers Sections 1 to 5.*

**SOUND WITH FIXES (proof.md sections 1 to 5 and what RESULT.md says about them)**

No theorem is false. One corollary line is false as written (Cor 3(c) at i = n), one remark miscounts, one proof clause is circular; the rest is wording. Section 6 was not refereed here, apart from the three exact cycles of Theorem 12.

## Verdict per item
| Item | Verdict |
|---|---|
| Section 1, model and formula (1) | Correct, matches both sources; (1) = my event simulator on 80,000 exact items |
| Section 1, unique balanced point, output formula (2), output >= v_n | Correct |
| Theorem 1 | Correct. Every case, a = b, a = 1, b = 1+a, b = 1 < a included |
| Lemma 2 | Correct; one clause of the proof is circular (fix 2) |
| Corollary 3 | (a), (b), (d), converse correct; (c) false for i = n (fix 1) |
| Theorem 4 | Correct; the remark after it miscounts (fix 3) |
| Theorem 5 | Correct |
| Theorem 6 | Correct for n >= 4; must say so, the set is empty for n = 3 (fix 4) |
| Theorem 7 | Correct, line by line, including "best possible" |
| Lemma 8, identity (6) | Correct |
| Theorem 9, (7), (8) | Correct; "the 1996 theorem" needs a word (fix 5) |
| 5c, 5d | Correct |
| Example (51,50,80,100) | Correct: 0.94706, sum 1.81 v_n |
| Example (14,2,1,20) | Correct: sum 17 < 20, left side of (7) = 3.18 |
| Example (1,1,2,2) | Correct (root -1) |
| Table of trapped lines, n = 4..8 | Speeds, periods, ratios, limits and root test all reproduced exactly |
| (16,32,18,31), (33,28,4,48), (4,1,9,8,10) | Exact cycles, root test passed, attracting, ratios right |
| Section 7 table | Two entries say too much, one program missing (fixes 7, 8) |

## 1. Is the cycle of Theorem 4 allowed by the authors' model? YES
Theorems 4 to 6 rest on items finished in time 0.
- 1999 paper, p. 489, Region 2: the positions after walkback alternate between (0, r1/(r1+r3), 1) and (0, 0, r1/(r1+r3)), rate 2(v1+v3). From the first point the next item takes time 0. This is Theorem 4 for n = 3.
- 1999 paper, p. 489, Region 3: (0,1,1), (0,0,1), (0,0,0), rate 3v3. Two time-0 items in a row, and the authors count them in the output.
- 1999 paper, p. 488: the time between items is (1-x_3)/v_3, with no exception for x_3 = 1.
- arXiv 2604.17127, 1.2.2: the item time is the smallest t with x_n(t) = 1, so 0 if x_n = 1; Lemma 2.1 sends (x,1) to (0,x).
So the authors include such cycles. If a reader still excludes them, Theorems 4 to 6 lose their cycle. The coexistence of a stable balance and an attracting slower cycle then survives for n = 4 and 5 only: in all three cycles of Theorem 12 every item takes time > 0 (checked exactly). Nothing in the text gives such a cycle for n >= 6.

## 2. Theorem 7
Checked by hand: the unrolled minimum; the option "1" (its path has value >= 1, so if it is the minimum then x_n = 1 and T_k = 0); a step back lowers the worker number by at most 1 and the first step from n can only go to n-1, so a path that ends at worker 1 meets n-1,...,1, at different times; one of any n consecutive T is >= 1/(1+S), so L depends on the speeds only; (5) for T_k = 0 needs only S < 1 and T <= 1; the limits; the exponential rate from Corollary 3; the self-reciprocal polynomial. (5) also held in 1,440 checks with the explicit L (exact at first, later rounded to 300 bits).

## 3. Theorem 1
(3) holds from k = 1 on. Both identities, and the completed square, expand to 0 in my own sympy program. Case A uses only a <= b and a <= 1 for the sign, so a = b is fine, and d > 0 up to b = 1+a. Case B: c > 0 since b^2(1-a)/(4a) < 1/4. The four "only if" cases cover the whole complement. Case a = 1: the invariant e_k^2 + b e_k e_{k-1} + e_{k-1}^2 stays exactly constant on 200 lines.

## 4. Theorem 9
Shifts are at most n-2, so N = K+n is enough. The Cauchy-Schwarz constant is exactly M_i. A_{K+n} - A_K is a sum of n bounded terms. The last step is right: 0 <= E(K+1) gives (1-C)A_K <= const. (6) was confirmed symbolically for n = 2..7 and on 12,786 exact items (6,513 blocked); (8) was never broken, largest quotient 0.58.

## 5. Attempts to break the theorems
Exact simulator: 5c rule = primitive matrix = root test on 363 speed patterns, n = 2..6; slab of Theorem 4 for n = 3..12, end points included; 5d at equality.
Floating point (long double, formula (1)), lines pushed to the edges, 12 starts each, up to 1,000,000 items: Theorem 1, 3,000 lines; Theorem 7, 3,000 lines (n = 2..7); Theorem 9, 1,500 lines (n = 3..6, left side of (7) up to just below 1). No failure. "Settled" means within 1e-9 of balance, or no blocking in the second half of the run. Controls outside the conditions are detected: all 2,400 runs with v2 > v1+v3, and 1,056 of 2,400 with S = 1.5.

## 6. Their programs, with planted errors
All five Python programs and slow_six.cpp rerun clean and give the printed numbers. 24 errors planted in the Python programs: 22 caught.
- check_identities.py 3 of 3; check_model.py 12 of 12; check_four.py 2 of 2.
- check_energy.py 4 of 5. Missed: `if c<1` -> `if c<9` in the list of examples. Harmless, since those lines do balance; the same change in the random test is caught.
- check_table.py 1 of 2. Missed: 9^(n-i) -> 8^(n-i). It prints a table for other valid speeds and never compares it with RESULT.md. My own program reproduces the RESULT.md table.
- slow_six.cpp: a line with v1+v2+v3 > v4 is caught by its assertion.

## Required fixes (old -> new)
1. proof.md, Corollary 3: `(c) v_i < C(n-1,i-1) v_n, hence V < 2^{n-1} v_n;` -> `(c) v_i < C(n-1,i-1) v_n for i = 1,...,n-1, hence V < 2^{n-1} v_n (n >= 2);`
2. proof.md, Lemma 2: `If d_n = 0 then z d_2 = 0, z d_3 = d_2, ...; z is not 0 (z = 0 forces r_1 d_n = 0), so d = 0.` -> `If d_n = 0 then z d_{i+1} = d_i for i = 1..n-1. For z = 0 this gives d_i = 0 for all i <= n-1; for z not 0 it gives d_2 = 0, d_3 = 0, ... in turn. So d = 0 in both cases.`
3. proof.md, after Theorem 4: `n-1 items are finished in one burst, n-2 of them at one instant, because workers 2..n all wait at the end. This is what the model's rules of section 1 give.` -> `all n-1 items of a period are finished at one instant: the first after the time 1/(v_1+v_n), the other n-2 in time 0, because workers 2..n are then all at the end. The model's rules of section 1 give this, and the cycles that [BBE99] lists for its Regions 2 and 3 contain such items too. The cycles of Theorem 12 (n = 4, 5) have no item finished in time 0.`
4. proof.md, Theorem 6: `Among lines that pass the root test` -> `Let n >= 4. Among lines that pass the root test`
5. proof.md, 5b: `(the 1996 theorem; a different proof)` -> `(for v_1 < ... < v_n this is the 1996 theorem; the proof here is different)`
6. proof.md, credits: `the remark that the 1999 statement has no published proof outside v_1 < v_2 < v_3` -> `the remark that the 1999 paper gives no proof outside v_1 < v_2 < v_3`. (Their words: "they do not provide any proof for the other values in this region".) RESULT.md, Credit: `the remark that a proof was missing for three workers outside v_1 < v_2 < v_3` -> `the remark that the 1999 paper gives no proof for three workers outside v_1 < v_2 < v_3`
7. proof.md, section 7, check_model.py: `all boundary cases` -> `the cycles of "only if" cases 1 and 2 (cases 3 and 4 are proved by hand only)`; and `cycle family n = 4..12 with output and slab` -> `cycle family n = 4..12 with output and slab (root test run for n <= 9)`. The code has no branch for v_1 >= v_3 > v_2 and skips the root test for n > 9.
8. proof.md, section 7: add the row `| check_table.py | prints the table of RESULT.md for n = 4..8 and asserts cycle, root test and ratio bounds; the comparison with RESULT.md is by eye | exact rationals |`
9. RESULT.md, status table: `Any n: a second condition that allows small departures from increasing speeds, for example (51, 50, 80, 100)` -> `Any n with v_{n-1} < v_n: a second condition, inequality (7) in proof.md, that allows small departures from increasing speeds, for example (51, 50, 80, 100)`
10. RESULT.md, below the table of trapped lines: `That follows from the model's rules.` -> `That follows from the model's rules; the 1999 paper lists three-worker cycles of the same kind.`
11. RESULT.md, status line: `nobody else has checked them` must be updated to what the two referees covered.

## Wording
No claim of being first, no "the authors were wrong", no advice on real warehouses. The 1999 statement is credited to its authors and the root test is said to follow from the 1996 paper. The 1999 quotations and page numbers agree with the page images.

## Not checked
- The 1996 paper could not be read by this referee. So these rest on the author's word: that it prints the matrix in terms of gaps, and that its simulations with work stations show behaviour depending on the start. Its title, volume, pages and abstract were confirmed, and the 1999 paper confirms balance for r_1 < ... < r_n.
- Section 6 (Referee B), novelty, the evidence in CONJECTURES.md, the search programs.
