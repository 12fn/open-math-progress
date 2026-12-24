# Referee report B

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *It is an edited copy: only paths, mentions of working files and notes on how the jobs were run were changed or removed. The folder `code/` is now `checks/`. `EXTENSION.md` was a second report of this referee; its content is now Theorem 13 in [proof.md](../proof.md). The programs of the referee are not published. The checks of the page were changed after this report, among them every one in which a planted error was missed here.*

*Written by an AI referee (Claude) in a session of its own. It covers Section 6, on four workers.*

**SOUND WITH FIXES**

Referee B: section 6 of proof.md, and the section 6 lines of RESULT.md and CONJECTURES.md. All theorems hold as stated. One remark after Theorem 11 and one conjecture are false at a corner of their region. The other fixes are wording. My programs were written before I opened theirs.

## One line per item
- Recurrence (9): RIGHT. Ranges for x_2 and x_3 are not stated (fix 5).
- Condition (J): RIGHT, all inequalities strict.
- Lemma Q: RIGHT, constant g/2 included.
- Inequality (10), symbols m_1, m_2, m_3: RIGHT.
- Theorem 10: RIGHT, on every boundary.
- Theorem 11, first statement and general statement: RIGHT. The remark after it: FALSE at v_1=v_3, v_2=v_4 (fix 1).
- Theorem 12, (16,32,18,31): RIGHT. (33,28,4,48): RIGHT. (4,1,9,8,10): RIGHT.
- "These two conditions are not enough": fully supported for n = 4.
- "Found only very close to the edge": fair for four workers, wrong if read to include five (fix 3).
- CONJECTURES 1: FALSE at v_1=v_3, v_2=v_4 (fix 2). Item 3 agrees with my search. Items 2, 4 and 5 not tested by me.
- Section 7 table, row check_four.py: INCOMPLETE about rounding (fix 6).
- RESULT, "other kinds of traps" ratios 0.9912, 0.99964, 0.9736: RIGHT.
- RESULT item 4, "we know the exact answer": leaves out a condition (fix 4).

## Required fixes (old -> new)

**1. proof.md, bracket after Theorem 11.** For v_1=v_3, v_2=v_4 the polynomial is z^3+az^2+z+a = (z^2+1)(z+a). The roots +-i lie on the circle, so by Lemma 2 the line does not balance from every start. Example (1,2,1,2): start (0, 1/6, 29/60, 19/30) returns after 4 items, nobody is ever blocked, and it is not the balanced state (0, 1/6, 1/2, 2/3).
OLD: `For v_1 closer to v_3 and v_2 close to v_4 this multiplier fails; no failure of balance is known there.)`
NEW: `For v_1 closer to v_3 and v_2 close to v_4 this multiplier fails. If v_1 = v_3 and v_2 = v_4 the polynomial is (z^2+1)(z+a) up to scale, so by Lemma 2 the line does not balance from every start; an example is (1,2,1,2). Elsewhere in v_1 <= v_3 < v_2 <= v_4 no failure of balance is known.)`

**2. CONJECTURES.md, item 1.** Same corner. Random lines aimed near it never hit it exactly.
OLD: `1. **n = 4, v_1 <= v_3 < v_2 <= v_4, v_1 < v_4: balance from every start.** Proved for v_1 <= (8/9)v_3.`
NEW: `1. **n = 4, v_1 <= v_3 < v_2 <= v_4, except v_1 = v_3 together with v_2 = v_4: balance from every start.** In the excepted case two roots lie on the unit circle and balance fails (Lemma 2), for example (1,2,1,2). Proved for v_1 <= (8/9)v_3.`
(The exception is exactly right for the root test: in this region (J) fails only there. The dropped v_1 < v_4 is automatic.)

**3. proof.md, last sentence of section 6.**
OLD: `These extra cycles were found only very close to the edge of the root region.`
NEW: `For four workers, extra cycles of this kind were found only very close to the edge of the root region (largest root above 0.998 in size). For five workers this is not so: (1,7,20,25,12) has largest root 0.79, v_2 < v_1+v_5, and an attracting cycle of period 3 with 57/65 = 0.877 of the best output.`
(This cycle: start (0,0,0,1/19,7/19). It is exact and checked; see EXTENSION.md. If you do not want the new example, end the sentence after "in size)" and write nothing about five workers.)

**4. RESULT.md, main result 4, and proof.md introduction.** If a root is larger than 1 in size, whether every start still reaches balance is open, also inside this part.
OLD: `If v_3 >= v_4 and v_2 >= v_1, we know the exact answer.`
NEW: `If v_3 >= v_4 and v_2 >= v_1, we know exactly when the balanced state is both stable and reached from every start.`
OLD (proof.md): `for four workers, an exact answer in one part of the speed space and further traps (section 6)`
NEW: `for four workers, in one part of the speed space, the exact condition for a balanced point that is stable and reached from every start, and further traps (section 6)`

**5. proof.md, Recurrence.**
OLD: `So x_2(k) = cT_{k-1}, x_3(k) = min(1-T_k, cT_{k-2}+bT_{k-1}), and for k >= 2`
NEW: `So x_2(k) = cT_{k-1} for k >= 1, and for k >= 2 x_3(k) = min(1-T_k, cT_{k-2}+bT_{k-1}) and`

**6. proof.md, section 7, row check_four.py, arithmetic column.** The 120 runs use settles(), which rounds to 40 digits and stops at distance 1e-9. They also skip lines within 1/60 of the edge.
OLD: `exact, except two scans marked float`
NEW: `exact, except two scans marked float and the 120 runs to balance, which are rounded to 40 digits, stop within 1e-9 of balance and leave out lines close to the edge of (J)`

## What was checked

**Recurrence.** By hand: cT <= x_2+bT, x_3+aT and 1, so y_1 = cT for every start, from the first item. Own event-driven simulator (moves workers from the rules, exact fractions): x_2 from k=1, x_3 and (9) from k=2, inequality (10) and the inequality of Theorem 11, on 1,500 random lines with many ties and starts at 0 and 1. No exception.

**(J).** Derived from the Jury test: |c|<1, p(1)>0, p(-1)<0, |b-ac|<1-c^2. Compared with numerical roots on 100,000 random cubics, no disagreement. On the boundary a root has size 1.

**Lemma Q.** Shifting an index changes a sum by a bounded amount because e is bounded. Fejer-Riesz applies to a cosine polynomial >= 0 and gives a real r. The symbol of (e_{k+1}-e_k)^2 is 2(1-cos w), hence g/2.

**Theorem 10.**
- Symbols by own sympy: residuals 0. m_3 = y(m_2-m_1).
- Separation: a compact convex set and a closed cone that do not meet are strictly separated. The vector is >= 0 because the cone contains all negative directions, and its supremum on the cone is 0, so h.m >= g > 0 on the curve.
- t=0, t>0, t<0 redone by hand, all correct. t>0 uses b-ac < 1-c^2 twice and a < 1+c. t<0 uses a+c < 1+b and b < 1+c. Equality min(a,b)=1+c is correctly excluded at t=0.
- Limit point 0 would need 0 = max(0,1). Impossible.
- Boundaries. v_3=v_4: covered. v_2=v_1: then (J) gives a<1, so with v_3>=v_4 (J) always fails and the theorem correctly says "no". Equality in (J): Lemma 2 gives starts that do not converge. min(v_2,v_3)=v_1+v_4: the cycle exists (checked exactly for (2,5,7,3) and (2,7,5,3)).
- 120,000 random lines (54,441 with v_3=v_4, some within 4e-6 of min=1+c, roots up to 0.998), one start each: all reach balance (double precision).

**Theorem 11.**
- K and all sub-identities by own sympy: residuals 0. K has degree one in b and in c, with no bc term, so both weighted means are valid.
- b=1: |p| <= 3-a because 1+a <= 3-a. 4(2-a)/(3-a)^2 > 8/9 for 0<a<1.
- b=a, c=0 and c=a: correct by hand.
- Limit point t=0 impossible; t>0 cannot equal (1-a)t.
- Own fine grid (95 a, 10 b, 6 c, 2,001 x): no negative K. K=0 only at c=0, b=1, x=-a/2, which is outside (c>0).
- 62,683 random points with K > 0.001 all satisfy (J). K is negative somewhere for both four-worker lines of Theorem 12, as it must be.
- 95,267 random lines (root below 0.9985): all reach balance (double precision).

**Theorem 12** (own simulator, exact)

| line | period | output (items per time) | ratio | blocked, by item | norm < 1 at power | largest root |
|---|---|---|---|---|---|---|
| (16,32,18,31) | 4 | 1454810/15131 | 1454810/1467707 | 2; 2; none; none | 2 | 0.99958 |
| (33,28,4,48) | 5 | 2102960/18617 | 2102960/2103721 | none; 2; 2; none; none | 2 | 0.99966 |
| (4,1,9,8,10) | 3 | 405/13 | 405/416 | 1; 1; none | 5 | 0.98763 |

No ties, so every decision is strict. Return matrices agree for steps in both directions. Root test by exact Hurwitz minors, all positive. The last worker is strictly the fastest in the second and third line, and the text claims it only there.

**Own search for other traps, n = 4** (double precision, outside the Theorem 4 family)
- 40,000 lines with largest root 0.90 to 0.98: none.
- 40,000 lines with largest root 0.98 to 0.9995: 6, all period 4. 6,000 lines still closer: 24.
- Last worker fastest, 11,675 lines: 2, both period 5.
- Climbing from these: smallest largest-root 0.99865; lowest ratio 0.9907 (period 4) and 0.99906 (period 5).
- Exact example a little further from the edge than theirs: (424,1014,464,1000), root 0.99873, period 4, ratio 0.99574.
So "very close to the edge" and a small loss are fair for n = 4. This is a search, not a proof.

**n = 5:** a period-3 trap with v_2 < v_1+v_5 is common far from the edge. The climb found largest root 0.54 (ratio 0.89), and elsewhere ratio 0.755. See EXTENSION.md.

**Their programs, planted errors**
- check_identities.py: 7 of 7 caught (both energies, Q, kappa, energy identity, one-step relation).
- check_four.py: 13 of 15 caught (signs in m_1, m_3, K, discriminant, both parts of (9), ratio, start, period, c-range too wide, dropped min condition).
- Not caught: a wrong sign of the y^2 term of m_2 inside multipliers() (a float scan; m_2 itself is checked symbolically elsewhere), and a swapped blocked label in cycles() (printed only, never asserted). My simulator confirms the printed patterns.

**Wording.** In section 6 and its RESULT lines: no claim of being first, nothing that says authors were wrong, no advice for warehouses. Conditions left out: fixes 3 and 4 only.

## Not checked
Sections 1 to 5 except as used here; the source papers and quotations (other referee); novelty; CONJECTURES 2, 4 and 5; the 9,000-line scan with 170 failures and the six slow lines (not rerun).
