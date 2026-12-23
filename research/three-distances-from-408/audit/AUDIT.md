SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

*(Notes for this page: the draft had 54 plan files; the three that the proof does not use were left out, so 51 remain. `rows2.txt` was merged into `rows.txt`. The file paths inside the programs were changed to fit this folder.)*

Referee report (one circle balanced at distances 1, 2, 3 for every order n >= 408). Referee: Claude (Opus), 23 December 2026. AI referee, no human has read the proof.

The theorem stands. I found no error in the mathematics and no false order in the list of open orders. The text has two gaps that a reader who checks it will hit (fixes 1 and 2). Without fix 1, condition 5 fails for 24 of the 54 plan files (23 of the 51 plans in the table). Without fix 2, the group sizes printed in 5.2 stop at order 49,284, not 60,000. Both are closed below. There is also one false statement of fact (fix 3) and three small ones.

## Verdict on each claim

| claim | verdict |
|---|---|
| Cutting rule (1), Section 1 | proved |
| Design, join, product counter, statement (3), Section 2 | proved |
| Switch table, Section 3 | proved (finite check redone) |
| Proposition 2 | proved, with two small gaps in the text closed (fix 4) |
| The plans satisfy conditions 1 to 5 | proved, with a gap closed (fix 1: reversed circles are needed) |
| Explicit list: 273 to 4487, 4138 orders | proved by computation. All 4138 rebuilt and counted with my counter |
| Section 5.2, orders 408 to 60,000 | proved, with a gap closed (fix 2: three group sizes are missing from the text) |
| Lemma 3 and Section 5.3 | proved |
| Theorem 1, n >= 408 | proved |
| Open orders from 17 on (306 orders) | exactly the complement of what is proved |
| Orders 2 to 8 impossible | 2 to 5: exhaustive search reported by the source. 6 to 8: exhaustive search of the base page, rerun here. No paper proof |

## Required fixes

**Fix 1. Reversed circles (proof.md, 5.1 and end of Section 4).** `check_plans.py` and the builder use each listed circle and also its reverse. The text says only listed rows are used. With the listed circles alone my checker finds condition 5 violated for some block size in 24 of 54 plans, among them 37.33.3, 23.21.3, 243.31.5 and every 243 plan with a+e = 38 except (19,19). With the reverses all 54 pass. (54 is the number of plan files. The table lists 51 of them, and 23 of those 51 need reverses.) A reversed circle is a circle, so only the text is wrong.

Old (5.1):
> * 17 to 39, 41 and 43: developed rows, `work/data/rows.txt` and `work/data/rows2.txt`. Each has a distinct window.

New:
> * 17 to 39, 41 and 43: developed rows, `work/data/rows.txt` and `work/data/rows2.txt`. Each has a distinct window. The reversed word of a circle is again a circle of the same order, because reversing turns the pair (x,y) at distance j into (y,x) at distance j. It counts as a known circle too.

Old (end of Section 4):
> For the orders v in condition 5 it uses only listed rows, all with 17 <= v <= 39.

New:
> For the orders v in condition 5 it uses only the circles developed from the listed rows and the reverses of these circles, all with 17 <= v <= 39. The reverses are needed: with the listed circles alone, condition 5 fails for 24 of the 54 plan files.

**Fix 2. Group sizes in 5.2.** The ten sizes printed there reach nothing above 36·1369 = 49,284. `ranges.py` also uses 37·D for D in Q, D >= 37, but the text does not say so. The three sizes 37·41, 37·43, 37·47 are enough. With them my own program gets exactly the published list up to 60,000.

Old:
>     243, 19·19, 23·17, 23·19, 25·19, 23·23, 25·25, 27·27, 31·31, 37·37

New:
>     243, 19·19, 23·17, 23·19, 25·19, 23·23, 25·25, 27·27, 31·31, 37·37, 37·41, 37·43, 37·47
>
> (`ranges.py` also tries the further sizes 37 D of Section 5.3. They are not needed below 60,000. The first ten sizes reach every order from 408 to 49,284.)

**Fix 3. Even group sizes (5.1).** The sentence is false for 16 and 32. For g = 16 the group circles have order 17 (common point), and for g = 32 they have order 32 or 33. All three are listed rows, and `explicit.sh` uses one circle per group there. Only 64 and 128 use two.

Old:
> For the even sizes g = 16, 32, 64 and 128 there is no known single circle to start from, so two circles are used on each complete group and both are attached.

New:
> For g = 64 and 128 there is no known single circle to start from, so two circles are used on each complete group and both are attached. For g = 16 and 32 one circle per group is used, of order 17, 32 or 33. In some entries up to 7 further groups are cut down to a single point each. Such a group has no pairs inside and needs no circle.

**Fix 4. Two missing words in Proposition 2.** As stated, the conditions do not say that some block stays uncut, although "is in K" needs it (the proof appeals to "all plans used"). Nor does the proof say why the main circle carries a cut. The numbers of block cuts in the files are 90 to 190, always below f².

Old (condition 1):
> 1. No state has two block cuts, and each of the k groups has exactly one group cut.

New:
> 1. No state has two block cuts, there are fewer than f² block cuts, and each of the k groups has exactly one group cut.

Old:
> All circles carry cuts, so by condition 3 the result is one circle.

New:
> The plan has at least one block cut: with group cuts only, (1) for a = b = 0 would force A to be the identity, because the cuts lie in different groups, and S∘A would have k cycles. So all circles, the main circle included, carry cuts, and by condition 3 the result is one circle.

Old:
> The plan has at most 10 block cuts per switch, and in all plans used fewer than f² in total. So some block has no block cut, and its window W' survives.

New:
> By condition 1 some block has no block cut, and its window W' survives.

**Fix 5. Credit for orders 2 to 8 (Section 6).** [E] says nothing about these orders. The source covers orders up to 5.

Old:
> Orders 2 to 8 are impossible ([base README](../../circular-designs-every-distance/README.md), [E] and Aldred, Bailey, McKay and Wanless). Orders 9 to 16 were not studied here.

New:
> Orders 2 to 5 are impossible already for two distances (exhaustive search by Aldred, Bailey, McKay and Wanless). Orders 6, 7 and 8 are impossible by the exhaustive computer searches of the [base README](../../circular-designs-every-distance/README.md). Orders 9 to 16 are open and were not studied here.

**Fix 6. Programs (Section 7).** `check_plans.py` does not reject every damaged plan cleanly. If the join parameters are damaged so that P is not a permutation but the six maps still pass, its function `orbit` never returns and fills the memory (seen with 37.33.3). It never accepted a bad plan.

Old:
> It rejects five plans that were damaged on purpose |

New:
> It rejects five plans that were damaged on purpose. If the join parameters are damaged, it may run without end instead of rejecting |

Not required: the folder also holds plans 17.17.1, 37.21.1 and 243.21.3, which are not in the table of Section 4. `ranges.py` takes every file in the folder. I used only the table, and the result is the same.

## What I checked

1. **Definitions.** Crossref confirms title, authors, volume and pages. I read the open copy. The object is their "idempotent Eulerian circular sequence": one circular word of length n(n-1), each ordered pair of different letters once. Their question on p. 949 ("It remains an open question as to what other examples of this type exist") is about one such sequence, so about a single circle and not a collection. Proof and base page use the same object. If a collection of circles were allowed, the statement would be much weaker and not new (see the base page).
2. **Cutting rule.** Redone. L_a and R_b are 3-a+b apart, so the pairs at distance at most 3 are exactly those with b <= a. Two cuts at least three steps apart are never crossed by one pair of distance at most 3, before or after, because every segment has length at least 3. This includes a circle with one cut, whose segment is the whole circle. Repeated letters between windows do no harm, since (1) is an equality of multisets of actual pairs. Joining a cut to itself changes nothing. The successor is S∘A.
3. **Table.** All six equalities hold. No two cuts are forced to agree in two places, so the table is compatible with distinct windows and with blocks that meet in one point. L0 is free. (`programs/switch_table.py`)
4. **Join and counter.** All 67 listed joins: one cycle and the six bijections, with my own field arithmetic. For the products 7·11·7, 7·7·7, 11·7 and 17·19 I checked directly that the counter is one cycle, satisfies (2), and meets the slow-zero states first and in the order of P_0. Paper argument for (3) is correct. It concerns states only, so deleted points and block sizes cannot affect it.
5. **Proposition 2**, line by line. Truncated groups keep at least 17 points and at most 17 are prescribed (largest value in the files: 17, letters of the group cut included). The blocks have sizes a to a+e and condition 5 covers each. W and W' are obtained by one naming. The k directions of the other factors exist since q_i + 1 >= k. I tried to build a plan that meets the conditions and fails. The only ways are the two closed by fix 4, and one of them (no block cut) cannot occur.
6. **Plans.** My own checker (`programs/planref.py`, written before I read `check_plans.py`): 54 of 54 pass with reversed circles, 30 of 54 without. Ten kinds of change planted in each of four plans: nine are errors and mine rejects all of them. The author's program rejects them too, once by running out of memory (fix 6). The tenth changes the free letter L0 of a group cut. It is harmless, and both accept it. (`logs/plant.log`)
7. **Complete circles with my own builder** (`programs/dump.py`, `programs/circle.cpp`: literal cuts, own arithmetic, own counting, random choice of deleted points). All are one circle with every ordered pair exactly once at each distance, and each has a distinct window. At least one for each of the ten group sizes printed in 5.2 (none for the three sizes added by fix 2):

| n | t | (a,e) | cut-down groups | length |
|---|---|---|---|---|
| **46,066** | **37·37** | (33,3) | 17, 243, 629 | 2,122,030,290 |
| 28,873 | 31·31 | (29,3) | 17, 26, 961 | 833,621,256 |
| 18,984 | 27·27 | (25,3) | 17, 39, 703 | 360,373,272 |
| 14,955 | 25·25 | (23,3) | 17, 34, 529 | 223,637,070 |
| 11,879 | 23·23 | (21,3) | 18, 361, 391 | 141,098,762 |
| 10,710 | 37·17 | (17,1) | 17 | 114,693,390 |
| 8,126 | 25·19 | (17,3) | 17, 17, 17 | 66,023,750 |
| 8,097 | 23·19 | (17,3) | 17, 243, 408 | 65,553,312 |
| 7,894 | 243 | (31,5) | 17, 43, 17, 41, 243 | 62,307,342 |
| 6,664 | 23·17 | (17,1) | 17 | 44,402,232 |
| 6,545 | 19·19 | (17,3) | 17, 30, 361 | 42,830,480 |
| 6,296 | 243 | (25,13) | thirteen times 17 | 39,633,320 |
| 4,489 | 243 | (18,6) | 17, 17, 18, 19, 17, 27 | 20,146,632 |

   The job for 6,545 with two images of A exchanged fails, as it should. (`logs/circles.log`)
8. **Explicit list.** Not a sample: I reran all parts A to H from the author's sources in a scratch copy with empty logs and with my own counter in place of `count`. It built 4138 orders, the same set as `log/final/`, namely every order from 408 to 4487 except 4486, and 59 orders below 408. Every one passes, and my counter found a distinct window in every one. (`logs/ref_A.txt` to `ref_H.txt`)
9. **Ranges.** Own program (`programs/reach.py`), using only the plans in the table and my own logs from item 8. It gives the list of Section 6 exactly, once fix 2 is made. Every t is in K before it is used, and no order up to t changes afterwards, so there is no circle in the reasoning. 4486 comes from the plan (18,6). The constants 424, 1272, 1369 and 23,697, the values c' = 36, 26, 28, 32, 36, the condition q_i + 1 >= a+e, and the worst ratio 0.800 (729 to 961) are correct. Multiplying by 37^j keeps c'. In the induction t lies between 1369 and n, so Lemma 3 applies.
10. **Open orders.** The list has 306 orders and is the exact complement from 17 on. "Open" means that we have no circle. I did not search the literature for circles of these orders.

## Strength, plainly

Standard: transversal designs from affine planes, products of them, deleting points from groups, filling the groups, and a Wilson-type induction with intervals a·t + [sums of small orders]. Developing one row is from the source. From the base page: the cutting rule, the join, the counter with carry. New here: the switch with 12 cuts, the finite plans that attach all groups at once inside one slow state, so that one table serves infinitely many group sizes, the rows of orders 34 to 39, 41 and 43 (new according to README.md, I did not check that), and the drop from 1,700,000 to 408. The proof depends on computers in an essential way (rows, 243, plans, 4138 explicit circles). It says so. No Lean file belongs to this claim.

## Not checked

* The search programs `plan.cpp`, `plan2.cpp`, `rows.cpp`, and the building code `td.hpp`. This does not matter for the proof, as their output is checked.
* The remark that the deleted set for 345 lies on a conic, and the remarks in README.md about unsuccessful searches.
* Any literature after the base page. I did not repeat the two checks that the supervisor had already made (order 4491, intervals to 10^15).

* The circles for the group sizes 37·41, 37·43 and 37·47 were not built. These sizes rest on Proposition 2, like all larger ones.

Refusals: no permission or safety check refused anything. The command harness blocked three waiting commands (long foreground sleeps). I then waited with loops that test a condition. No check was dropped because of this.
