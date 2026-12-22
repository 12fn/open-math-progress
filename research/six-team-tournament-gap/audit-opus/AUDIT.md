SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

The theorem survives. Under the definition the paper computes with, OG_6 = 9/193 exactly, attained, with one worst metric up to scale and relabeling. I recounted everything from the paper's definitions with my own code and re-verified every certificate with unbounded integers. No mathematical error found. The fixes concern what the number is *about*: the title and wording attach it to "the line heuristic", and the procedure the paper actually runs under that description can lose more than 9/193.

## Findings, most serious first

### 1. MUST FIX. 9/193 is the loss of the full library, not of the paper's heuristic

The paper has two different things.

* **Section 6 (p. 272), the heuristic.** Order the teams once by eye or line of best fit, read the five consecutive distances, solve the line problem, keep only the schedules optimal for *that* five-tuple, return the best on true distances.
* **Section 7 (p. 275), the gap.** All 295 templates of Theorem 2, under all 720 permutations. That is how the paper gets 44, how it treats n = 4 ("considering all 4! permutations"), and what its "one of the 295 LD-TTP solutions" remark means.

The result settles the second. It gives no upper bound for the first. Counterexample to the stronger reading, on the paper's own instance (D12 = D56 = 2, all others 1, optimum 43): take the order t1, t3, t2, t5, t4, t6. Every consecutive distance is 1, so this is a shortest path through the cities. The section 6 procedure then returns 46, a loss of 3/43 = 6.98%, above 9/193 = 4.66%. In the order t1..t6 it returns 53. (`section6.py`. Calibration: on NL6 the same code gives best 23916 and worst 24530 over the 24 schedules, exactly the paper's Table 12 figures.)

This will be misread in public. A 2026 survey by Van Bulck, Yang, Goossens and Trick (arXiv:2609.03612, section 5.4) describes the heuristic as mapping teams to a line and solving the line instance, and says "no approximation ratios are provided". A title saying the line heuristic has a sharp gap looks like it supplies one.

[Replacement texts for the title, the verdict paragraph and the definition paragraph. Applied, with a title that names the full library.]

### 2. MUST FIX. Say that it has no scheduling use at six teams

RESULT.md claims nothing false here, but it is silent, and the paper itself says the relaxation "is not necessary for the case n = 6". [Replacement text, applied.]

### 3. SHOULD FIX. Zero gaps must be excluded, and the reason given is too weak

proof.md section 2 warns against degenerate lines, "especially an all-zero line". Any zero gap matters. With gaps (1,0,0,0,0) a schedule is line-optimal as soon as one city has 14 incident legs. The extremal vector w_0 has four such cities (incident legs 16, 16, 14, 14, 14, 14), so it would itself enter the library and the gap there would become 0. The paper's own example settles the convention: its Table 15 schedule also has cities with 14 incident legs, so with zero gaps allowed the paper's 44 would be 43. Its list of 295 contains positive-gap optima only. [Replacement text for proof.md, applied.]

### 4. SHOULD FIX. The survey is missing from PRIOR_WORK.md

The survey is Van Bulck, Yang, Goossens and Trick, [The Traveling Tournament Problem: An Overview](https://arxiv.org/abs/2609.03612) (September 2026), Section 5.4. [Replacement text, applied.]

### 5. SHOULD FIX. Wording about earlier work in the project, and "independent"

A public reader has no idea what an unnamed earlier step refers to, and "independent verification" here means a second program by the same author. [Replacement texts for the README, the prior-work page, proof.md and a program header, applied.]

### 6. SHOULD FIX. State that equality needs non-strict triangle inequalities

D_0 has eight degenerate triangles (now listed in [proof.md](../proof.md)). The paper allows this: it assumes D_ij <= D_ik + D_kj. If all triangle inequalities had to be strict, 9/193 would be a supremum that is not attained. Adding a small constant to all distances of D_0 gives strict metrics with gap as close as you like (distances 1000 D_0 + 100: 1548400 against 1620300, gap 0.046435). [Replacement text listing the eight triangles, applied.]

### 7. MINOR. Lean wording

RESULT.md's trust paragraph is accurate. Two omissions should be explicit in lean/faithfulness.md: the library minimum 1616 is a hypothesis, and no theorem links Basis.lean to Witness.lean. [Replacement text, applied.]

Also `run.sh` needs `lean` (elan) on PATH. It fails with "lean: command not found" otherwise. [Applied.]

## Check list

| # | item | result |
|---|---|---|
| 1 | Definition of OG_n | Largest (X*-X)/X, relative to the optimum X. Matches. Quotations from pp. 275-276 are exact. |
| 1 | Library | ALL 295 schedules, not representatives. They have 272 distinct travel vectors. The choice matters: only 29 of the 295 reach 1616 on the worst metric. Author uses all. |
| 1 | Paper's figures | A search over all 120 first days, using no symmetry, finds 590 schedules for the fixed order. 295 of them have the first t1-t2 game at t2, split 223, 4, 8, 24, 4, 8, 24. 13 equal their own reverse-relabeling, as the paper says. 36 of the 295 reach 44 on the paper's example, as the paper says. Optimum there 43, so 1/43 is reproduced. |
| 1 | Rules | No repeat, at most three, each venue once, no mirroring requirement. Same as the paper. Time reversal preserves travel, so including it is harmless. |
| 2 | 15 leg counts, bound of 8 | Argument correct. |
| 2 | First-day symmetry | 54,427,728 completions recounted from two different first days (0 and 77), with identical orbit lists and multiplicities. |
| 2 | Orbits, profiles, library | 287,774 orbits (key: minimum over all 720 relabelings), 6,240 profiles, 7 minimal, 42,120 library vectors. All match. |
| 3 | Dominated and tied profiles | Correct. With positive gaps a weakly dominated profile is strictly worse, so it is never optimal. All seven minimal ones are optimal at the stated positive gaps against all 6,240 (84 for S1, S2, S3, S5, S6 at unit gaps, 214 for S4 at 33313 and S7 at 31333). |
| 4 | Certificates | `audit_cert.py`, unbounded integers: all 287,774 rows valid, dictionary equals my library, row orbits equal my orbit set exactly once each, one tight row. Real metrics are covered since only nonnegativity and triangle inequalities are used. |
| 4 | Separate LP | `lpall.cpp` solves every orbit LP to optimality without the certificates (floating point). Largest ratio 1.04663212386, against 202/193 = 1.04663212435. Next largest 1.0454545. |
| 5 | Witness | Legal, metric, travel 1544. My exhaustive evaluation over all orbits and relabelings: X = 1544 by a single orbit, X* = 1616 by 17 distinct vectors. |
| 6 | Uniqueness | Argument correct, including pseudometrics. Fraction elimination: determinant 620544, and the tight system scaled to 1616 has D_0 as its only solution. One tight orbit only, and strict slack elsewhere forces any extremal metric's optimal schedule into that orbit. |
| 7 | Lean | Replayed on a scratch copy with 4.33.1 under 6 GB. All nine theorems check, no sorry, axioms as stated. Basis.lean regenerates byte for byte. It proves the tour is legal with travel 1544, the matrix identities, and an abstract inequality with the certificates as hypotheses. It does not prove the enumeration, the library, 1616, coverage, or OG_6 = 9/193. |
| 8 | Reproduction | verify.sh output is identical to verify.log. search.cpp and pack.cpp regenerate packing.txt byte for byte. |

## Programs

[`recount.cpp`](recount.cpp) (modes paper, orbits, profiles, eval, canon), [`audit_cert.py`](audit_cert.py), [`lpall.cpp`](lpall.cpp), [`section6.py`](section6.py). None shares code with the author's. Paper mode takes about 30 minutes on a loaded machine, the rest minutes.

## Not checked

* The recount `count` mode (all 120 first days, unpruned) was written but not run. The symmetry it would test was checked on two first days and is elementary.
* The LP pass is floating point. It corroborates the exact certificates and proves nothing alone.
* Novelty: only the Semantic Scholar citation list for the JAIR paper, arXiv abstracts containing "traveling tournament", and the 2026 survey. No competing value found. Web search was unavailable to me, and I did not repeat the author's other searches.
* The AAAI 2012 version was not read.
* Compiler and hardware are trusted, on one ARM machine with g++.
