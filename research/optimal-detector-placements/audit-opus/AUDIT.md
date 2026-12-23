SOUND WITH FIXES

*This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

# Referee report: detector placement and majorization

**Claim refereed:** Conjecture 5.1 of Malik, Martins and Swami (arXiv:1109.5466) is true for every M ≤ 8 and false for every M ≥ 9, for every N ≥ M.

**Finding:** I found no mathematical error. The fixes below concern credit and wording. The most important: at P_D = 1 the problem is exactly a known one (Weber's ammunition problem), so Theorem 7.1 must not be called new yet.

The referee is an AI system (Claude Opus). No person has checked this report.

## What was checked

| Point | Result | How |
|---|---|---|
| 1. Probability formula | Correct | By hand. My own exact program against the literal definition for M ≤ 5, N = M, M+1, M+3, including P_F = 0 and P_D = 1 |
| 2. Reading of the conjecture | Fair | Source pp. 18 and 56–57 |
| 3. True for M ≤ 8 | Confirmed by a separate proof | `ref_triangle.py` for M = 5 to 8 (6 to 8 are the cases that matter): no author certificate, no charts, exact integers |
| 4. False for M = 9, all N ≥ 9 | Confirmed | Both leads reproduced exactly |
| 5. False for M ≥ 10 | Confirmed | M = 9 to 14 exactly, for N = M and N > M. Sections 4 to 6 by hand, with finite ranges recomputed |
| 6. Theorem 7.1 | Proof correct | Every step by hand, including ties. Exact tests for M = 2 to 22 |
| 7. Props. 3.2 and 8.1 | Confirmed | All 7, 12 and 13 points of 3.2 and all four of 8.1, exactly |
| 8. Lean statement | Says what is claimed | Definitions read; compiled; `leanchecker` accepts |

**Point 1.** For N = M the uniform placement has no empty site, and it is the only placement affected. The statement (1.1) handles this correctly. Ties do not matter, because V uses the maximum. Relabelling covers P_D < P_F.

**Point 2.** The author reads the conjecture as: one chain contains an optimum for every (P_F, P_D). The source supports this. It discusses what to choose "at points where no placement is strictly optimal". Other readings I tried:

- For one fixed (P_F, P_D) the statement is trivially true.
- Using only strictly optimal placements gives the same verdict.
- Restricting to 0 < P_F < P_D < 1 gives the same verdict.

The source's (7,8) example is quoted correctly. My exact leads are about 0.000315 at (0.46, 0.60), 0.000170 at (0.48, 0.60) and 0.000332 at (0.48, 0.50).

**Point 3.** My proof bisects the closed triangle and uses triangular Bernstein coefficients. `ref_mutate.py` drops chain members one at a time (29 cases). The proof fails each time, as it should.

| M | triangles | inequalities |
|---|---|---|
| 5 | 39 | 56 |
| 6 | 33 | 133 |
| 7 | 15 | 157 |
| 8 | 85 | 653 |

**Point 5.** The finite and asymptotic ranges join without a gap: 13 to 59 with M ≥ 60, and 13 to 399 with M ≥ 400. The limit argument really does start at M = 13. For M = 9 to 12 the near-diagonal optimum has largest part 2, so the separate exact points are needed there.

**Point 6.** Step 7.2 says that the number of detectors *left over* rises with the stock. That is true. The similar claim that the *first site* gets more detectors as the stock rises is false: at P_F = 1/5 the first part falls from 3 to 2 as M goes from 22 to 23. The proof does not use the false version.

**Point 8.** The theorem is `not_conjecture51_nine (N) (hN : 9 ≤ N) : ¬ Conjecture51 9 N`, over all real 0 ≤ f < d ≤ 1. There is no `sorry`, `native_decide` or added axiom. It uses only `propext`, `Classical.choice` and `Quot.sound`. Under a 3 GB cap I had to split the file into 14 pieces, with the text of every declaration unchanged. All 14 compile, and `leanchecker` accepts all 14. Only M = 9 is formalised, as the author says.

The author's own checkers were rerun on a copy: `check_model`, `check_small_M`, `check_all_M`, `check_forced`, `check_fixed_lines`, `mutation_test` and `check_edge 18`. All passed.

## Required fixes

### Fix 1. Theorem 7.1: name the known problem

At P_D = 1, S(v) − 1 is exactly the expected number of enemies destroyed in Weber's ammunition problem, with M units and survival probability q = P_F per unit. Shepp, Simons and Yao (1991) studied it. S(v)/(M+1) is also the survival probability in an offline bomber problem with the number of encounters uniform on {0, …, M}.

**RESULT.md, Gaps.** Replace the bullet starting "**Theorem 7.1 had no separate literature search.**" with:

> - **Theorem 7.1 may be known.** At P_D = 1 the problem is Weber's ammunition-rationing problem: M units are fired at a sequence of enemies, each unit misses with probability P_F, and one wants the most expected kills. See Shepp, Simons and Yao, "On a problem of ammunition rationing" (1991), [doi:10.2307/1427626](https://doi.org/10.2307/1427626). It is also an offline bomber problem; see "Generalized Bomber and Fighter Problems: Offline Optimal Allocation of a Discrete Asset", [doi:10.1239/jap/1371648949](https://doi.org/10.1239/jap/1371648949). We have read the abstracts, not the papers. We do not claim Theorem 7.1 is new.

**proof.md, end of 7.2.** Add:

> This is the property that the amount held back increases with the stock. For the discrete bomber problem it goes back to Samuel (1970), according to Bartroff, Goldstein, Rinott and Samuel-Cahn, [arXiv:1103.0308](https://arxiv.org/abs/1103.0308). The first part itself need not increase with n: at f = 1/5 it is 3 for n = 22 and 2 for n = 23.

### Fix 2. Credit the source for the M = 6 scale

On p. 18 the source lists, for (M,N) = (6,6), exactly the author's C_6 as "a set of optimal placements".

**RESULT.md, "What was already known".** Add this bullet:

> - **The source already states the M = 6 scale.** On p. 18 it lists, for (M,N) = (6,6), the placements 6, 51, 42, 321, 2211, 21111 as a set of optimal placements, without a written proof. Our M = 6 result proves this. The scales for M = 7 and 8 are not in the source.

**proof.md, section 3.** After the table of C_M, add:

> The row for M = 6 is the set the source lists on p. 18 for (M,N) = (6,6), without a written proof.

### Fix 3. Do not overstate what the source proves for M ≤ 5

The source writes out only (4,4) and says the other cases "can be proved similarly".

**RESULT.md.** Replace the bullet starting "**The source** proves for M ≤ 5" with:

> - **The source states** (Prop. 5.1) that for M ≤ 5, at fixed P_D, the optimum moves up the scale as P_F grows. It writes out the proof for (M,N) = (4,4) and says the other cases are similar. For M ≤ 5 all partitions are comparable, so the conjecture itself is immediate there.

**proof.md, section 3.** Replace "(the source also proves a stronger monotonicity statement for M ≤ 5, its Proposition 5.1)" with:

> (the source also states a stronger monotonicity property for M ≤ 5, its Proposition 5.1, and writes out the case M = N = 4)

### Fix 4. Credit the source for (1.1)

**proof.md, after (1.1).** Add:

> The source proves the independence of N for N > M (its Theorem 4.2), and that 1^M is never strictly optimal when N = M (its Theorem 4.1).

### Fix 5. Unclear sentence on the (7,8) example

**RESULT.md.** Replace "So the order of the optima already could not be fixed at a single P_D." with:

> So at fixed P_D = 0.60 raising P_F moves the optimum down the scale, and at fixed P_F = 0.48 raising P_D does too (pp. 56–57).

### Fix 6. Trust table and Lean instructions

**RESULT.md, trust table.** Replace "Good; not refereed" (two places) with:

> Good; checked by one independent AI referee, no human check

**RESULT.md, "How to check it".** After "(about 50 s)", add:

> It needs more than 3 GB of memory; under a 3 GB cap it was killed.

## What was not checked

- **GitHub, MathOverflow and Stack Exchange.** Not allowed at the time of this audit. No general web search either, as the search quota was used up. The novelty of the main result therefore rests on the author's own search.
- **The published Allerton 2011 version** of the source.
- **The Weber, Shepp–Simons–Yao, Samuel and offline-bomber papers.** Only abstracts, or descriptions in arXiv:1103.0308, were read.
- **Conjectures A, B and C** in `CONJECTURES.md`. Read, not tested.
- **The Lean file as one piece** under the 3 GB cap.
- **M ≤ 8 in Lean.** It rests on two independent exact programs, not on a formal proof.

## Files

Python 3, standard library only. Run in this folder.

- `ref_values.py x`: exact values against the definition, and every quoted point
- `ref_triangle.py`: independent proof for M = 5 to 8
- `ref_mutate.py`: the proof fails when a chain member is dropped
- `ref_large.py`: sections 4 to 7, about 4 minutes
- `ref_ext.py`: tests for [equal-sites.md](../equal-sites.md), for Conjecture D of [CONJECTURES.md](../CONJECTURES.md), and for the 22-to-23 example
