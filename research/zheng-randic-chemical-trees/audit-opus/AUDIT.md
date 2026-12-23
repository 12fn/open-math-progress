# Adversarial audit: Zheng's chemical-tree Randić limit (Opus, 2026-12-19)

[Note added on 23 December 2026: `RESULT.md`, named below, is now `README.md`.]

**Verdict: SOUND WITH GAPS.** The mathematics holds up under line-by-line checking and fully independent computation. The gaps are about source fidelity, which I couldn't check offline, and about formal or graph faithfulness, not the math.

Claim audited: for chemical trees (max degree <= 4), the left endpoint alpha~(n) of the path's optimality interval for R_alpha (alpha<0) converges to beta ~ -0.79262973968, the negative root of D(x)=4·2^x-11·4^x+4·6^x+2·12^x+16^x. It does not converge to alpha_1 ~ -0.74706 (the root of Zheng's Z). Also Z(beta)<0.

## 1. Definition

proof.md takes alpha~(n) = -s_n, where s_n = inf{t>0 : some nonpath has R_{-t}(T) >= R_{-t}(P_n)}. That is the left endpoint of the maximal interval (alpha, 0) on which the path is the (unique) maximizer. It matches the shortlist's paraphrase of Zheng (Thm 2.2, pp. 559/561) and the Lean `alpha n := -sInf (bad n)`. **I could not read the MATCH PDF (no network)**, so the fidelity of this definition rests on the quoted text in proof.md, PRIOR.md and scout/SHORTLIST.md. The open versus closed endpoint convention is irrelevant: §5 shows that both give the same number.

## 2. Line-by-line check of proof.md

- §1 normalisation: I verified by hand that 4^t Z(-t) = -A and 4^t D(-t) = F, along with the expansions of A, B, C in u, w, v. I also checked the convexity/chord arguments: F, B and C are positive combinations of exponentials. For A, (u-v)'' = ln²2 (u-v) > 0.
- §2 recurrence (1): rederived from G = pz - 1 + Σ(X_i(z) + z - 1 + q). The d=1,2,3,4 rows are all correct, using ab+va = a and b²+vb = b.
- §3 induction (3): checked every case (leaf, two, three at p=v and p>=w, four at p=v and p>=w). It needs B<0, C<0 on (0, 4/5] and F<=0 on (0, r], all of which follow from convexity and the rational bounds. The four-case uses L - (w-v)b < L - (w-v)a = ... < 0, which is correct. Conclusion: every nonpath loses strictly for all t in (0, r], at every n.
- §4 family: arm excess 0, fork excess A at parent v. Each new four with the old limb and two forks adds F at parent v and 11 vertices. The final two subtracts b². So n = 7+11j+m and H = jF + A - b². Correct. For t>r, F>0, so the path loses for all large n.
- §5: closedness/attainment of s_n, the no-return convexity argument via M>2 (edge count of type 1-2), and monotonicity under subdivision. I read through these and they are plausible and consistent with my numerics (below). The limit claim s_n → r needs only §3 plus §4, not §5.
- The competitor family is a chain of degree-4 vertices, each carrying two "forks" (a degree-3 vertex with two pendant P2 arms), hung off a pendant path. Its per-unit advantage is exactly F = 4^t D(-t), and that is where D comes from.

## 3. Independent computation (my own code, in this folder)

- `family.py`: builds the family graphs explicitly and scores the raw R_alpha with explicit degree counting and a connectivity check. Crossing t_j for j = 1, 2, 5, 10, 30, 100, 1000: 0.85096, 0.82425, 0.80594, 0.79941, 0.79492, 0.79332, 0.79270. These decrease to r with t_j - r ≈ 0.069/j. H(r) = A - b² ≈ -0.1548 for every j, so the family never wins at r, which matches the formula. For j=10, m=0 I get n=117 and profile (2:43, 6:42, 8:1, 12:21, 16:9), matching proof.md and `certificates/tree117.txt`. Normalized H(0.8) = +0.01371 > 0.
- 60-digit Decimal: beta = -0.792629739681396490406..., alpha_1 = -0.747061901846804971779... Both 18-digit enclosures in RESULT.md contain these values, and F/Z change sign across each enclosure. **4^r·Z(beta) = -0.023848 < 0, so Z(beta) < 0.** On [-30, 0), D and Z each have exactly one sign change.
- `chemtrees_enum.py` (my own leaf-addition + AHU canonical form): tree counts for n=3..18 are 1, 2, 3, 5, 9, 18, 35, 75, 159, 355, 802, 1858, 4347, 10359, 24894, 60523, which matches OEIS A000602. `thresholds.py` gives the brute-force alpha~(n):

| n | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---|---|---|---|---|---|---|---|---|
| alpha~(n) | -0.90821 | -0.90821 | -0.90821 | -0.87976 | -0.87976 | -0.87642 | -0.86594 | -0.86594 | -0.85096 |

  These are nondecreasing in n and all below beta. At n=18 the argmin is exactly the j=1 family tree.
- `dp.py`: an **exact max-plus DP over all chemical trees** (rooted limbs, O(n²)). It agrees with brute force to 1e-9 for n=10..18 at 7 exponents. Results:
  - Max over nonpaths of H at t ∈ {0.05, ..., 0.75, 0.78, 0.79, 0.7926, r-1e-12, r} for all n ≤ 400 is **< 0** (worst -0.0249). This corroborates §3 numerically.
  - alpha~(n) for n = 20, 30, 50, 100, 117, 200, 300, 400 is -0.85096, -0.82425, -0.80972, -0.79957, -0.79883, -0.79598, -0.79484, -0.79428. This is monotone, about r + 0.66/n, and heads to beta. It never goes near alpha_1 = -0.747.
  - No-return: at n=60, H>0 on a grid of 400 points above s_n.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | proof.md "Statement and convention"; RESULT.md quote | Medium | I could not verify the source wording or definition of alpha~(n) in Zheng's p. 559/561/565 offline. If Zheng's alpha~(n) were something other than the left endpoint of the path's optimality interval (e.g. a bound tied to a specific comparison tree), the "refutation" could miss its target. Someone needs to read Thm 2.2 directly before publishing. |
| 2 | lean/faithfulness.md | Low | The Lean `Limb` datatype ↔ chemical-tree correspondence is argued on paper only. There is no Mathlib SimpleGraph equivalence. The argument is standard and correct (root at a leaf, children ≤ 3), and my brute force plus DP independently confirm the finite-n claims. |
| 3 | lean/ | Low | I did not rebuild Lean (scope and time). I checked the sources only: no `sorry`/`axiom`/`native_decide` in the .lean files, and `check.log` reports the standard 3 axioms. The definitions `index`, `gain`, `X`, `bad`, `cut` and `alpha` match the paper. |
| 4 | RESULT.md "Scope and priority"; scout/SHORTLIST.md | Low | The equation and the family idea were already in the scout shortlist, so novelty relative to that scout is nil. External priority can't be verified offline (OpenAlex shows 0 citers and the reverse-citation lookups failed). Before announcing anything, email Zheng per policy. |
| 5 | proof.md §5 | Info | The M>2 / convexity no-return argument is the most delicate part. I followed it but did not formalize every inequality independently. It is not needed for the limit, which follows from §3 and §4, and the DP agrees with it. |
| 6 | RESULT.md wording "Zheng's conjecture is false" | Info | It's accurate given the definition. The precise statement is that alpha~(n) → beta ≠ alpha_1, and the path stays optimal on (beta, alpha_1) at every order. That is a strengthening of the range on which the path is extremal, not a contradiction of any proved theorem of Zheng. |

No errors found in the mathematics.
