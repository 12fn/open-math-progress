# Adversarial audit: ordinal makespan, m = 4 and m = 5

Auditor: Opus (adversarial referee), 2026-12-20. Scope: RESULT.md, proof.md, lean/ (incl. faithfulness.md), check.py, mutate.py, cert*.json.

## Verdict: SOUND

I tried to break it and couldn't. Both the upper bound (49/34 and 73/50 attained by one infinite rank-only word) and the lower bound (no ordinal word does better) hold up. I re-derived them by hand, checked them with my own exact-rational code (none of it reads the certificate JSON), and rebuilt the Lean proof. The issues below are all presentation or scope notes. None of them threatens the claim.

## 1. Model

- **What the word sees.** The assignment is one word a : N_{>0} -> {1..m}, fixed before the input. It sees only ranks: no sizes, no ties and no n. The ratio is the supremum over all nonzero finite nonincreasing nonnegative lists of ALG/OPT. That is the LSvV ordinal model in its one-solution form (Epstein §1/§5).
- **Number of jobs.** The job count is finite but unbounded. The upper-bound word is defined for all ranks and works for every n.
- **Does knowing n help?** No. All lower-bound tests are padded to the common length N = 60000, so the lower bound also holds when the algorithm knows n = N, or any larger n (pad with more zeros). The upper bound ignores n. So the answer is the same whether or not n is known.
- **Positive or distinct sizes.** If the model demands strictly positive, distinct sizes, the perturbation p_j + eps(N+1-j) together with continuity gives the same supremum. I checked this argument and it is correct, but it is only on paper (see issue L1).
- **Lean statement.** `competitive a R` quantifies over all n, all nonnegative nonincreasing p on [0,n), all offline words b and all M > 0 with every offline load at most M, and requires every load of a to be at most R*M. That is ALG <= R*OPT with the zero case handled cleanly. `optimal4` and `optimal5` are `IsLeast {r | exists a : N -> Fin m, competitive a r}` at 49/34 and 73/50. This says exactly "attained, and optimal", with the existential over the word outside the quantifier over inputs. The statements are faithful.

## 2. Upper bounds (verified)

**Why every n is covered, with no periodicity argument.** The schedule is a greedy rule under integer caps: assign rank k to the first machine with C_i(k-1) < B_i(k). As long as the caps sum to at least k at every k, this keeps C_i(k) <= B_i(k) for all k. Writing load as L_i = sum_k C_i(k)(p_k - p_{k+1}) (telescoping, with nonnegative weights) turns any pointwise linear majorant of B_i into a linear bound on L_i. So the infinite tail is handled exactly. The certificate word does not need to be periodic.

**What I checked by hand:**
- Every linear majorant in §2.2 and §2.3, at each breakpoint.
- The final arithmetic for each machine.
- p_m + p_{m+1} <= 1.
- Packing inequality 4p_2 + p_11 <= 21/5 (m = 4).
- The delicate packing inequality (2), 9p_1 + p_10 + p_19 + 2p_27 <= 48/5 (m = 5). I followed every step: z > 7/50, p_1 is alone in its bin, the {7,7,7,5} / {7,7,6,6} split, 3y + 4z <= 1, x + 6z > 1, and 5x + z <= 1. All correct.

**What I checked by code** (`audit-opus/upper_check.py`):
- Caps are monotone and start at 0, for both m.
- The caps sum to at least k for every k < 200000.
- The caps equal the claimed linear-floor forms after k_0.
- The linear tail proves coverage for k >= 252 (m = 4) and k >= 388.75 (m = 5), so coverage holds for all k.
- Every pointwise majorant 34·B_1 <= 5k + 29·I_1 (and the others) holds for every k < 200000.

**Sanity checks** (not proofs):
- `tests_on_word.py` runs the actual greedy word on every lower-bound test instance. The maximum load is never above R. It hits R exactly on `final4` (m = 4) and on the T4 and row-106/H tests (m = 5), which fits with both bounds being tight.
- `upper_search.py` is a small exact-OPT local search for n <= 30. It is slow and was cut short (see §5). It found no violation.

**About the LP-per-n approach suggested in the brief.** I didn't need it. The cap argument is valid for all n at once and is strictly stronger than per-n LP checks up to n = 40.

## 3. Lower bounds (verified independently)

`audit-opus/lower_check.py` rebuilds every test instance from the proof's prose:
- the m-units test, and the m-1 units plus 2 halves test;
- the five T_i tail tests;
- ten halves (m = 5);
- all U/F/H prefix rows;
- the split35 and split69 tests;
- final4;
- the 27-prefix with an N-27 tail, and with a 79-job fill.

For each instance it builds an **explicit offline packing**. It checks, in exact `Fraction` arithmetic, that the sizes are nonincreasing, the block counts are right, and every bin holds at most 1.

It then runs a **generic sound bound propagation** over the integer prefix counts C_i(t) at all breakpoints. It does not use the authors' hand deduction order. The constraints are:
- monotone counts with unit steps;
- sum_i C_i(t) = t;
- the WLOG relabelling (rank i on machine i for i <= m, justified by the m-units test);
- load_i < R on every test.

This propagation ranges over every possible count profile, which makes it at least as strong as exhaustively enumerating assignments of the first k ranks up to symmetry. For k = 106 that enumeration is infeasible literally (5^101 words).

**Results:**
- m = 4: contradiction at R = 49/34. At R = 49/34 + 1e-6 the propagation finds no contradiction.
- m = 5: contradiction at R = 73/50. At R = 73/50 + 1e-6 the propagation finds no contradiction.
- Ablation: dropping any single test, other than the m-units test (whose job is done by the relabelling), kills the contradiction. So every test in the proof is essential, and none is decorative.
- Hand checks also agree: T_i caps (8824, 13236, 21617, 17649) and (6900, 9200, 13800, 17519, 13801), the G_i values, C_2(35) <= 7, C_2(69) <= 14, T_1 <= 6003, G_4 = 17100, C_1(106) >= 12, and the final 4037/2765 = 73/50 + 1/27650.

The authors' `check.py` also passes in both directions, and all 8 tests in `mutate.py` are rejected as intended.

## 4. Lean

- **Rebuild.** I rebuilt every file from a copy in `audit-opus/build/` under MemoryMax=6G with 4 cores. Lean was v4.33.1, using the formal-conjectures Mathlib. Each module took 1.5 to 6 s, plus Result.lean, with peak RSS about 2.1 GB. Exit code 0, with no errors or warnings in the logs.
- **Axioms.** `#print axioms` for both `optimal4` and `optimal5` gives `[propext, Classical.choice, Quot.sound]`.
- **No cheats.** Grep finds no `sorry`, `admit`, `axiom` declarations, `native_decide`, `implemented_by`, `extern` or `unsafe`. Finite checks use `decide +kernel`, which is kernel reduction.
- **The lower bound is not a pass-through.** In `Tests.test`, the test input is built inside Lean from nested count vectors, with an offline schedule constructed via `build`. Loads are checked by `decide`. The JSON is only translated into theorem arguments, so a wrong certificate would fail to compile.

## 5. Issues

| ID | Location | Severity | Issue |
|---|---|---|---|
| L1 | proof.md §1 and end of §3.4; RESULT.md "Trust and limits" | Minor (scope) | The variants where the algorithm knows n, or where sizes must be positive and distinct, are paper corollaries only. The Lean theorem covers only the word that doesn't know n, with nonnegative sizes. The arguments are short and correct, and RESULT.md already says this. Just don't cite the Lean theorem as covering LSvV's formulation if LSvV requires positive p_j. |
| L2 | RESULT.md "Exact question" / PRIOR.md | Minor (unaudited) | Novelty and the quoted previous intervals ([23/16, 101/70], [155/107, 3/2]) were **not** re-verified. The audit had no network access. Both claimed values sit strictly inside the quoted intervals, so the claim is at least consistent with them. Per the novelty-gate rule, a separate re-audit is needed before publishing. |
| P1 | proof.md §2.3, the "Among the 18 jobs..." sentence | Cosmetic | "at most 3·2+5 or 2·2+2·6 could occur" is terse. It means: the jobs of ranks 2..19 that fit when each 7-bin holds at most 2 of them are 11 or 16, both fewer than 18. The text is correct but cryptic. |
| P2 | proof.md §3.3 | Cosmetic | The sentence about "eleven thirds" refers to the row (11, 3, F, 3, 1). It would read better with an explicit pointer to that row. |
| P3 | audit-opus/upper_search.py | Info | My exact-OPT local search was too slow to finish (branch-and-bound up to n = 30), and I stopped it. Its result is not relied on. The upper bound rests on the verified analytic argument, the coverage check and Lean `upper4`/`upper5`. |

No issue rated Major or Fatal was found.

## Files written by this audit

- `upper_check.py`: cap coverage and majorants (exact integer arithmetic).
- `lower_check.py`: rebuilds the instances, checks the packings, runs the propagation and the ablation.
- `tests_on_word.py`: runs the greedy word on every test.
- `upper_search.py`: sanity search, unfinished.

The Lean build copy, its .olean files and `__pycache__` were deleted afterwards.
