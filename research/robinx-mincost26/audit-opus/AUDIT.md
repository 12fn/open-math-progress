# Adversarial audit: RobinX MinCost26 (claimed UB 11,712, LB 10,850)

Auditor: Opus (independent referee). Date: 2026-12-19. Offline, no git, all scripts run under a 6G memory scope.

## Verdict: **SOUND**

I tried to break both endpoints and couldn't. The schedule is feasible and scores exactly 11,712. The incumbent rescores to exactly 15,521. The 10,850 floor re-verifies with my own tree checker, written from the format spec in proof.md without reading `check.py`, `check_tree.py` or `verify.cpp`. RESULT.md states the LB's scope (compact, priced rounds 0–24) correctly. Every issue below is low severity, and the authors already disclose most of them.

## What I did

| Check | Tool (mine) | Result |
|---|---|---|
| Instance structure | `myscore.py` (xml.etree) | 26 teams, 50 declared slots, `1RR`, compactness `C`, objective `CR`, no AdditionalGames, **all six constraint groups empty**. There are 16,900 cost entries (26×26×25, slots 0–24 only), no duplicates, costs in 0..675. The SHA-256 matches the value quoted in proof.md. |
| Orientation convention | `myscore.py` | Scoring with `team1`=home gives exactly **15,521** for the incumbent (the listed value). The reverse orientation gives 99,410. So the home-first convention is confirmed empirically, and the costs are heavily asymmetric (12,976 directed entries differ from their reverse). |
| Witness feasibility | `myscore.py` | 325 games, no self-games, every unordered pair exactly once, each team exactly once in each of slots 0–24, no game in an unpriced slot. Only `ScheduledMatch` elements with `home/away/slot` attributes, so nothing hidden for a validator to pick up. |
| Witness cost | `myscore.py` | **11,712**. My per-round sums match proof.md's table exactly. |
| Incumbent | `myscore.py` | Feasible under the same checks, **15,521**. |
| Auxiliary LP certificate (`cert/lower.txt`) | `mytree.py` | Dual feasibility holds for all 325×25 (pair, round) columns. Value 1,057,037,904 / 100,000 = 10,570.38. Matches the claim. |
| Branch tree (`cert/tree.txt.xz`) | `mytree.py` (pure Python, own D-mask bookkeeping) | 25,909 nodes, 12,955 leaves, max depth 21, no extra lines, no infeasible (infinite) leaves, all z ≤ 0. **Weakest V = 108,490,691**, which is > 10,000 × 10,849, so the bound is ≥ 10,850. This is bit-identical to the authors' reported minimum. |
| Negative / sensitivity tests | variants of `mytree.py` | Target 10,851 makes 10,926 leaves fail, so the bound is tight to the claim and not padded. Ignoring the branch restrictions fails all 12,955 leaves. Swapping the child order fails 9,854 leaves. So the verifier actually depends on the branching, and the tree's case split carries real weight. |

Log: `audit-opus/mytree.log`. Scripts: `audit-opus/myscore.py` and `audit-opus/mytree.py`.

## Lower-bound argument: validity

* **Relaxation.** It replaces directed cost by c(e,r) = min of the two orientations. That is valid for a floor because the instance has no venue constraints. Equality constraints "each team once per priced round" get free-sign multipliers y(i,r). Odd-set inequalities "games inside S in round r ≤ ⌊|S|/2⌋" get z ≤ 0 multipliers. These are valid for any S; all 78 sets here are odd, sizes 3–13, each within one round. Weak duality then gives K·cost ≥ V for every schedule in the leaf's domain. The integrality step (V > K·10,849, so cost ≥ 10,850) is exact. There's no floating point anywhere.
* **Soundness doesn't depend on their y/z semantics.** Any y and any z ≤ 0 give a valid bound. My checker recomputes p(e) from scratch, so a mis-encoded leaf could only lower V, never fake it.
* **Coverage.** Branch on (e,r). Child 1 sets D(e)={r} and removes r from every pair sharing an endpoint with e. Child 2 removes r from D(e). That's an exhaustive, disjoint split. Child 1's pruning is justified by "each team once per round".
* **Scope.** The proof covers only schedules confined to slots 0–24, i.e. the compact 1RR on the priced rounds. Since the instance is `C` and 26 teams need exactly 25 rounds, that's the natural reading, and it's the one the incumbent and the listed Trick bound (10,724, "IP formulation") also live in. RESULT.md says "for the compact, priced-round model" and states that the LB doesn't cover extensions to unpriced slots. So the scope is stated precisely.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | Instance `Resources/Slots` (50) vs `Costs` (slots 0–24); RESULT.md "Exact question and scope"; proof.md "Scope of the data" | Low (disclosed) | The instance is internally inconsistent. Compact 1RR with 26 teams needs 25 slots, but it declares 50, and the cost table only covers 0–24. Read literally as "50 slots, compact", no schedule is feasible. Read as "50 slots, non-compact, missing cost = 0", the trivial optimum would be about 0. The UB claim holds under any reading in which the incumbent is feasible, because both schedules have the identical structural profile (slots 0–24, every team once per slot). The LB holds only under the priced-compact reading. Both points are disclosed correctly. |
| 2 | RESULT.md "Trust and replication" last paragraph | Low (disclosed) | The official RobinX validator wasn't run and no record was submitted. "Beats the listed best" rests on an independent rescoring, not on acceptance by the repository. My rescoring reproduces the official 15,521 under the same convention, which makes a validator disagreement unlikely. |
| 3 | RESULT.md "10,724 → 10,850" | Low | Comparing with Trick's 10,724 assumes that Trick's IP used the same compact, priced-round model. The bound XML gives only "IP formulation", so this can't be checked. It's almost certainly the same model, since any other reading gives a bound near 0. |
| 4 | RESULT.md line 5, "The witness is less than 8% above the minimum" | Cosmetic | That sentence doesn't repeat the LB scope. It's true only for OPT in the priced-compact model ((11,712 − 10,850)/10,850 = 7.94%). The previous sentence does give the scope. |
| 5 | Lean claims (`lean/`) | Not audited | I didn't run or review the Lean development. It covers only the UB and costs, which I verified independently, so no conclusion depends on it. |
| 6 | Novelty / priority (PRIOR.md) | Not audited (no network) | RESULT correctly says the review "does not establish priority". The snapshot `data/costs.html` shows `(0, 10724)` / `(0, 15521)` as the current row. I couldn't check for a newer entry offline. |

Arithmetic spot checks: the saving is 15,521 − 11,712 = 3,809, which is 24.54% of 15,521. The gap is 862. Both are correct.

## Bottom line

RESULT.md claims exactly what's proved:
* a feasible compact 1RR schedule at 11,712 versus 15,521;
* 10,850 ≤ OPT for the priced-compact model;
* global optimality open.

I found no feasibility, cost or certificate defect.
