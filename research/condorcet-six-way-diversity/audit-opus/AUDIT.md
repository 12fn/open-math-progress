# Referee audit: six-way Condorcet diversity, M_6(8) = 41 and M_6(9) = 39

[Note added on 23 December 2026: `RESULT.md`, named below, is now `README.md`.]

**Verdict: SOUND.** I found nothing that breaks it. I independently recomputed every number in `cert/counts.txt` and reproduced `cert/six.txt` byte for byte, using a search engine written from scratch. I re-verified all four witnesses with my own checker. The reduction argument in proof.md is correct. The remaining caveats concern the trust boundary and checks I could not do offline. None of them is a mathematical gap.

Referee: Opus, 2026-12-19. Everything I wrote is in this folder. No git, no network, at most 4 threads, at most 6 GB `ulimit -v`.

## What I did

| Check | Tool (this folder) | Result |
|---|---|---|
| Recompute R_n(s) for n = 6..9, s = 39..45 | `ref_search.cpp` (new engine, see below) | **All 28 entries of cert/counts.txt match**, including R_8(42) = 0, R_9(40) = 0 and R_9(39) = 40016. Log: `run_K6_s39.log` (25.6 min wall, 0.8 GB peak). |
| Six-point scored table | `ref_search 6 9 39 4 six_ref.txt` | Identical to `cert/six.txt` (sha256 `40552c5a…6d6b`, 175,160 rows). My digit semantics are (role, position) never-conditions, not banned word pairs, so this also confirms the digit table in proof.md §2. |
| Validate the engine against brute force without pruning | `brute.cpp` (enumerates all 6^C(n,3) systems) | Exact agreement on every cumulative count for (K,n) = (4,4), (4,5), (5,5), so the pruning and the vertex-extension step lose nothing. |
| Lower-bound witnesses | `ref_lower.py` | All four files are distinct permutations of 1..n. Every triple passes Sen's never-condition, and separately has no majority cycle over any 3-voter profile with repetition. The full six-set histograms match proof.md §4 exactly, with minima 45 / 42 / 41 / 39. |
| Negative tests on my lower checker | `mut_lower.py` | Adding a cycle-creating order is rejected. Deleting order 12345678 from the n = 8 witness drops the minimum to 40. A duplicated row is rejected. |
| Witness structure | `ref_props.py` | The n = 6 and n = 8 witnesses are **maximal** Condorcet domains and peak-pit. The n = 7 witness is maximal but not peak-pit. The n = 9 witness is peak-pit; I did not check its maximality. |
| Smaller analogues | `ref_search` + `ref_witness.py` (D_f = all permutations obeying f) | M_4(4) = 9, M_5(5) = 20 and M_6(6) = 45 are the known maximum Condorcet-domain sizes for 4, 5 and 6 alternatives (Fishburn and others). Also M_4(5) = M_4(6) = 8, M_5(6) = 19 and M_5(7) = 18, each with matching upper and lower bounds. R_5(16) = 26,574 matches the scout's independent probe. |

**My engine is independent of theirs.** `ref_search.cpp` uses its own permutation indexing. It encodes bans as "role x not in position p" and gets the base table by forward checking with fewest-viable-digit branching. Each larger n comes from R_{n-1} by appending the new label's triples, with pruning on the six-sets that contain the new label by `popcount(mask) >= s`. There are no prefix tries, no deletion joins and no shared code. Pruning is sound because each extension only shrinks each mask. A six-set without the new label is already certified by membership in R_{n-1}.

## Point-by-point

**1. Definitions.**
- *Condorcet domain.* proof.md uses the standard definition: every odd profile has a transitive strict majority. It allows repeats and places no maximality requirement. §1's triple criterion is correct in both directions. Each word of class {abc, bca, cab} shares exactly one (alternative, position) cell with each word of the other class. So "misses one word from each class" is exactly Sen's never-condition, and that is what my checker tests.
- *Maximality and subclasses.* The upper bound is proved for all Condorcet domains, so it covers maximal and peak-pit domains too. For the lower bound, any Condorcet domain extends to a maximal one, and adding orders never shrinks a projection. So M_6 is the same whether or not "domain" means maximal. The n = 8 and n = 9 witnesses are peak-pit, so the two headline values survive even a peak-pit reading.
- *Abundance.* "At least s distinct orders in every six-set projection" is the only reading consistent with the paper's own quoted line "(6,42)-abundant domains exist for n = 6, 7". The search gives R_7(43) = ∅, so under a "more than s" reading the paper's existence claim at n = 7 would be false.
- *Monotonicity (proof.md §5).* This is correct. Restricting to a k-set keeps the never-conditions and keeps exactly the six-set projections inside that k-set, so M_6(n) ≤ M_6(k) for k ≤ n. Therefore R_8(42) = ∅ gives exclusion for all n ≥ 8, and R_9(40) = ∅ gives exclusion for all n ≥ 9.

**2. The upper-bound argument.**
- *Normalisation.* Relabelling so that the identity is in D is a bijection on alternatives and preserves every quantity. After it, abc is present on each triple, so the class-1 missing word lies in {bca, cab}. That gives exactly the six pairs in the table, and I checked all six against the words listed.
- *Relaxation.* D|_S ⊆ B_S(f) holds for a single global f, so an empty R_n(s) excludes every (6,s)-abundant domain. The argument never needs B_S(f) to extend globally. This is the key move, and it is valid.
- *Pruning in check_upper.cpp.* Branches with |P_d| < 39 are cut, and the minimax choice is only an ordering with an early exit. Neither can drop a solution. In the product traversal, a failed trial can leave stale entries, but they are overwritten before any recursion and restored on exit. That is correct.
- *search.cpp.* `if(!cost) return` fires only when every child is below the floor. The deletion-join identity is correct, and so is the `state[m-1]` guard.
- *Symmetry.* There is no symmetry reduction beyond the identity normalisation. Counts are labelled. That is valid, and the consequence is a larger search, not a gap.

## Issues found

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md "Exact target", proof.md §2 cross-refs | Low (referee limitation) | I could not re-read arXiv:2401.11912 offline: no network was allowed and the only local copy was a 429 error page. The quotes from Theorem 5 and the §2 / Definition 1 definitions are taken on trust from RESULT.md and scout/SHORTLIST.md. The robustness argument under point 1 means none of the plausible readings changes the conclusion. Before publication, someone should eyeball p. 2 and p. 8 of the PDF once. |
| 2 | RESULT.md "Formal scope", lean/ | Low (disclosed) | The upper bounds are computer-assisted. Lean takes `EmptyTable 8 42` / `EmptyTable 9 40` as premises. RESULT states this honestly. `EmptyTable` in Finite.lean matches the computed relaxation: for every f, some six-set has fewer than s admissible permutations. I did **not** rebuild Lean, because Case9 needs about 5 GB, which is right at my cap, so the Lean claims rest on `logs/lean.txt`. My independent recomputation now gives a third agreeing implementation of the premises. |
| 3 | RESULT.md table, row n = 7 | Info | The n = 7 witness is not peak-pit. This matters only if someone reads "domain" as peak-pit, and it does not affect the n = 8 or n = 9 claims. |
| 4 | proof.md §4 / RESULT | Info | The n = 9 witness has 486 orders. Its maximality is unchecked and does not need checking, since the minimum projection, 39, is the claim. |
| 5 | PRIOR_WORK.md | Info (not math) | Citation coverage is incomplete, with OpenAlex rate-limited, and RESULT says so. The paper's authors already searched extensions of maximal 7-point domains. The new contribution is removing the Problem 1 / maximal-restriction dependence, which this computation does. RESULT makes no priority claim, which is correct. |

I found no fake passes or weakened suites. The authors' counts include every threshold from 39 to 45, not only the two needed, and they are all reproduced. The checker compares full histograms, and the mutation tests are real.

**5. Is the claim the right size?** Yes. RESULT claims M_6(6..9) = 45, 42, 41, 39; M_6(n) ≤ 41 for n ≥ 8; and M_6(n) ≤ 39 for n ≥ 9. The last one is stronger than Theorem 5(6), and it follows from R_9(40) = ∅. All of these are proved. RESULT explicitly disclaims n > 9, extremiser classification, total size and Problem 1. "Unconditional" is accurate.

## Re-run

`bash run_all.sh` from this folder. It applies `ulimit -v 6000000` and 4 threads. The main step takes about 26 minutes.
