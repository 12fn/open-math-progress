# Adversarial audit: generalized Hultman tables through n = 64

**Verdict: SOUND WITH GAPS.** All 3,690 cells are right wherever I could check them exactly. The two **unsigned** tables are confirmed exactly through n=64 by a method that shares nothing with either of their programs. For the two **signed** tables I had no independent exact method past n=11. The new signed rows rest on their two recurrences, which really are different algorithms, and on my Monte Carlo agreement at n=13, 14, 20, 30 and 64. No errors found.

## 1. Definitions

The four tables count circular one-chromosome genomes on n genes by k-break distance to a fixed circular genome (+1,...,+n). Intermediate genomes may have any number of chromosomes. A move rematches at most k adjacencies. For n<k the convention is also "at most k". Totals are (n-1)! unsigned and 2^(n-1)(n-1)! signed. Rows run d = 0..floor(n/2) for k=3 and d = 0..floor((n+1)/3) for k=4, so n=2 unsigned pads a zero (`1 0`).

| A-number | Model | Last OEIS n | First new row (n) |
|---|---|---:|---|
| A264614 | unsigned (co-oriented) 3-break | 13 | 14 |
| A264615 | signed 3-break | 12 | 13 |
| A264616 | unsigned 4-break | 14 | 15 |
| A264617 | signed 4-break | 13 | 14 |

There are 195 prior cells (55+48+49+43 flattened b-file terms, consistent with rows starting at n=1). Added: 204 rows and 3,495 cells (1,033+1,040+708+714). I recomputed these counts from the files. The displayed first new rows in README.md match the files.

## 2. My own computations (all code in this folder)

| Check | Method (mine) | Range | Result |
|---|---|---|---|
| `bfs.py` | Distance **straight from the definition**: BFS over *all* perfect matchings of 2n extremities, with moves rematching ≤k edges, no distance formula used. Unsigned run with both "any" and "bipartite-only" intermediates. | unsigned n≤6, signed n≤5, k=3,4 | 34/34 rows match. This validates the APA (2)-(3) distance formulas, the at-most-k convention for n<k, and the claim that unsigned intermediates don't matter. |
| `brute.c` | Literal breakpoint-graph tracing over every rooted circular word (my own extremity encoding, Heap's algorithm, 4 threads) | unsigned n≤14 (6.2e9 genomes at n=14), signed n≤11 | All rows match, **including the new A264614 row at n=14**. |
| `unsigned_char.py` | **Fully independent exact method.** C₁(μ) = #{n-cycles σ : σγ⁻¹ has type μ} = \|C_μ\|·∫₀¹ ∏ᵢ((1−s)^{μᵢ} − (−s)^{μᵢ}) ds. Only hook characters survive on an n-cycle, and 1/binom(n−1,r) is a Beta integral. Summed by the exponential formula with distance marks, evaluated at s=0..63 and integrated exactly by rational Newton–Cotes weights. No partition enumeration and no recurrence of theirs. | **A264614 and A264616, n=1..64** | **0 mismatches in all 128 rows.** Row sums = (n−1)! and every value integral (checked). 13 s. |
| `part_check.py` | The same integral, applied per partition | cycles.tsv unsigned column, all 4,507 partitions with n≤22 | 0 mismatches |
| `mc.c` + `mc_cmp.py` | Uniform random signed genomes, distance histogram compared to the certificate proportions | signed n=13, 14 (2e8 samples each), 20, 64 (1e8), 30 (1e8 and a fresh-seed 2e8) | All χ² fine. The first n=30 4-break run had χ²=8.7 on 3 df. A rerun with a fresh seed and 2e8 samples gave 1.5, so that was a fluctuation. |

## 3. Their checks

* **Independence.** It's real. `generate.py` runs a forward gene-insertion operator (APA Thms 3.1/4.1) and keeps only singleton-free types plus a binomial restoration. `check.py` runs a Kanunnikov–Vassilieva distinguished-vertex contraction on a third matching, with the double-counting identity (3). They share no code and use different recurrences. Both are partition-type recurrences, though, so they aren't independent at the level of model choice. My BFS and brute-force runs cover that through small n.
* **`check.py` under the 6G cap:** `PASS through n=64. 3690 distance entries (3495 past prefixes), 28628 pairs of cycle counts through n=30.` 68 s (`check.out`). It verifies exact divisions, row masses, widths and every partition key.
* `mutate.py` is a reasonable negative-control set. I didn't rerun it. My own computations replace it.

## 4. Lean

I ran `lean/run.sh lean/Hultman.lean` under the cap (lean.out): no errors or sorries. `checked` and `capacity` use no axioms. `distance3` and `distance4` use only the standard three. I also ran `lean/audit.py`: the literals match the files through n=30, and the kernel rejects a shifted n=14 row. The statement is `allRows 30 = <literal>`, where `allRows` is a **Lean implementation of the same KV contraction recurrence as check.py**. It isn't a formal statement about genomes or k-break distance. README.md and faithfulness.md disclose this.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | README.md "Proof and trust level" (signed tables A264615 n≥13, A264617 n≥14) | **Minor gap** | No exact check of the new signed rows outside their two recurrences. The external exact evidence stops at brute force n≤11. Monte Carlo through 64 only rules out gross errors, not single-cell off-by-small errors. The two recurrences agreeing on every cell makes a shared error unlikely but not impossible. An α=2 (zonal/Jack) analogue of my integral formula would close this. |
| 2 | README.md headline "A Lean 4.33.1 theorem checks all four distance tables through 30 genes" | Low (wording) | Lean checks a recurrence program's output, and that program is the same algorithm as check.py. So it adds implementation assurance, not mathematical independence. `tip` also uses floor division in Lean, and exactness is checked only in Python. The Limits paragraph discloses this, but the headline oversells it. Suggested wording: "Lean kernel-evaluates the contraction recurrence and confirms the four tables through n=30." |
| 3 | proof.md §Statement, n<k convention | Info | "At most k" for n<k is a modelling choice. It agrees with the OEIS small entries and with my BFS, so the tables are consistent with OEIS. Say this explicitly in any OEIS submission. |
| 4 | check.py `archives` hashes and scout/SHORTLIST.md quotes | Info | I couldn't refetch OEIS (network barred), so I didn't confirm prefix provenance directly. My brute force independently reproduces every prior row except A264615 n=12 and A264617 n=12–13. Those three rows agree with the scout's quoted OEIS rows. |
| 5 | README.md quote of APA §4.3 | Info | Not re-verified against the PDF here, which was offline. |
| 6 | Novelty | Out of scope | Not re-audited. Per the novelty-gate policy, re-audit before publishing. |

## Reproduce (from this folder)

`python3 bfs.py 6 5` · `gcc -O2 -pthread -o brute brute.c && ./brute N S` · `python3 cmp_brute.py` · `python3 unsigned_char.py 64` · `python3 part_check.py` · `gcc -O2 -pthread -o mc mc.c && ./mc N 1 SAMPLES [SEED]` · `python3 mc_cmp.py OUT 1`. Raw outputs are the `*.out` files. Binaries were deleted after the runs. No venv was created.
