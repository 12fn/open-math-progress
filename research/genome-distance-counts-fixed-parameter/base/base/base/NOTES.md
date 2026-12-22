# Work log (UTC, 2026-12-20)

## 22:56
Read the two item-6 leads (only two files in scout), then Alexeev, Pologova and Alekseyev, arXiv:1503.05285v3, especially §§2–4, discussion and appendix. The requested extension is numerical. The source has a definition and a method, no conjecture about missing OEIS rows. Checked all four OEIS internal entries and b-file ends in memory. Some OEIS pages unavailable through web tool, direct reads worked. Last n = 13,12,14,13 in increasing ID order. Lean 4.33.1 and user scopes available.
Plan to implement the paper's insertion recurrence and check it independently via contraction of a third matching, exchanging what is fixed and what is counted. Check small n directly as well. No certified new rows yet.

## 22:59
The insertion run to 64 finished in ~75 s. For each size it keeps only types without 1-cycles and uses the binomial factor for restoring common adjacencies. First extension rows match the scout leads. Independent checker check.py uses a distinguished vertex, fixed black and gray matchings and a variable third matching, retaining types WITH 1-cycles. Started it slightly before output closed (missing file), reran after completion. Through n=30 both detailed and projected counts passed so far. OEIS b-file reads via urllib gave HTTP 403, curl worked.

## 23:00
Independent exact run completed successfully through 64 (about 68 s, ~1.43 GiB peak RSS). 3,690 cells, 3,495 beyond the b-files. 28,628 pairs of exact-type counts verified through n=30. Direct signed n<=8 and unsigned n<=9 breakpoint graph traversal passes. All eight mutations rejected (including sum-preserving shifts in all four extensions). All live prefixes matched cell by cell. Next, a Lean kernel check of as many rows as feasible. Plan to use an include/exclude tree for the reduced partitions, with the one-cycle rule, and radix packing for the row vector.

## 23:03
Direct one-row Lean trial worked but initially cost 12 s at n=15 due to well-founded recursion. Passing three prior levels by structural recursion and using Nat.rec to build lookup functions cut the cost. n=30 alone passed in 37 s at ~4.7 GiB, no axioms. Testing a joint theorem in decimal through 30. Each Lean layer enumerates partitions without ones, with a base-32 key for matching lookups. A power-of-two packing of output cells avoids updating lengthy lists.

## 23:06
Prior-work check found the exact distinguished-vertex recurrence in Kanunnikov & Vassilieva, EJC 23(1) P1.53, Theorem 2 and §4.2. Added credit. The first *unpacked* Lean theorem rejected the table. The signed row at 30 needs more than 128 bits per cell, so the previous packed-only equality was insufficient. Increased width to 160 (29! times 2^29 < 2^160), retaining a decimal comparison of all outputs. No such packing in either Python computation.

## 23:12
Corrected decimal Lean run passed all sizes 1–30 together. Final Hultman.lean took 39 s at ~4.76 GiB RSS under the 6 GiB scope. The main theorem and capacity lemma have no axioms. Added arithmetic lemmas for the distance projections (only permitted axioms). lean/audit.py checked literals and kernel rejection at 14. Full Python replay passed again on the final five files, including 3,495 additional cells over 204 rows. Direct check and the expanded mutation suite including the final signed 4-break row at 64 passed. All four displayed sample rows and per-table extension counts were compared against the files.

Rechecked the literature and public listings including the four live OEIS files. Semantic Scholar, OpenCitations, Europe PMC and Crossref were usable. OpenAlex API and the raw Left to Solve statement index were rate limited. No newer public rows located, no priority claim. PRIOR_WORK.md records coverage and credit. README.md, proof.md, lean/faithfulness.md, CONJECTURES.md (none) and ESCALATION.md (DONE) complete. All outputs below 5 MB.
