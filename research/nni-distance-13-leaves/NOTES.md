# Work log (UTC, 20 December 2026)

06:26. Read the source via the Ghent PDF, sections 2–3 and Table 2.
It is a journal paper. No arXiv ID is supplied for item 6. The explicit
23 target is the scout's. Only the markdown files were present under scout/.
Confirmed the requested systemd scope works. Plan to quotient by source
cherry flips using repeated colours, dense ranks by recursive multiset
partition and a full BFS. No new numerical result yet.

06:30. Fresh dense mixed-radix multiset BFS (search.cpp) found 23 from
(((a,a),((b,b),(c,c))),((d,d),((e,e),(f,f)))) with implicit root leaf.
Exploratory runs have yet to find 24. An early shape enumeration failed to
normalize both inputs to a rerooting comparison and overcounted. Normalizing
the subtrees consistently now gives 66 representatives. Starting a full
sweep since the timing suggests the diameter itself may be within reach.
Plan independent verification of distances by streaming all ternary
resolutions and checking the Bellman conditions, plus separate shape check.

06:36. Independent ternary-resolution checker accepted the first distance
array and Python split comparison accepted the 23-move numeric path. A
mutation initially detected the invalid edge but crashed on process exit
during concurrent traversal. Replaced the parallel exit by a shared
atomic failure flag, checked after joining. All three mutations now
reject cleanly, including swapping labels while retaining the histogram.
Added a fast small-subtree cache to the BFS for the remaining rows.
Lean target: formalize a kernel-checked concrete path and the certificate
logic. The complete billions-of-vertices verification is external.

06:40. Breakthrough on row 66, the caterpillar. Maximum 24 on 3,774,320,550
coloured vertices with just one at 24. verify.cpp accepted every label and
check.py accepted the numeric path cert/diameter.path. Target shape is row
65. Starting an independent reverse computation using the three target
cherries and a different propagation algorithm. Switched the Lean path
witness to this pair. Global upper bound still being checked.

06:51. Independent reverse triangle passes accepted, 1,979,000,100
slots and one at 24 from T, including S. Lean now proves the concrete
source rigidity condition and reachability equivalence without additional
assumptions. Both failing distance mutations on the large row 66
(swapped labels, and a two-layer array with the correct revised census)
were rejected for the intended reasons. Broken forward and reverse paths
and duplicate shapes were rejected too. Rows 1 through 35, plus 40, 56,
63 and 66 have passed the array checker. No contradictory prior result
found in the literature search so far. OpenAlex filtered queries hit
HTTP 429, used Semantic Scholar and OpenCitations as well.

07:06. Rows 1–61, 63 and 66 have passed. All the completed rows except
66 have maximum 23. There are three more source arrays to verify. The
independent orbit-count recurrence matches the state counts for 2 through
6 cherry colours. The checker-alone replay also worked on row 1. Lean
now includes the labelled distance theorem conditional on a local
certificate. Testing whether the farthest pair is unique up to relabelling
and reversal, which depends on the remaining layer counts.

07:13. DONE. Row 64 added a second extremal type, with both endpoints
of shape 64. Row 65 independently reproduced the reverse layer census.
All 66 source arrays passed. Rows 64,65,66 each have one coloured state
at distance 24, all other sources have maximum 23. Independent skeleton
generation, orbit counts, path checks and the stabilizer calculation
confirm the two orbits of unordered extremal pairs. A standalone
reconstruction for row 64 passed too. Regenerated both concrete Lean
proofs and checked with Lean 4.33.1. Final small and full mutation tests
passed including the altered orbit count. Compared the acceptance logs
with all 66 summaries and the three path files with fresh lifts from
the logs. Removed the intermediate arrays and build products. Revisited
the literature and trackers, no earlier solution located. See PRIOR.md
for limits and RESULT.md for reproducibility.
