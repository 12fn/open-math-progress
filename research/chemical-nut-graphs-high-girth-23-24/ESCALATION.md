# DONE

Both orders, including the optional order 24, are settled by exhaustive computation. I am confident in these counts because independent traversals matched every candidate, with different isomorphism and algebra tests. The remaining trust gap is the absence of a Lean proof of the exhaustive upper bounds.

The natural harder follow-up is to determine the same two girth thresholds at orders 25 and 26. The single best lead is to keep the shortest-cycle traversal and partition the job by exact girth and initial attachment pattern. Deduplication must span patterns because the same graph can have several shortest cycles. Merge sorted canonical forms across partitions, then verify by the independent path-growth method with bins split by order and number of cubic vertices. Recheck the matrix bounds before changing orders. In particular, the prime and centered-lift bounds used here are justified only through 24.
