# DONE

All eleven requested nimbers and the complete lists of winning first
moves are verified by independent replay. I regard the finite numerical
question as settled. The remaining trust in executed code is explicit
in [README.md](README.md).

The natural harder follow-up is to certify the next block beginning
with 77 under the same memory limit. The best lead is to keep 7 in
the producer's base and use seven-bit cofactor masks for the groups
above it. Then 77 belongs to the 11-group at place 7. The checker’s
current split at 5 would assign 77 to two groups, so it needs a new
split or separate treatment of this shared point. For the larger
table I would first enumerate just the normalized profiles needed by
the original openings, then process base subsets in cardinality order
with storage reclaimed after their last use. I have not tested a memory
bound for that extension.
