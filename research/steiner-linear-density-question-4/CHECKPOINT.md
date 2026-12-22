# Checkpoint, 21 December 2026

**DONE under TARGET.md.** There was no previous checkpoint at the start of this session. See [README.md](README.md), [proof.md](proof.md), [prior work](PRIOR_WORK.md) and [verified.txt](verified.txt). The exact value is an explicit convergent series evaluated by integer tests, with a geometric error bound. We have not found a simpler closed form.

## What worked

1. For $m$ equal bins take the maximum feasible span $a_m$ of a pairwise independent uniform label triple. Binning bounds the limsup by $(a_m+1)/m$. Independent refinement and smoothing ensure that every feasible profile gives positive weights on every allowed type with arbitrarily small loss beyond one bin.
2. Far pairs make the global column lattice and the per-point lattices manageable. Round both sets of counts. Color edges randomly, correct total counts and swap colors through common neighbors to repair degrees while preserving typicality. Apply Keevash, *The existence of designs II*, Theorem 7.8 separately to each type, including repeated labels. This gives the liminf bound $(a_m-1)/m$ along all admissible orders. Doubling the number of bins gives signed binary digits. Section 5 also gives an explicit finite upper error $2\sqrt v+O(1)$.
3. Keep offset ranks within bins for sharper computations. One common matrix of pair weights gives an upper bound. Three separate projection constraints give a sufficient lower test. The integer tables prove $`0.29439<\alpha<0.29448`$. The lower test has positive reserve after exact correction, allowing a strict inequality.
4. The replay command in [README.md](README.md) passed. One checker verifies final pair counts exactly. The other uses direct geometric positions and an absolute bound on the correction. The first seven series terms have independent finite certificates. Lean 4.33.1 checks the quotient identity and smoothing argument only.

## What did not suffice

* Solving the equal-bin fractional problem alone leaves positivity, congruences and exact triangle realization unresolved. Generic rounding of triangle totals does not enforce even the degree requirements at individual points. The two rounding steps and typicality proof resolve these issues.
* The ordered upper test by itself loses information about which two ranks form a pair. A feasible aggregate table cannot simply be used for the lower construction. The three-projection version permits using independent order statistics and a random permutation.
* Numerical minimization is ill-conditioned near the boundary. Residuals or failure to converge have no exclusion force. Only checked seeds were used. Optimizing arbitrary periodic widths improved some trial dual totals but was unnecessary for the stated result.
* The triage weight file and its checker were absent in the starting directory. The new proof and certificates are independent of that material. The fresh OpenAlex queries were rate limited, so the supplied 20 December citation screen was used.

## Status and optional next steps

The general target is proved, including a fixed advantage over the cyclic density. No further grid search is needed for the success rule. The main item to referee independently is the application of Theorem 7.8, especially the $(2,1)$ part sizes and exact degree conditions. For a simpler formula one could study whether optimizers in the continuous problem admit a finite description. A concrete computational follow-up is to use the sparse interval iteration in [discovery](discovery/README.md) with exact checks at further ratios inside the certified interval. This would sharpen the numerical evaluation only. The general reference simplex in series.py is expensive on large inputs.

