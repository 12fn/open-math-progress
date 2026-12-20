# Referee audit: graph-state-product-sums (Opus, 2026-12-20)

**Verdict: SOUND.** I rebuilt every primary identity and checked it exactly, entry by entry. The lower-bound argument for 586 holds up under a hand re-derivation. The class identification is corroborated by several invariants I computed independently. The remaining caveats are minor.

## What I checked (independent code: `audit_c.py`, `audit_batch.py`, `lc_orbit.py`)

I retyped the graphs from the proof.md edge table and wrote my own expander. It sums c·∏ factors over Z at all 2^n bit strings and compares against (−1)^{q_G(x)}.

| Item | Result |
|---|---|
| 19: `19.txt`, 12 real products, 64 entries | exact PASS |
| 586: `586.txt` (32) and `586-single.txt` (48), 512 entries | exact PASS |
| 3718: `3718.txt` (64) and `3718-single.txt` (96), 1024 entries | exact PASS |
| Mutation control | flipping one weight, or deleting one edge from the graph, makes the check fail |
| Cut lower bounds | max GF(2) cut rank 3, 4, 5, so complex rank ≥ 8, 16, 32 (flattening rank) |
| 586 lower bound 20, finite premises | I applied each of the 5 Pauli words to F_G exactly (Y = iXZ). Each gives D F = εF with the listed sign, is identity on A, and has weight 4. Each cut on A has rank 4 (flattening rank 16), and every pair of words conflicts at a common site. The bound r ≥ 5(16 − 4(r−16)) first holds at r = 20. |
| 586 lower bound, the argument | Re-derived by hand. Lemma (3) holds: the base case, the three-group induction, d_0 + d_1 ≤ t, and the slice-dimension bounds t − d_0 and t − d_1 all check. The application also holds: K ⊆ L ⇒ dim OL = dim L − 16; a product in K must use an eigenvector at every active site; and anticommuting Paulis share no eigenvector, so the five index sets are disjoint. The result 20 ≤ r_586 is correct and makes no stabilizer or reality assumption. |
| Batch (927 rows) | My own Kronecker expansion over Gaussian integers (complex128, all values small integers, so exact). Every row passes: sum = scale·F_G, the cut rank equals \|A\|, the term count is below the old upper bound, and the CSV fields agree. 407 rows are exact-by-cut. The 5 omitted classes are 574, 578, 582, 583 and 584. |
| Class identification | **LC-orbit enumeration (my code, up to isomorphism)**: orbit sizes 2, 567 and 6, matching the quoted second catalogue column. Minimum edge count in the orbit is 9, 15 and 21, attained by 1, 2 and 1 graphs, matching the quoted tuples (9,3,1), (15,4,2) and (21,5,1). The middle entries are the edge-colouring sizes: the representatives' colour classes are valid matchings with 3, 4 and 5 colours, equal to the edge sets in proof.md. All graphs are connected. The vertex counts and Schmidt intervals (3<4, 4<6, 5<7 ⇒ 8–16, 16–64, 32–128) match the claims. |

I also re-checked the two-parity identity (1) and product formula (2) on paper: on each subcube with D free, f is affine. Their outputs are exactly the certificates I verified numerically, so the hand proof and the files agree.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md "Exact statement settled"; `audit_sources.py` | LOW | With no network I could not compare against the live Danielsen tables. My orbit-size and min-edge matches give strong evidence, but they rest on my reading of the catalogue's tuple columns, so the identification is corroborated rather than proven. The 932 batch inputs in `instances.txt` are likewise the authors' transcription, and I checked only internal consistency. |
| 2 | RESULT.md "Priority" | LOW (novelty) | For class 19, the 12-term bound follows readily from Schatzki et al. Prop. II.2, as the authors admit. The real news is 586 ≤ 32 and the lower bound 586 ≥ 20, 3718 ≤ 64, and the 927-row batch. Lead with those. |
| 3 | RESULT.md table header "Catalogue rank interval" | INFO | The catalogue gives Schmidt-measure bounds (log₂ of rank). The conversion to ranks is correct. |
| 4 | Lean | INFO | I did not rebuild Lean. The Python checks are what my verdict relies on. |

## Bottom line

All five sums are exact identities for the stated graphs. Those graphs are the right LC classes on every invariant I could compute offline, and the 586 lower bound of 20 is a correct proof. The authors' own `check.py` and `check_lower.py` also pass.

## Re-running

Run the scripts from this `audit-opus/` folder with Python 3.12 plus numpy, scipy and networkx. The venv used here was deleted after the audit, so recreate one in this folder first: `python3 -m venv venv && ./venv/bin/pip install numpy scipy networkx`. The pass/fail claims use exact integer or Fraction arithmetic; numpy is used only for the POVM simulation and the random-realization tests.
