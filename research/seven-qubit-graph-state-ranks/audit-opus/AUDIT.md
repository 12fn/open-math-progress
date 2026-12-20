# Referee audit (Opus): graph-state-rank-lower

**Verdict: SOUND.** The six seven-qubit graph states (Danielsen IDs 39, 40, 41, 42, 44 and 45) all have complex CP rank exactly 12. The odd-ring lower bound r(C_{2m+1}) ≥ 3D_m·2^m / (2(1+D_m)) holds for m ≥ 3, as does its integer form (5). I could not break any step. The remaining issues are about scope and provenance, not correctness.

Audited on 2026-12-20. I re-derived everything with my own code in this folder. None of the authors' `verify.py` is reused. All scripts use only the standard library and exact arithmetic. Run them from `audit-opus/`.

| Script | What it checks independently | Result |
|---|---|---|
| `indep_check.py` | Exact Gaussian-integer evaluation of all 2^n amplitudes for every upper decomposition (5-cycle and the six 7-qubit rows). Stabilizer words come from the binary (x, Γx) representation, not from amplitudes. Flattening ranks use exact rational elimination. The script also finds the partner word on cB and the heptagon words on the standard C7. | 6-term (C5) and 12-term (×6) sums are exactly proportional to T_G. Every cut word is a stabilizer, supported on cA, active off c, with both halves at full rank R. Each partner is the *unique* nonidentity stabilizer on cB and has the same axis at c. |
| `leaf_check.py` | Equation (6) by direct Hadamard summation, and the §5 hypotheses on the cores A and B. These hypotheses are: one weight-3 word per triple, three axes per ordered pair, pair ranks 4, and the affected triples (by sign and, separately, by an 8-dimensional joint image). Also the conflicting affected pairs. | All pass for 39, 41 and 45. There are 4, 6 and 10 affected triples, with 4, 10 and 30 conflicting pairs. |
| `ring_cuts.py` | All explicit §4 cuts for m = 3…8: the Y cut, the H cut and its reflection, L_j and F_j. Each is checked to be the unique word on 0A and 0B with GF(2) cut rank m on both halves. Also checks the claimed X and Z conflict pairings (m−1 and m−2 pairs on distinct sides), the Y/X positions used in the Y count, and the integer bound (5). | All pass. (5) gives 11, 22, 43, 86, 170 and 339 for m = 3…8, against the previous 2^m+1 = 9, 17, 33, … |
| `all_rows.py` | Recomputes the slice-count lower bound and the upper sums for all 165 rows. | Same census as the claim: 9-site rows give 70 at 22/24, 43 at 22/–, 43 at 21/24 and 2 at 16/24. No row fails. |
| `lc_classes.py` | Checks that the six 7-vertex inputs are connected, have the minimum number of edges in their labelled LC orbit, and are pairwise LC+isomorphism inequivalent. | All pass. Row 40 is C7, mapped by relabelling (0,1,6,3,4,2,5). |

Logs are in `*.log`.

## Line-by-line check of the lower-bound proofs

* **§2 inequality (1).** Contracting site c with the functional that kills the chosen ray gives UDV^t of rank ≤ R/2. The reason is that the functional is a left eigenvector of the c-letter, so the contraction is an eigenvector of P_A. That needs P_A ≠ I, which every certificate satisfies. Deleting M from U leaves rank R−k+e_A. Sylvester then gives k ≥ q+e_A+e_B. Correct.
* **(2) d_A ≤ e_B.** The rows of Π_wrong·U·diag(ψ) lie in ker V, and ψ ≠ 0 on M. Correct.
* **Consequences 1–3 and (3).** k = q forces matching on both sides, and k = q+1 forces it on one side. The per-position bound q−2d_A holds because the correct projections of non-matching columns span ≤ 2d_A, by the block decomposition at p. Disjointness at a conflict position gives d+d' ≥ (q−t)/2. A paired cut gives d_A+d_B ≤ t. Correct.
* **(4) and rows 42, 44, C5.** The six ray groups are disjoint, so r ≥ 6q+2h. With h = 3 and R = 8 this gives 7r ≥ 78, so r ≥ 12. My code confirms h = 3 at vertex 0 for both 42 and 44. For C5, 7r ≥ 36 gives r ≥ 6.
* **Heptagon (§3).** h = 2 forces r = 11 and q = 1. I checked by hand the size-2 X-group step: if K_0 fails, the cuts 136 and 146 force XIXIYYI and XIYYIXI, which conflict at site 2. I also checked the singleton-Y pattern YYXXXXY and the propagation (an X-group of size ≥ 3 at every site, then all Y groups are singletons, then Y at j+1 and X at j+2 clash). All correct. All five word pairs are verified on the standard cycle.
* **§5 two-product lemma.** I checked each step: injectivity when a shared factor is unmatched, at most two hits per product, the subcube support argument, ratios ±1 hence v_i ∝ (P_Q)_i u_i, two unhit axes forcing the third axis, the incidence count (18 ≥ 10+2s, so s ≥ 4), and the final count (24 > 20). Correct.
* **§6 leaf argument.** The off-diagonal functional gives the bound (pair span of mixed terms) ≤ r−8 ≤ 3. Then a, b ≥ 2 (a = 1 would make one term match two conflicting affected words). Next the block decomposition, then the indecomposable-block dimension ≥ d+1 (the diagonal-invariance and spectral-projector argument, a qubit case of Lovitz–Petrov Thm 4). Blocks with s ≤ 4 are replaceable, so there is one block with 5 ≤ c ≤ 7. All five sites must vary because of the one-site contraction rank ≥ 4. So c = 7, a = b = 2 and the pair spans are ≤ 3. The two 00-terms then have dependent wrong projections on all ten triples, which contradicts §5. Correct.
* **§4 family bound.** The X-chain gives (m−1)(q−t)/2 ≤ mt and hence t ≥ aq. The Z-chain gives t ≥ bq. The Y count holds because the side-A word has Y at i+1 and the reflected side has X at i+2. The 110-pattern disjointness gives ≤ 3/2 matches per Y. Hence L ≥ 16Nq/7, and summing occurrences gives (5). The limit 240/181 checks out. The m = 4 case gives 22 ≤ r(C_9).
* **§8 prism reduction** (rows 487 and 533 only, conditional on p). I read it and found no error. The bad-set span ≤ 3, 2h ≤ 9, and slice costs 2/2/4/6 all check, because the 2×2×2 tensor rank is ≤ 3. I did not re-derive its finite inputs beyond the authors' check.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | `graphs.txt`, RESULT.md "paper's list" | Minor (provenance) | The six 7-qubit IDs come from Danielsen's database label `3<4`, not from a list in arXiv:2209.06320. With no network I could not re-fetch the catalogue to confirm that 39–42, 44 and 45 are *all* the `3<4` rows (for example, that 43 is not one). I did confirm the six are distinct LC classes, connected, minimum-edge representatives, and that 40 is C7. Before publication, run `catalogue.py` live. |
| 2 | RESULT.md §"What is settled" | Minor | The claim that the paper's printed guess 3·2^n contradicts its own upper bound 3·2^{n−1} could not be checked against the PDF offline. If true it is a typo in the source. Phrase it neutrally. |
| 3 | proof.md §3 table vs `graphs.txt` row 40 | Cosmetic | The heptagon words use the cyclic labelling 0…6. Row 40 in `graphs.txt` is labelled differently (edges 01 02 15 26 34 35 46). The checker uses `cycle(7)` directly. This is valid because rank is invariant under relabelling, but say it explicitly. |
| 4 | proof.md §4, Y count | Cosmetic | "matches to Y at i+1 and X at i+2" mixes two sides: Y at i+1 comes from the first word and X at i+2 from its reflected partner. The bound is right, but the sentence should say so. |
| 5 | RESULT.md / lean | Informational | The Lean part is partial, and its scope is stated correctly. The trust rests on the paper proof plus finite checks, and I have re-derived both. |
| 6 | Scope | Informational | The nine-site 21/22 bounds and the C9 range 22–24 are lower bounds only. r(C_9) = 24 remains a conjecture (CONJECTURES.md) and is correctly not claimed. |

No WRONG or major issue was found.
