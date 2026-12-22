# Referee audit: centred common treatment, saturated AR(1) blocks

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

## Verdict: SOUND WITH FIXES

The theorem, equality list, subadditive extension and minimax formula are all correct as proved. I found no gap in the mathematics. The fixes are to wording: which part of the Jin–Morgan conjecture is settled, one false "recovers the known cases" sentence, a title that is false for negative r, one missing prior result, and internal process language.

| Claim | Status |
|---|---|
| Central stars E-optimal for AR(1), 0 <= r < 1, all b >= 2, k >= 2 | **Correct.** Paper proof checked line by line; Lean theorem rebuilt; brute force agrees |
| For 0 < r < 1 these are all the optima (r = 0: exactly the stars) | **Correct.** Paper proof only, not in Lean; brute force agrees on the complete list |
| Extension: nonincreasing, nonnegative, positive definite, 1-rho subadditive | **Correct.** Optimality is in Lean; the equality rule is paper only |
| min_D E(D) = min_s L_s for any common positive definite block covariance | **Correct.** Paper only; brute force agrees on random non-Toeplitz covariances |
| "The question settled" next to the quoted conjecture | **Overstates.** Only the AR(1) case and a subclass are settled |

## What the source says (preprint downloaded and read)

* **Quotes.** Both are verbatim from section 6, pp. 16–17.
* **Scope of the conjecture.** "We conjecture that the same strategy is E-optimal" refers to the paper's whole class (3)–(5): 1 > rho_1 >= ... >= rho_{k-1} >= 0 with positive definite covariance. AR(1) is named only as a special case that resisted proof. Negative r is outside it, since (4) needs rho >= 0.
* **Uniqueness was not conjectured.** The complete list of optima is an addition by this work.
* **Same criterion.** Section 5 minimizes the largest eigenvalue of the Moore–Penrose inverse of C_d, equal to the maximum variance over normalized contrasts. Competitors are all connected designs, with all treatment contrasts estimable. Binarity is derived (Corollary 2.2), not assumed. The proof's definitions match.
* **Already proved there.** Lemma 2.1 (unique estimators), Corollaries 2.2–2.4 (binary, at most one shared treatment, unique chains), Theorem 5.2 (E-value of d*), Lemma 5.3 and Theorem 5.4 (averaged two-block sufficient test), Corollary 5.5 (**k = 3 for the whole class (3)–(5)**), Corollary 5.6 (k = 4, AR(1)).
* **Jin's 2004 dissertation is public** (https://hdl.handle.net/10919/29730). I read the E-optimality section and searched the rest for E-optimality and conjecture passages. It adds Corollary 2.6: for equal correlations rho_1 = ... = rho_{k-1}, every star is E-optimal, for every k. That is a positively correlated case inside the extension. It is not credited. I found nothing there for AR(1) with k >= 5.

## Findings

### Medium (fix before publishing)

**M1. README.md headline and section title read as if the whole conjecture is settled.** The limit appears only at the end of the section.
Replace the verdict line with:
> **Verdict — the AR(1) case of the Jin–Morgan conjecture is proved for every block size and every 0 ≤ r < 1. Their conjecture for all nonincreasing nonnegative correlations remains open for k ≥ 4.** For 0 < r < 1 we also show that these layouts are the only optima, which Jin and Morgan did not conjecture.

Replace "## The question settled" with "## The question and the case settled". After "The strategy is design (6)." insert:
> They conjecture this for every positive definite within-block correlation with 1 > ρ₁ ≥ … ≥ ρₖ₋₁ ≥ 0. We settle AR(1) and a wider subclass, not the full conjecture.

**M2. README.md: "The proof works for k ≥ 2 and recovers the known small and uncorrelated cases" is false as written.** Corollary 5.5 covers k = 3 for the whole class. Take rho_1 = 0.6, rho_2 = 0: admissible and positive definite (determinant 0.28), but 1 - rho_2 = 1 > 0.8 = 2(1 - rho_1), so it is not subadditive and this proof does not reach it. Replace with:
> The proof works for k ≥ 2 and recovers the uncorrelated case and the known AR(1) cases k ≤ 4. It does not recover Jin and Morgan's k = 3 theorem in full, which covers every correlation in their class.

Replace "The full conjecture without subadditivity remains open here." with:
> For k ≥ 4 the conjecture without subadditivity remains open. Jin and Morgan proved k = 3 for their whole class.

**M3. Titles are false for negative r.** AR(1) normally allows -1 < r < 1. For k = 3, r = -1/2 the paper's own formulas give a central value of 5.25 and an end value of about 3.31, so the end position wins. Numerically the two ends are the best positions for k = 3,...,8 at six negative r. Use:
> README.md: # Centre the common treatment in saturated blocks with nonnegative AR(1) correlation
> proof.md: # A common central treatment is E-optimal for saturated blocks with nonnegative AR(1) correlation

Optional sentence for README.md:
> The sign restriction matters. For k = 3 and r = −1/2, placing the common treatment at an end is strictly better than at the centre.

**M4. Missing credit.** Add to PRIOR_WORK.md (first list) and shorten for README.md credits:
> [Jin's 2004 dissertation](https://hdl.handle.net/10919/29730), *Optimal Designs with Limited Resources*, Corollary 2.6, already shows that under equal positive correlations every layout with one common treatment is E-optimal, in any position and for every k. Its AR(1) result, Corollary 2.8, stops at k = 4.

### Low

**L1. Internal terms.** Exact replacements:
* README.md, "All 3,663 inequivalent left-side comparisons on the six-size probe grid" → "All 3,663 inequivalent left-side comparisons for k in {5, 6, 9, 12, 20, 31}".
* README.md, "This is a new verification of the probe grid, independent of the original floating-point software." → "The check uses integer arithmetic only."
* README.md, "The supplied scout argument proposed the subadditivity, sorting and separate-eigenvector steps. This work verifies that route and gives a direct comparison using two transports of one contrast, as well as the equality proof." → "The new steps here are the subadditivity condition, the reflected sorting, the use of a separate maximizing contrast in each block, and the equality proof."
* proof.md, "The supplied scout argument already proposes the absolute values, reflected sorting, subadditivity condition and separately scaled block maximizers. The proof above verifies them, supplies the direct bound argument, and spells out the reduction and equality cases." → "The absolute-value step, reflected sorting, subadditivity condition, separately scaled block maximizers and equality cases are new here as far as we know."
* PRIOR_WORK.md, first sentence "I used rank 3 and the shared search record of the supplied NOVELTY audit as the baseline." → delete.
* PRIOR_WORK.md, bullet beginning "The supplied scout proof is the source" → delete the bullet.
* PRIOR_WORK.md, "The read-only scripts in the audit directory" → "The read-only scripts in the search-scripts directory" (and rename the directory), or drop the paragraph and scripts.
* CERTIFICATES.md, title → "# Exact integer verification on a finite grid"; "or the original probe" → delete.
* CONJECTURES.md points to ESCALATION.md. Move the open question into CONJECTURES.md.
* Do not publish `scout/`, `audit/`, `NOTES.md`, `ESCALATION.md` or `.sweep-prompt.txt`.

**L2. README.md wording for even blocks.** "Either middle position can be chosen independently for each even block." → "When k is even, either of the two middle positions may be used, chosen separately in each block."

**L3. Lean name.** `jin_morgan` suggests the full conjecture. Rename it `jin_morgan_ar1`, here and in faithfulness.md.

**L4. AI disclosure.** README.md does not say the work was produced by an AI agent. Add a line naming the system used and stating what was checked by whom.

No gendered pronouns for named people in the public files (`scout/NOVELTY.md` has "His" for Uddin; another reason to drop it). The bibliographic data checked are right: JSPI 138 (2008) 3299–3308, Bailey, the Handbook, both Uddin abstracts. The odd "vining-geoffrey1" URL really is J. P. Morgan's page.

## The proof, attacked step by step

* **Unique estimators.** Block-balanced weights and treatment contrasts both have dimension b(k-1) = v-1, and connectedness gives surjectivity, so the map is bijective. This is what makes a two-block estimator a valid lower bound. Correct.
* **Repeated labels, double links, tree-like competitors.** The incidence multigraph is connected with bk = b+v-1 edges, hence a tree. Repeats inside a block are excluded, not overlooked. Every competitor has two blocks sharing one treatment, and only those two blocks are used, so the rest of the tree is irrelevant to the bound.
* **Two-block cancellation, unequal positions s, t.** A z_s + B w_t = 0 always has a nonzero solution, including when an anchor entry is zero. After cancellation the norm is A^2+B^2 and variances add. The bound is a weighted mean of L_s and L_t. Correct for any positive definite R.
* **Attainment.** For a star the squared contrast norm is the free norm plus the square of the summed anchors, so E <= max L. Correct.
* **Nonnegative reduction.** The anchored entries d(a)+d(b)-d(|i-j|) are nonnegative: monotonicity on the same side, subadditivity on opposite sides, with a+b <= k-1. Correct.
* **Reflected sorting.** M = s+c <= k+1. The cross distance M-i-j is at least |i-j| because 2max(i,j) <= M. The rearrangement holds for signed entries. The unmatched tail lies strictly right of c, so its entries are nonnegative. The negative entry lands at s, preserving the sum and free norm. A fixed midpoint and M = k+1 cause no trouble. Correct.
* **Even k.** The two centres are mirror images, so L is equal and mixed choices are allowed. Correct.
* **Equality.** For 0 < r < 1 and s noncentral, M <= k leaves position k unmatched, giving strict gain from z_k > 0, z_s > z_c and k-c < k-s. A non-star has two disjoint blocks. The path estimator between them cancels every link label and each internal block adds strictly positive variance. A star with one bad position loses by pairing that block with any other, because both anchors are nonzero. Correct.

## Lean

Rebuilt in a scratch copy with Lean 4.33.1, warnings as errors, exit 0, sources byte-identical. No sorry, custom axiom or native_decide. `jin_morgan`, `exists_optimal`, `subadditive_case` and `transfer` use only propext, Classical.choice, Quot.sound.

**Formalized.** For b >= 2 and bk+1 = b+v, take any star S whose anchors are all central, and any layout D with that size equation and a zero kernel on block-balanced weights. Every L >= 0 that bounds the variance form of D against its squared contrast norm also bounds S. This holds for r^n with 0 <= r < 1 (`jin_morgan`), and for any antitone rho with rho(0) = 1 and 1-rho subadditive below k (`subadditive_case`). Star existence is proved, as are binarity and at-most-one-shared-treatment inside `Layout.lean`.

**Not formalized.** The linear model, BLUE and Moore–Penrose identification; positive definiteness; the E-value as an attained maximum; the complete list of optima; the minimax formula. README.md already says this accurately.

**Not vacuous.** I instantiated `exists_optimal` at b=3, k=5, v=13, r=1/2, and checked by `decide` that `Middle` picks exactly the third position for k=5 and exactly the third and fourth for k=6. For positive definite covariance the all-bounds formulation is equivalent to minimizing the E-value.

## My computations (floating point, independent code in this folder)

* **`brute.py`.** Enumerates every set partition of the bk plots into v labels, including repeats within a block. It tests connectedness by rank of C_d and computes E from the full GLS information matrix. No tree lemma is used. Runs: b=2, k=2..9; b=3, k=3..7; b=4, k=3,4,5 (741,285 partitions, 180,625 connected for the last). At every positive r tested (0.02, 0.1, 0.3, 0.5, 0.7, 0.9, 0.98; only 0.1, 0.5, 0.9 for b=4, k=5) the optimal set was **exactly** the central stars. At r=0 it was exactly all stars.
* **`hunt.py`.** b=3, k=3..6. 205 random subadditive correlations: optimum and full equality set correct every time. 100 random general covariances: min E = min_s L_s every time.
* **`hunt2.py`, `hunt3.py`.** Search for L_s < L_centre in the full Jin–Morgan class, k=4..10, then directed at k=4..20 where the central maximizer has mixed signs and this proof cannot apply. **No counterexample.** The smallest margin found in the mixed-sign region was 3.6% (k=17). The unrestricted search only reached exact ties. This is evidence for the open part, not proof.
* **`negr.py`.** Negative r: the ends win, see M3.
* **Author's checks.** check.py passes 3,663 comparisons, mutate.py rejects all five, and generate.py reproduces grid.jsonl byte for byte.

## Not checked

* The published JSPI text (paywalled); only the June 2006 preprint.
* Full texts of the citing papers and the Handbook. My own novelty search was one web search, the Semantic Scholar citation list and the dissertation, so priority stays unverified.
* PRIOR_WORK.md's claims about boards, GitHub, OEIS and MathOverflow searches.
* The counterexample hunt is heuristic and floating point; no exact certificates.
