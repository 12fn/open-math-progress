**SOUND WITH FIXES**

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

> *Notes in square brackets were added for publication. The "earlier package" is now the neighbouring page [archimedean-lattice-orientation-bounds](../../archimedean-lattice-orientation-bounds/README.md).*

The theorems and the number are correct as far as I could test them. I found no mathematical error. Both main ingredients of the proof are close to published results that the package does not cite. That is the one serious defect. The other fixes are wording and packaging.

Referee: an AI model (Claude). No human expert has checked this.

## 1. Results by claim

| Claim | Verdict | Basis |
|---|---|---|
| Strict log-concavity of λ_w for all w ≥ 2, log gap ≥ 2/9^w | Correct | Proof read line by line, plus own code |
| Finite gap ≥ (m−2)·2/9^w, equality for m = 1, 2 | Correct | Same |
| Sign of 1−q on x ≥ 1, y ≥ 0 | Correct | Same, 3430 exact finite inequalities |
| Theorem 2 (wired graphs, q ≤ 1) and the coefficient bound (5) | Correct | Read, plus 753 random graph/point pairs |
| Reverse inequality for P_w □ H, q > 1 | Correct; strict only if H has an edge | Read, plus 98 exact cases with 7 graphs H |
| Tree formula and inequality for P_w □ H | Correct; strict only if H has at least 2 vertices | Read, plus 7 graphs H |
| α_0 < 2.858099204914 | Correct | Recomputed without the package's data |

## 2. What I tried to break

**one-source.md**
- Every nonempty face subset gives a connected bridgeless graph, because each has at least 4 edges to its complement. Checked on all subsets of 2×4 and 4×2 arrays and 200 subsets of the 3×3 array.
- The forest-with-marks bijection holds with multiple root edges, isolated vertices, opposite arrows and arrows into other components. Checked class by class on 7 shapes.
- The cycle formula agrees with my own deletion-contraction code on 8 named shapes and 1500 random subsets of a 5×5 array. The shapes include ones with one hole, two holes, a hole containing an island, and squares touching at corners.
- The induction on the ratios r_i is valid. It uses positivity on every subset, and that is proved.
- In the telescoping, each cycle is charged once. Checked for all pairs of subsets on 2×4, 3×3 and 4×2 arrays. The smallest gap/bound ratio was 1.00015.
- Indices are right: the face array is (w−1)×(m−1), and there are m−2 perimeter cycles of length 2w. The cases w = 2, m = 1 and m = 2 are right.
- The finite gap is linear in m, so strictness survives the limit.

**proof.md**
- The packing identity (3) holds on all subsets for 900 random graph/point pairs. These cover q < 0, 0 < q < 1, q = 1, q > 1, x = 1 and y = 0.
- T(P_w □ P_m; x, y) was computed exactly at 98 points for w = 2..6, m = 1..7, including x = 1, y = 0, y = 1 and both sides of q = 1. No violation. Bound (1) is nearly attained for large x (ratio 1 + 5·10^−15), so it leaves no room for a hidden slip.
- Positivity is proved for all S: by Tutte coefficients when y > 0 and by bridgelessness when y = 0.
- The continuation from integer q to real y, and then to x = 1, is valid.
- The association argument for q > 1 and the constants in §6 are valid.

**The number**
- My own enclosures of r_1 to r_9 at (1,0) match the package. r_9 = 2.859326194195961…
- My own counts at 9×9, 9×10 and 10×10 match exactly. The resulting bound is 2.85809920491305….
- The bound uses only the r8 and r9 data of the earlier package, with the justification in §§5 and 8 of its proof.md. Those sections do prove what is used.

**Lean**
- I rebuilt it in a scratch copy and it passes. There is no `sorry`, `admit`, `native_decide` or added axiom. It depends on `propext`, `Classical.choice` and `Quot.sound` only.
- Formalized: for the finite signed sum over pairwise disjoint pieces with weights −a_p, a_p ≥ 0, **assumed positive on every subset**, the log gap for I, J is at least the sum of a_p over pieces inside I ∪ J contained in neither I nor J.
- Not formalized: graphs, the Tutte polynomial, the cycle formula, positivity, the strips, the limits, q ≥ 1, the number. RESULT.md states this scope accurately.

**Chang and Shrock, arXiv:1810.07357 (arXiv text)**
- (5.10) is printed as 2.830007782 < α_0(sq) < 2.862213752, as quoted. r_7 = 2.862213752331… does exceed the printed decimal, as RESULT.md says.
- Their upper bounds (4.41)–(4.42) are *inferred* from the observed decrease (4.40), not proved. They do prove the doubling inequalities (4.31)–(4.33).
- They state no formal conjecture. "The original square-strip conjecture" is therefore the wrong phrase.
- They also observe that the ratio R in (4.46) itself decreases with width. This package does not prove that.

## 3. Prior work that must be credited

I found no earlier proof of the all-width statement. That is weak evidence, since my search was short.

**(a) The packing lemma follows from Scott and Sokal** (arXiv:cond-mat/0309352, Prop. 2.8, Theorem 2.10, Corollary 2.27(d), eq. (2.78)). They trace the sign property to Groeneveld and the positivity criterion partly to Shearer. The derivation:
- Take pieces as particles, with a hard core between pieces that meet. Then Z(S) is their partition function at activity −a_p on the pieces inside S.
- Their theorem needs positivity for all activities between −a and 0. The lemma assumes it only for vertex subsets at −a. Equation (4) closes this: by induction on |S|, lowering the magnitudes a_p can only raise each ratio r_i(S), so positivity persists.
- Their (2.78) with indicator vectors then gives the log gap as a sum of nonnegative terms. The one-particle terms are exactly the a_p. This is the lemma and the Lean theorem.

The proof in the package is self-contained and shorter, but the statement is not new.

**(b) The cycle formula is the rooted form of a published identity.** Bondesan, Caracciolo and Sportiello (arXiv:1608.02916, eqs. (16)–(19)) equate spanning forests with an O(−2) loop–dimer gas on any graph, and credit the end of Caracciolo, Jacobsen, Saleur, Sokal and Sportiello (arXiv:cond-mat/0403271). At t = −1, w = 1 the dimer weight vanishes and an unused vertex has weight d−1. The result is
Σ_F (−1)^{components} = Σ over disjoint cycles (−2)^{cycles} ∏_{unused}(d−1).
I confirmed this unrooted form on 142 random graphs. The wired form should follow by setting the root's fermions to zero. I did not write out that derivation.

**(c) q > 1.** Positive association of the random-cluster measure is the Fortuin–Kasteleyn–Ginibre inequality. proof.md §6 reproves it without naming it.

**(d) The tree point (1,1).** Theorem 2 there is the Koteljanskii (Hadamard–Fischer) inequality for principal minors of the reduced Laplacian.

**(e) T(1,0) as a one-source count** is due to Greene and Zaslavsky.

What still appears new: identity (2)–(3) at general (x,y) with pieces of nonpositive weight for q < 1, and its use to settle all strip widths. Items (c)–(e) are cited from general knowledge, so check their bibliographic details.

## 4. Required fixes

### Fix 1. Credit

[The exact replacement texts are omitted here; all are in the published files. They added the section "What is known and what is new" to README.md, the credits in proof.md §§1, 3 and 6, the credit in the first paragraph of one-source.md, and the antecedents of the method in PRIOR_WORK.md.]

### Fix 2. Wording in RESULT.md

[A table of thirteen replacements is omitted; all are applied. They asked for definitions of the Tutte polynomial, the one-source count and the growth rates; for the conditions under which the inequalities for products are strict; for a plain statement that the upper endpoint of Chang and Shrock was inferred and not proved; for the requirements of `verify.sh`; for a statement that no human expert has reviewed the work; and for "the trend that Chang and Shrock observed" in place of "the original square-strip conjecture".]

### Fix 3. Wording in the other files

[A table of eight replacements in proof.md, CONJECTURES.md and PRIOR_WORK.md is omitted; all are applied.]

### Fix 4. Packaging

- [Four working files that should not be published are named here. They are not in this folder.]
- [An unfilled placeholder in another report, inside the copy of the earlier package that came with the draft. That copy is not published here, and the referee notes that it does not affect this result.]
- Without `lean` on the PATH, verify.sh runs the Python checks and then fails with "lean: not found". The RESULT.md replacement above documents the requirement.

I found no guessed pronouns for people in the files I read.

## 5. Optional addition

The same method proves Chang and Shrock's printed upper endpoint for all acyclic orientations, 3.493927960 in (5.7). The bare ratio does not: r_7 = 3.49392796085… is just above it. Inequality (12) at (2,0) with n = 7 gives α < 3.4939245807. I computed this exactly with my own code (extra.py).

## 6. Not checked

- The journal version of Chang and Shrock, and their lower bound 2.830007782.
- Regeneration of the earlier package's data files, and its 38 tiling certificates.
- The citation-service, Zenodo, Left to Solve, Is It Solved and other site searches in PRIOR_WORK.md.
- The plane-patch criterion in proof.md §7: read, not tested numerically.
- A written derivation of the rooted cycle formula from the published unrooted identity.
- Groeneveld, Shearer, Greene–Zaslavsky, Koteljanskii and Fortuin–Kasteleyn–Ginibre in the original.
- Coefficient bounds in (5) were tested in floating point (tolerance 10^−9), not exactly.
- The Lean kernel and Mathlib were trusted.

## 7. Referee code

All in this folder: `cycles_check.py`, `grids.py`, `packing_check.py`, `rates.py`, `extra.py`, with logs. None of it uses the author's code or data.
