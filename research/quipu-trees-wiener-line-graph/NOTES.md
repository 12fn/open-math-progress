# Research log (UTC on workspace clock)

## 2026-12-20 04:27

Read the linked MATCH 76 (2016) paper in full before using the scout lead. The target is in §4 on p. 741 and §3 allows multiple cords. The shortlist links the journal PDF, not an arXiv identifier. Only the shortlist and audit summaries, plus a rejected list, are in scout. No runnable probes there. Verified the memory scope is available. No search needed so far.

Derived the weighted identity from counting missing edge incidences at the two ends of a route. On the spine the difference of the two vertex masses is binom(d-1,2) minus an endpoint correction. The quadratic cord terms suggest taking k exceptional cords and k(k-3)/2+1 ordinary cords, giving an odd coefficient B=k(k-1)+1. Need audit, prove positivity, implement independent checks and try Lean.

## 2026-12-20 04:42

Read Newton's deposited PDF (§§2,4–5,7, especially the weighted identity). Re-derived the formula by rooting toward each target, which also gives a simple independent proof of the obstruction by assigning vertices to descendant leaves. For strict quipus, with R = k(k-1)+1, m=(R+1)/2 movable cords, the defect has leading term -m H²/2, and first two site transmissions differ by R-2. This suffices for all k≥8. A further observation for arbitrary reduced trees with at least 8 leaves is to stretch all internal edges by R², absorb the linear coefficients by translating leaf lengths, and vary two large equal lengths until just on the negative side of the leading form. Four pairs of equal translated lengths give four squares, even with different parents. This should make R<2ℓ sufficient.

Lean progress in lean/ with the supplied toolchain and external prebuilt Mathlib (read only). MetricTree, Weights and the first part of Cords compile. Verified the local tree property for coordinates, exact shortest paths for both graphs, and the doubled weighted identity. Had to make absolute values explicit maxima for omega and keep all sums over finite sets to avoid dependent-type transport. Still need link to cord polynomial, arithmetic, end-to-end compilation, paper and certificates.

## 04:47 UTC

Lean now checks Quipu.prescribed with only propext, Classical.choice and Quot.sound, plus shortest paths for the tree and its quadratic line graph. Used integer transfer x=(c-a²)m with H=2Rh to avoid a modular-inverse lemma. The doubled energy sum is explicitly paired by ordering the spine indices. The shape in Lean uses the third site for the exceptional vertex. Planned additional formal representation lemmas, direct finite BFS and a separate cut checker on example certificates.

## 04:49 UTC

General extension improved to all leaf counts. To handle ℓ≥6, make just one translated length dominant. Five remaining equal translated lengths can absorb any required integer K by zero-sum deviations of squared norm 2K. Apply Legendre to 8K-5 and invert a 4 by 4 Hadamard matrix with first coordinate 1. For ℓ=4,5 and R≥3 there are just four reduced shapes. First equalities in a small exploratory loop did not always have positive transformed Pell coordinates. Chose larger first arms to simplify the growth argument. Found seeds with both transformed coordinates positive, pending independent verification. For R=1,2 direct signs are negative. Overall candidate classification for trees with a branch vertex is 3≤R<2ℓ. This extension will be a paper proof with separately checked finite inputs.

## 04:51 UTC

The first generator version incorrectly included both fixed ends in a movable-site coefficient. The BFS checker rejected that output. Corrected the coefficient by restricting the summation to internal sites. All 7 corrected certificates pass literal C++ all-source BFS and the separate Python cut computation. The four small certificates include the entire Pell data checked by differences. Each checker rejected 37 corruptions including arm transfers preserving order. No finite example enters the quipu proof.

## 04:58 UTC

Rebuilt every Lean module from local source using lean/check.sh. Added an explicit acyclicity proof and a bijection to literal intersecting pairs of tree edges. The audit passed for the main theorem and all encoding and distance lemmas. Drafted proof.md including the general classification and sharp branch count. Confirmed the exact original Conjecture 1.5 in the AJC PDF. Rechecked OpenAlex reverse citations successfully, downloaded and read the relevant statements of He, Schubr, Newton and the earlier papers, and ran searches of arXiv, DataCite, OEIS, MO and public AI-math resources. No previous resolution found yet. Some sites reject requests or return only partial indices. Continue with final audits and documentation.

## 05:01 UTC

Added the mutation that changes a seed by moving a leaf and recomputes the original-tree index, plus independent recovery of all small-case base constants from differences. The full offline replay under checks/scope passed including 38 rejected mutations per checker, regeneration, clean Lean build and eight axiom reports. Repeated live bibliography and index lookups. PRIOR.md lists what was checked and the access limitations. Wrote RESULT.md, the Lean faithfulness guide, CONJECTURES.md and ESCALATION.md. No mathematical gap found for item 3.

## 05:02 UTC

Matched the two printed small-case tables and all seven numerical witness rows back to the checked files. Checked local documentation links. Retained verification.txt, source URLs and hashes, and removed intermediate binaries, duplicate replay files and third-party paper copies. Final verdict DONE for the requested statement. No priority claim.
