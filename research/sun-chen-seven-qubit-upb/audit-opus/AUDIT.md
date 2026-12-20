# Referee audit: upb-seven-qubit (Opus, 2026-12-20)

**Verdict: SOUND WITH GAPS.** I rebuilt everything independently and every mathematical claim I tested holds exactly. The gaps are about framing and sources, not the mathematics. The headline result ("one realization reads every cut one-way") is real. But the "strong nonlocality" question it is presented as answering has an easy negative answer for **every** faithful realization, under the standard definition, by a dimension count. RESULT.md hedges that fact instead of stating it.

## What I checked (independent code: `audit_a.py`, `triv_reduce.py`)

I retyped the 11x7 array from proof.md, so I did not import the authors' parser. The only things I took from their files are the integer axes in `certificate.json` and `obstruction.json`. I used no search code from the folder.

| Check | Method | Result |
|---|---|---|
| Pair structure | every row pair has exactly one column with opposite symbols | PASS (both assignments) |
| Faithfulness | in each column, distinct symbols give rays that are neither parallel nor perpendicular (exact integer determinants and dot products) | PASS (both) |
| Orthogonality | exact integer inner products, both factorwise and as explicit 128-dim integer tensors | PASS (both) |
| Unextendibility (Bennett) | exhaustive: at each site a product factor kills at most one ray class. I enumerated every choice of one class (or none) per site. The maximum number of rows covered is 10 < 11, so no partition of the 11 states into 7 locally non-spanning groups exists. | PASS (both) |
| One-way protocol, all 35 four-site senders | exact weighted diagonal dominance d_i > 0 and G_ij B_ij = 0. I then **built the actual POVM** (Y with Y^T Y = G, isometry V, effects V^T\|ω⟩⟨ω\|V plus I−P). I checked that the effects are PSD and sum to the identity, that each outcome has at most 2 active labels, and that the active labels have orthogonal receiver states. | PASS on all 35 |
| 5- and 6-site senders | paper argument (refine a 4-site protocol, then measure the separating site if the sender holds it) | correct |
| 18-message count on 1234→567 | nonorthogonality graph has 18 edges and is triangle-free | PASS |
| Reverse direction, assignment 1 | **my own exact rational test** of necessary condition (1), a_r ∈ Σ_T L_T, on all 63 smaller-sender cuts and every anchor r | refuted on 63/63 cuts (in fact for every anchor). All `direction.json` anchors are among them. |
| Control for the reverse test | the same exact test on the 35 four-site senders, where protocols exist | 0 refutations, so the test is not vacuous |
| Obstruction (second assignment) | inequality (3) for both senders on 1234\|567, with the receiver conditions B_ad, B_bc ≠ 0. The normalized 4\|A_ij\|^2 > A_ii A_jj also holds on every cycle edge. | PASS; violation is strict |
| §6, all realizations | 3000 random **complex** faithful realizations: the 8 listed rows on 2346 always have rank 8. Labels 1–4 are pairwise opposite somewhere on 157. | PASS |

I re-derived the necessary condition (1) and inequality (3) by hand, and both are correct. (1) holds because E_t a_j = 0 for inactive j, so E_t a_r lies in L_{T_t}, which is contained in L_T. (3) follows from the triangle inequality plus Cauchy–Schwarz on E_t^{1/2}, together with 2(p_a+p_d)(p_b+p_c) ≤ (p_a+p_d)^2+(p_b+p_c)^2. The Gram/isometry construction in §2 is correct. The authors' `check.py` also passes.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md "Question and scope", "Arbitrary faithful rays" row; proof.md §6 last paragraph | **MEDIUM (framing)** | The standard definition is from Halder, Banik, Agrawal and Bandyopadhyay, PRL 122, 040403 (2019), and Shi et al. extend it to the multipartite setting. Under it, a set is *strongly nonlocal* iff it is *locally irreducible* in every bipartition. Locally irreducible means every orthogonality-preserving local measurement is trivial, with all effects ∝ I. Under that definition the nontrivial OP measurement {P, I−P} of §6 **already refutes strong nonlocality for every faithful realization** (cut 2346\|157). That is strictly stronger than the existential headline. RESULT.md instead hedges ("if a possible eliminating branch suffices…"), but that is exactly what the definition requires. The authors should state the universal negative answer plainly and demote the one-way-LOCC theorem to what it is: a stronger LOCC statement, not the answer to the strong-nonlocality question. |
| 2 | Same | **MEDIUM (significance)** | The negative answer to the strong-nonlocality question is near-trivial. On a 3\|4 cut the 4-qubit side is 16-dimensional and holds only 11 states. If some restriction a_r lies outside the span of the other ten, projecting onto its orthogonal component is a nontrivial OP measurement. This happens on 35/35 cuts for assignment 1, and on 7000/7000 (3\|4) and 4200/4200 (2\|5) cuts over 200 random complex faithful realizations (`triv_reduce.py`). The write-up should acknowledge this. The genuine content is the simultaneous one-way protocols, the exact larger→smaller direction, the message count and the ray-dependence example. |
| 3 | RESULT.md "Two versus five" row; proof.md §3 end | LOW–MEDIUM (unverified source) | The claim "contradicts Theorem 3 of the preprint" depends on what Theorem 3 says and how Appendix B argues. I had no network access and could not read arXiv:2102.11553. If Theorem 3 asserts local irreducibility on 2\|5 cuts, issue 2 refutes it far more cheaply than the protocol does. Either way, check the theorem's exact statement before asserting a contradiction in public, and check whether a published version changed it. Per the publication policy, email the authors before any paper. |
| 4 | proof.md §1 transcription | LOW | I could not compare the retyped array with Eq. (3) of the paper offline. It is internally consistent: every row pair has exactly one opposite column, as an orthogonal UOM requires. Transcription remains a human check. |
| 5 | Task-level note on "unextendibility on every partition" | INFO | The set is unextendible only for the 7 separate parties, which is all that is claimed. Across any bipartition it is trivially extendible: on C^8⊗C^16, choose x orthogonal to 7 restrictions and y orthogonal to the other 4. Do not describe it as a strongly unextendible UPB. |
| 6 | proof.md §4 "Generic version" | LOW | The generic smaller-sender exclusion is a paper proof (nonzero polynomial ⇒ dense open, full measure). The argument is fine. Only the first assignment is certified exactly, and RESULT.md scopes it that way correctly. |
| 7 | proof.md §5 | INFO | The second assignment rules out both one-way directions, and the authors correctly say nothing about two-way LOCC. |

## Bottom line

The mathematics is correct and reproducible, and I found no fake passes. The positive protocol works as a real POVM, and the reverse-direction refutation survives a control test. Fix the framing before this goes anywhere. Under the standard definition, strong nonlocality fails for **every** realization by a two-line dimension argument (already in §6). The new and nontrivial part is the sharp one-way LOCC direction structure, not the strong-nonlocality answer.

## Re-running

Run the scripts from this `audit-opus/` folder with Python 3.12 plus numpy, scipy and networkx. The venv used here was deleted after the audit, so recreate one in this folder first: `python3 -m venv venv && ./venv/bin/pip install numpy scipy networkx`. The pass/fail claims use exact integer or Fraction arithmetic; numpy is used only for the POVM simulation and the random-realization tests.
