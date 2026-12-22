# Audit: hexagonal density for 0.4532 <= r <= 0.4917

Auditor: Claude Opus (AI), 22 December 2026. Author files were not edited.

## Verdict: SOUND WITH FIXES

I found no mathematical error and no checker bug. The fixes concern credit, scope wording and disclosure. This is one AI auditing another's work, not peer review.

| Claim | Verdict |
|---|---|
| 1. delta(r) = pi/sqrt(12) for every real r in [0.4532, 0.4917] | SOUND |
| 2. It settles the conjecture in Fernique's Figure 13 caption | SOUND. Same interval, same definition of density |
| 3. With Corollary 2, equality on [0.4445, 0.5145] | SOUND, relying on Fernique's own computation, which I did not rerun |
| 4. Every doubly periodic packing using both radii is strictly less dense | SOUND |
| 5. The supremum is also attained with both sizes present (one replaced disc) | SOUND (trivial) |
| 6. The replay is independent of the search | SOUND WITH FIXES. The arithmetic is separate; the formulas and author are shared (fix 3) |
| 7. Not settled by earlier work | No contradiction found; coverage incomplete |
| 8. Description of Fernique's paper | SOUND WITH FIXES. Quotations accurate, one relevant sentence omitted (fix 2) |
| 9. Component conjecture [a1, a2] in CONJECTURES.md | Labelled as unproved, correctly. One explanation is incomplete (fix 5) |

## 1. Proof, step by step

**Reduction to periodic saturated packings.** Correct. Cutting a square costs O(L) area. Adding small discs terminates, and saturation gives s < r strictly.

**Cells and ties.** Correct. I rederived the ray endpoint, including the case t+b <= 0, and the finiteness of arcs. The exposure inequality needs only s < r <= p_i. It makes the tied centres a strictly convex polygon, so three tied centres cannot be collinear, and the normal-cone argument gives the cell order around a multiple tie. Two sites may share more than one arc. This does no harm, because the pairing is by arc and not by pair of sites.

**The three identities.** Correct.
- Angles: neighbour directions stay within pi/2 of the radial direction, so each jump is the polygon angle and not that angle minus 2 pi.
- Edges: signed distances sum to y+ - y- >= 0. On fan diagonals they cancel.
- Areas: the Green's theorem argument is valid with support centres outside their triangles.

**Local to global.** Correct. Inequality (2) says E >= vertex potentials + edge potentials. Both sums are nonnegative, and sum E = d V - disc area. The edge switch depends only on the gap and the two radii, so both triangles on an edge agree on it.

**Vertex sums.** Correct. The parity and adjacency rules are right. For n >= 11 the margin is 0.1291 against 0.1277 at n = 11 and then grows. The capped-slope argument is valid.

**Corona (2,2,1).** Correct. The neighbours must run small, small, large, large, large. So both edges bounding the all-small wedge are the small-small edges of the two mixed wedges. The cosine bound, concavity step and final sum all check.

**Formula (3), bound (4), derivatives.** Correct. (3) was confirmed symbolically (residual 0) and the four derivative formulas at a rational test point (residual 0).

**Near-tight argument.** Correct. The boxes are widened down to gap zero, no edge potential is active, and the path is a straight segment in gap space at fixed r. Dropping the support property along the path is legitimate, since the derivative inequality is proved for all triangles in the box.

**Exclusions.** Correct. Each uses only a necessary condition: gap <= 2r, or (3) against (4) with max gap/2 <= s <= r.

**Coverage.** Complete. Four triangle types; gaps in [0,1], and 2r < 1; eleven closed slabs that abut with no gap. At a shared endpoint either table row works.

**Strictness.** Correct. Every small corner of a mixed triangle carries 10^-6 surplus, and a packing with both sizes has such a triangle.

## 2. The checker

I read all of check.cpp and found nothing that lets a certificate prove a false statement.

- Rounding is outward in every operation, including division of negative numerators.
- Magnitudes are capped at 2^60, so products fit in 128 bits and sums in 64.
- Square roots are corrected by exact integer comparison. The double is only a seed.
- The arctangent remainder is at most 2^-45/45, against padding of 2^-42. The branch for t > 1/2 stays in the series domain.
- The tree parser starts from the full root box, visits both children, and rejects missing or extra symbols.
- The certificate supplies only slab ends, seven table parameters and trees. Every property of the parameters used in the proof is tested. The fixed slopes, caps, thresholds and weights are in the source and match proof.md.
- Inactive edges contribute zero, straddling edges contribute max(value, 0), and thresholds are compared on the safe side.

The identity E0 = 0 for uniform triangles is used in the proof and not tested by the program. It is exact for d = pi/sqrt(12).

## 3. My own checks

| Check | Result | Files |
|---|---|---|
| **Separate rigorous proof of (2)**: own branch and bound, outward-rounded doubles, half-angle formula, no certificate | All 11 slabs and 4 types verified in 8 s | indep_bb.cpp, .log |
| Five changes to that prover | Four refused. Lowering d by 0.002 passes (2), as expected: tight values cancel there, so the value of d enters through E0 | indep_bb_mut.log |
| **Vertex sums** with mpmath intervals and mean-value forms, 60 pieces per slab | All pass. Smallest ratio to requirement 1.00079, at (1,2,2); 1.00018 at (2,2,1) | vertex.py, .log |
| Random attack plus local descent on (2) | 35.6 million feasible triangles, no violation. Smallest slack divided by total gap 0.0138 | attack.cpp, .log |
| End-to-end on random saturated periodic packings, support centres solved directly | 650 packings, 34,304 triangles. Identities hold to 1e-13; no negative local slack, vertex sum or paired edge | packing*.cpp, packing*.log |
| Known lower bounds: six flows recoded from Fernique's worksheet | Largest density on the interval 0.90038, below d = 0.90690. No conflict | vertex.log, flow9cba.log |

The small vertex margins are by design: the parameters were rounded up from the exact requirement at each slab. They are rigorous, but they explain why the method stops near the interval ends.

My first version of the vertex check failed because plain interval evaluation was too loose. The mean-value form fixed that. My first coding of one flow took the wrong square-root branch and gave overlapping discs with density above 1; flow9cba.log shows the valid branch, 0.8757 at most.

## 4. Replay and mutations

- Main replay: PASS slabs 11 nodes 4889820 d 31663 v 2397014 x 16255. The SHA-256 digest matches README.md.
- The undefined-behaviour build passes. The author's mutation suite passes.
- Regenerating the certificate reproduces it byte for byte.
- Eight structural corruptions: all refused.
- 60 random subtree prunings: 56 refused. Four were accepted, each a small subtree whose parent box really does pass as one leaf, so acceptance is correct.
- Twelve edits to the checker's mathematics: eleven refused. The twelfth restricts s to r/2, which weakens the test, so passing is expected.
- Pointing the checker at [0.4340, 0.4370] and [0.5170, 0.5190], where the statement is false, with 60 random parameter sets each: all refused before any tree is read. This is a modest test, since the refusals come from the vertex conditions.

Logs: replay.log, replay_ubsan.log, their_mutate.log, my_mutations.log, false_region.log.

## 5. Fernique's paper

I read v3. Corollary 2 lists the two neighbouring intervals as stated. The Figure 13 caption covers r in [0.4532, 0.4917] and conjectures that the lower bound is tight. The case was open there. The author's survey (arXiv:2305.12919) still speaks of four intervals.

The same caption says that better parameters do not leave "any hope" of reaching the hexagonal value on the whole interval with the paper's method. README.md omits this. A reader who knows the paper will ask how the new proof gets past it. The answer is that the potentials have a different form: separate slopes for increasing and decreasing angles, and a side-length term.

## 6. Required fixes

**Fix 1, README.md, scope.** Fernique's paper has other gaps.
Replace: "This covers 0.45321 and 0.4533 and resolves the entire gap."
With: "This closes the gap between the first two intervals of Fernique's Corollary 2. The paper's other gaps are not addressed."

**Fix 2, README.md, "Statement settled".** After the sentence "The interval in that caption is [0.4532, 0.4917]." add:
"The caption also says that tuning the parameters of the original method leaves no hope of reaching δ₁ on the whole interval. The proof here changes the form of the potentials: increasing and decreasing angles get different slopes, and mixed triangles get a term in the length of their small-small side."

**Fix 3, README.md, "Proof and trust level".**
Replace: "The finite proof is a subdivision certificate checked by a standalone C++ program written separately from the floating search."
With: "The finite proof is a subdivision certificate checked by a standalone C++ program. The checker shares no code with the floating search, but the same AI run wrote both from the same formulas."
Replace: "There is no Lean proof or external referee verification."
With: "There is no Lean proof and no human referee has checked it. A separate AI audit (audit-opus/AUDIT.md) re-proved the local inequality and the vertex sums with its own code and found no error."

**Fix 4, proof.md, credit.** The triangulation is due to Fejes Tóth and Molnár, and capped vertex potentials are already in Fernique's ancillary program (PRIOR.md says so; proof.md does not).
Replace: "including the signed support distances in the [ancillary program](https://arxiv.org/src/2107.14079v2/anc)."
With: "including the capped vertex potentials and signed support distances in the [ancillary program](https://arxiv.org/src/2107.14079v2/anc). The triangulation in Section 1 is that of L. Fejes Tóth and J. Molnár, Unterdeckung und Überdeckung der Ebene durch Kreise, Math. Nachr. 18 (1958), 235–243. Its properties are proved again here to cover multiple ties."

**Fix 5, CONJECTURES.md, explanation.** The published worksheet links the peak near 0.48 to a ring of discs around a large disc. That obstruction vanishes because large corners get zero potential, not because of side lengths.
Replace: "The main reason to consider the conjecture is that even the interior peaks in the earlier upper bounds disappear when shared edge lengths enter the vertex estimates."
With: "The main reason to consider the conjecture is that the interior peaks in the earlier upper bounds disappear once large corners carry no potential and shared edge lengths enter the estimates at small discs."

**Fix 6, README.md and proof.md, disclosure.** Neither says plainly that the work is AI-generated. Add under each title:
"This proof, its search and its checker were produced by an AI system."

**Optional, proof.md Section 5.** After "It does not use the parameter generator, floating-point tree builder or any external table." add:
"The fixed slopes, caps, thresholds and weights of Section 2 are constants in the checker. The identity E₀ = 0 for uniform triangles is used in the proof and is not tested by the program."

## 7. What I could not check

- Fernique's Corollary 2 computation, which claim 3 needs.
- The Zhang–Cui proof. The present proof does not use it.
- Full priority. I read the Semantic Scholar citation list (seven items) and ran one web search. Neither showed an earlier solution. Private or very recent work could be missed.
- The journal version. I compared against arXiv v3 only.
- Ties of four or more discs by computer. All my random packings were generic, so that part rests on my reading of the argument.
- A second compiler or machine. Everything ran with GCC 13 on one ARM machine. A run with address checking was stopped unfinished after about 14 minutes with no error.
- Formal verification.

## 8. Rerunning

indep_bb.cpp needs `g++ -O2 -std=c++20 -frounding-math -ffp-contract=off`. vertex.py needs mpmath and sympy and must run from this directory. attack takes samples per case and a seed (1000000 1). packing takes a count and a seed (400 77 and 150 5), and packing_dense used 100 3. my_mutations.py takes a scratch directory holding check.cpp, a compiled check and certificate.txt.
