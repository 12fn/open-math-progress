# Referee report: strict upper bounds for the one-source growth constant

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Date: 22 December 2026. Referee: a Claude model, working from the files, the two arXiv PDFs and separately written code. This is an AI referee report, not human peer review.

## Verdict: SOUND WITH FIXES

The mathematics holds. I found no error in a theorem, a table inequality or a certified interval. The write-up has two false statements (F1 and F2 below), does not say clearly enough how much was already public, and contains internal language. These need fixing before release.

**Wrong as written**

1. The verdict line says every conjectured coloring-expression upper bound in the two papers is proved. Only those on alpha_0 are. The same papers conjecture analogous bounds on alpha (A 5.4, 5.28, 6.18, 6.28, 6.30, 6.32; B 4.11) and beta (A 6.4, 6.34-6.40). This work does not touch them.
2. "All 36 transfer certificates" should be 38: 19 distinct graphs, two each.

Here A is arXiv:1810.11322 and B is arXiv:1810.07357.

## Per-claim table

| Claim | Finding | How I tested it |
|---|---|---|
| alpha_0 here is the papers' quantity; limit exists, order and boundary irrelevant | Holds | Read the definitions in A and B; rederived the superadditive and subadditive arguments |
| Face-product bound, exponents nu_p | Holds | Rederived; recomputed all 22 right sides |
| Strictness survives the limit | Holds | A positive density of disjoint stars each loses a fixed factor below 1 |
| (5.29), 7147^(1/12) < 7245^(1/12) | Holds | Own enumeration on the true lattice: exactly 7147 allowed tuples, 6973 realised |
| (6.29), 6^(2/3)(1-6^-6)^(1/39) | Holds | Own count: 6^6-1 = 46655 allowed, 45198 realised. Also follows from the triangular bound and the insertion identity |
| (6.31), sqrt(14)(1-14^-4)^(1/26) | Holds | Own count: 14^4-1 = 38415 allowed, 37166 realised |
| (6.33), sqrt(14) < 2*7^(1/3) | Holds | 14^3 = 2744 < 3136 = 2^6*7^2 |
| The 11 tilings are the right ones | Holds | Grew each from its vertex word alone and matched it to the atlas; all 11 agree |
| Upper (free) and lower (rooted) strip arguments | Hold | Rederived; explicit finite coverage and stacking checks on every template |
| 38 strip certificates | Hold: all 38 growth rates reproduced, each on the right side of its bound and within about 1e-6 | Own edge-by-edge transfer code, sharing no code with the author's |
| Insertion identity: alpha_0(dual of 3,12,12)^3 = 9 alpha_0(3^6) | Holds | Rederived; checked on three finite patches |
| Higher average degree gives higher alpha_0, within each family | Holds | Every pair separated by the intervals; tightest dual gap 2.172372 < 2.177323 |
| Baxter value 3.77091969752 | Consistent | Inside the triangular interval. The caveat about Baxter's eigenvalue assumption is right and should stay |
| Threshold tables against A and B | Match | Equation numbers, right sides, Tables XXV-XXVII, inferred intervals, page links |
| "Endpoints proved here" column | Correct | Recomputed for all seven planar rows |
| Conjectured ratio trend, widths 2 to 10 | Data reproduce | Own code agrees with all nine listed ratios. The conjecture is labelled as unproved |
| Lean | Partial, as the note says | See below |

## What was tested mechanically

* **verify.sh on a scratch copy** passed in full in 3 min 18 s: geometry, local, 38 certificates, ratios, report, the author's 16 mutations, Lean.
* **My mutations of the author's checker**: all 59 mathematical ones were rejected. They include removing the top or bottom site from 12 strips, overstating the width, deleting upper-strip edges, moving or over-joining the root, presenting one lattice's strip as another's, swapping or altering atlas entries, zero weights, duplicate rows and a bound lowered by 1e-6.
* **My mutations of README.md**: four altered numbers outside the interval table were all accepted by `report.py`. It checks only that table. This is how "36" survived; see F8.
* **Finite pieces**: brute force agrees with my transfer code on 9 lattices, with three different roots each. Super- and submultiplicativity hold on 16 graphs.

One false alarm, for the record: my first run gave 2.068583 for the (4,6,12) upper strip against the claimed 2.052955. The fault was mine, a 64-entry buffer overflowed by that strip's 66 sites. With the buffer fixed my code gives 2.0529548427, in agreement.

## What Lean covers

* `upper` and `lower`: growth inequalities for iterating an abstract nonnegative finite matrix.
* `small`: the numbers 536, 7147 < 7245, 6, 14, 6^6-1, 14^4-1, 14^3 < 2^6*7^2.

Lean does **not** cover the graphs, the tilings, the face-record injection, the strip certificates or any limit. No theorem about alpha_0 is formalized. The axioms are propext, Classical.choice and Quot.sound.

## What is new

* **Already public.** The 12fn `tilings.md` page proves the strict product bound for periodic tilings. It does not name duals, but its hypotheses cover them. That settles every row marked P, which is all the unrefined thresholds. The square bound and the transfer idea are also from that project.
* **New relative to that page and to the published work I saw.** The four refined thresholds (5.29), (6.29), (6.31), (6.33), each by a short local count; certified two-sided intervals for all 22 table rows; and the strict degree ordering that follows from them.
* **Size of the step.** Modest. The four refinements take about a page. The intervals are the larger contribution.

## Required fixes

**F1. README.md line 3.** Replace the first two sentences with:

> **Verdict — every coloring-expression upper bound on $\alpha_0$ conjectured in the two arXiv papers cited below holds strictly, including the four refined ones.** The papers' analogous conjectures for all acyclic orientations ($\alpha$) and for totally cyclic orientations ($\beta$) are not addressed. The proof is written out on paper, with exact integer computations and a partial Lean check.

**F2. README.md line 105.** Replace "checks all 36 transfer certificates" with "checks all 38 transfer certificates (19 distinct graphs, one upper and one lower strip each; the 22 table rows repeat three graphs)".

**F3. README.md, new paragraph after line 5.**

> **What is new.** The strict face-product bound for periodic tilings was already public on the [12fn tilings page](https://github.com/12fn/open-math-progress/blob/main/research/acyclic-orientations-square-lattice/tilings.md). That page does not name dual lattices, but its hypotheses include them, so it settles every threshold marked P below. This note adds the four sharper thresholds A (5.29), (6.29), (6.31) and (6.33), certified two-sided intervals for all eleven Archimedean lattices and their duals, and the strict ordering by average degree that these intervals imply. The square-lattice bound and the transfer method build on the same public project.

**F4. Internal language.** An outside reader cannot know what was "supplied" or who the "scout" is.

* README.md line 9: delete "The supplied descriptive title differs from the actual titles."
* README.md line 17: replace "The local R bounds in proof §4 are credited to the supplied unrefereed scout calculation. They have been rederived and checked here." with "The local R bounds in proof §4 first appeared in an earlier unpublished AI-generated note from this project. They are rederived and checked here."
* proof.md line 19: replace "The small exceptional blocks are from the supplied scout audit." with "The small exceptional blocks come from an earlier unpublished AI-generated note from this project and are proved in full below."
* PRIOR_WORK.md line 3: replace "The supplied audit itself already gives the small-block solutions. The intended added value here is" with "An earlier unpublished note from this project already sketched the small-block solutions. The added value here is".
* PRIOR_WORK.md line 9: delete "The supplied square-octagon project also reports $435^{1/8}$ with Lean coverage. I have not independently established the publication status of that copy." Replace "The four local refinements are from section 4 of the supplied NOVELTY audit, credited separately from the public material." with "The four local refinements come from an earlier unpublished note from this project, not from the public pages."
* PRIOR_WORK.md line 17: replace "The scout also identified" with "An earlier search also found".

**F5. README.md line 74.** The bracket is undefined. Replace the second sentence with:

> The displayed improvement uses $\alpha_0(\Lambda)^3=9\,\alpha_0(3^6)$, where $\Lambda$ is the dual of $(3,12,12)$. This graph is the triangular lattice with one new vertex joined to the corners of every triangle, and each insertion multiplies the finite count by three.

**F6. README.md line 99.** "Independent" overstates it. Replace "The independent checker uses" with "The checker was written separately from the search code by the same AI system. It uses". Replace the last sentence with:

> This work was produced by an AI system. A second AI model refereed it and recomputed the certificates with its own code. No human expert has reviewed it, and there is no end-to-end formalization.

**F7. Release package.** Leave out `.sweep-prompt.txt`, `NOTES.md`, `ESCALATION.md`, `scout/`, `refs/` and `__pycache__/`. `scout/NOVELTY.md` contains a local path and notes on unrelated projects. PRIOR_WORK.md line 14 mentions the survey script and log, so if `refs/` is left out, also delete "The accompanying log records query status." and change "The read-only survey script uses" to "The survey used".

**F8. README.md line 107.** Replace with:

> * `python3 report.py` checks the interval table above against the certified bounds and rejects a modified endpoint. It does not check the threshold tables or the prose.

## Optional

* The triangular entry 3.770920 in the "A central value" column is the rounded Baxter value, not an averaged strip estimate. A footnote would help.
* In proof §4 the conflict count of 13 is valid but generous. On the actual lattices it is 7 and 9 including the cluster itself, so the exponents 1/39 and 1/26 can be improved to 1/21 and 1/18.
* PRIOR_WORK.md credits "the Shrock-Tsai line of work" without a reference. Add one.

I found no guessed pronouns for real people, no local paths in the files meant for release, and no copied passages beyond one short marked quotation.

## What I did not check

* The journal versions of A and B. I used the arXiv PDFs only.
* Whether Baxter's evaluation can be made rigorous. The results do not depend on it.
* The full prior-work search. I read the public tilings page, looked through the public research listing and confirmed the DOIs. I did not repeat the citation, Zenodo, Left to Solve or OEIS searches, so priority rests on the author's search.
* The mathematical content of the other works credited in PRIOR_WORK.md.
* My strip recomputation is floating point. It confirms the values; the rigorous step is the author's exact integer check, which I read and reran.
* Regenerating the certificates with the search programs. The checker does not rely on them.
* The square lattice with both diagonals, which the author also leaves out.

## Files

`src/` holds my code. Logs: `verify-rerun.log`, `strips.log`, `fixed-tmTU.log`, `duals.log`, `dtmTL.log`, `dtmTU.log`, `mutants.log`, `mytile.log`, `small.log`, `table.log`, `ratios.log`. In `strips.log` the tmTU line is the false alarm described above and is superseded by `fixed-tmTU.log`.
