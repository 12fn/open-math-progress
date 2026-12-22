SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here.*

Referee report on "Twenty more crosscap numbers from certified cusp heights", 22 December 2026. The referee is an AI agent (Claude), not a human peer reviewer. No author file was changed. Code and numbers are in `src/`.

**Summary.** I found no mathematical error. The crosscap number of 12n_113 is 3 and that of the nineteen other knots is 4. My own code reproduces the integer bound in all 7,847 rows. The required fixes concern the release contents, credit, wording, and a conjecture file that leaves out important context.

## Claim by claim

H is the cusp torus area divided by the meridian length, for an embedded horocusp. b1 is the first Betti number.

| # | Claim | Finding | How checked |
|---|---|---|---|
| 1 | H <= 6(b1 - 1) for every connected spanning surface | Correct | Re-derived, see below |
| 2 | Integer bound b1 >= 2 + floor(L/6000000) | Correct, including when L is a multiple of 6000000 | By hand |
| 3 | C(12n_113) = 3, and C = 4 for nineteen knots | Correct | Lower bounds with my own interval code. Upper bounds rebuilt from the raw data |
| 4 | C(K) is defined as in KnotInfo | Correct. KnotInfo minimises g over nonorientable surfaces #gP2 bounded by K, and there b1 = g | KnotInfo page read |
| 5 | 572 of 573 ranges improve, 22 close | Correct. The exception is 12n_556, H = 10.99623, already [3,5] | All 573 recomputed. All table cells agree |
| 6 | No contradiction with 2,397 known values, 528 equalities | Correct | All recomputed, also against twice the orientable genus |
| 7 | 13-crossing alternating test: 4,877 knots, 336 equalities, no contradiction | Correct | All heights and all state minima recomputed |
| 8 | Kindred's file has a wrong value for 13_0 | Agreed. It is the torus knot T(2,13), which bounds a Mobius band, so C = 1. The file says 2 | DT code matched, state found |
| 9 | Kindred's 13-crossing labels skip 4201 to 4400 | Correct, 200 labels | Own DT matching |
| 10 | Upper endpoints were already published | Correct. Burton and Ozlen's files give 3 for 12n_113, and 4 for the other nineteen | Both CSV files read |
| 11 | Lean | Builds with the stated axioms. Covers a small part, see below | Rerun |
| 12 | The three equal-height pairs are a notable pattern | Misleading as written, see F4 | Own data |

## The inequality

I tried to break each step.

* **Surfaces that are not essential.** The proof takes, among all connected surfaces mapped into the exterior with odd total longitude coefficient, one with the largest Euler characteristic. Compressing along a loop, one-sided or two-sided, or along a boundary arc raises the Euler characteristic, and one connected piece keeps odd total. So the maximiser has no such compression. The original surface need not be essential, minimal or nonorientable.
* **Small surfaces.** Disks, annuli, Mobius bands and closed surfaces have even total, because the peripheral subgroup is malnormal and contains the square roots of its nonzero elements. Hence chi < 0 always, and b1 = 1 cannot occur.
* **Length bound.** Agol's Theorem 5.1 is stated for singular essential maps. I re-derived it for nonorientable surfaces. The arc condition gives an ideal triangulation with pleated image. Horoballs in the surface map into disjoint horoballs in space, so they are disjoint. The packing bound then gives total boundary length at most 6|chi|.
* **Slope against meridian.** Some boundary curve has odd longitude coefficient b. Its projection perpendicular to the meridian has length |b|H >= H. The slope itself does not matter.
* **Orientable least-genus surfaces.** They are covered, with b1 = 2g. The bound never exceeds 2g in any row.
* **Cusp choice.** Any embedded cusp works. A non-maximal one only weakens the bound.

## Must fix

**F1. Files.** [A list of working files to leave out, and a request to link rather than copy other people's data files, is left out here. Both were followed.]

**F2. An AI review is not refereeing.**

`proof.md` line 9, replace "We use the supplied refereed spanning-surface theorem (the two-knot paper, §2)." with:

> We use the spanning-surface theorem of our earlier note on 11n_179 and 12n_669 (`base/proof.md`, §2). That note has been checked by an AI reviewer but not by a human referee.

`proof.md` line 15, replace "The supplied proof §2 also gives" with:

> Section 2 of `base/proof.md` also gives

`RESULT.md` line 12, replace "The earlier two-knot paper proved" with:

> Our earlier note on 11n_179 and 12n_669 (in `base/`) proved

`RESULT.md` line 12, replace "Its referee identified these twenty candidates and predicted the wider improvement count." with:

> An AI review of that note listed these twenty candidates and the count 572 of 573 from KnotInfo's floating-point data.

`RESULT.md`, Trust section, replace "It has not been independently peer reviewed." with:

> It has been checked by an AI reviewer with separate code, but it has not been peer reviewed by a human.

**F3. Credit the published essential-surface case.** Ichihara, *Euclidean lengths and the Culler-Shalen norms of slopes*, Lemmas 2.1 and 2.3, states both facts needed: the area formula for intersection numbers, and length <= 6(-chi)/b for an essential surface with b boundary components. With intersection number one and b = 1 they give the height bound for essential spanning surfaces. In `PRIOR.md`, at the end of the second bullet's first sentence (after "for the geometric estimate and its ingredients."), add:

[The reviewer's replacement text, 42 words, is left out here.]

**F4. The three conjectured equalities are not special.** Among the 7,847 hyperbolic knots tested, I find 360 groups of two or more knots with equal height to nine decimals. All 360 also have equal volume. The three pairs look like mutants: equal volume, equal cusp data, equal HOMFLY polynomial for two pairs (the third pair appears as mirror images), and Conway notations differing by a tangle change. In `CONJECTURES.md`, replace "Among the twenty targets I noticed these repeated numerical heights." with:

[The reviewer's replacement text, 86 words, is left out here.]

**F5. A false-sounding sentence about the data.** `RESULT.md` line 18, replace "all ranges through 13 crossings have cusp data. The 13-crossing crosscap fields are blank." with:

> all 573 knots with an open crosscap range have cusp data. They have 11 or 12 crossings. The crosscap field is blank for every 13-crossing knot.

**F6. Say how strong the test is.** `RESULT.md`, after "The bound equals the value 528 times.", add:

[The reviewer's replacement text, 45 words, is left out here.]

**F7. Wording.** [A list of small wording changes is left out here. They were applied.] I found no gendered pronoun for any person.

## Minor

* `RESULT.md`, Kindred paragraph. The entry is best called an apparent slip. Suggested addition: "The same file gives 1 for the other two-braid torus knots 3_1, 5_1, 7_1, 9_1 and 11_367, so this looks like an isolated slip."
* `RESULT.md`: 336 equalities at 13 crossings include 5 where the bound is only 2.
* `proof.md` calls the six-theorem remark a "second safeguard" for every range. That is right. It does not cover knots with H <= 6 in the comparison tables. My second route below covers the 2,397 known rows without that assumption.
* `RESULT.md` promises that no search data are needed, but `tables.py alternating` needs the two Kindred files. Say so once F1 is done.
* `CONJECTURES.md`, second question: my data agree that every tested case is strict. Largest ratio of H to min(C, 2g) - 1: 5.8884 (9_35), then 5.8429 (10_61). At 13 crossings: 5.7863 (13a_4873).

## What I computed myself

**Lower bounds.** `src/height.py` reads only the PD codes and uses none of the author's code or certificates. It solves the logarithmic gluing equations with a Krawczyk test in ball arithmetic, develops the cusp, and separates horoballs by Penner's edge lengths.

* All 573 ranges, 2,397 known rows and 4,877 alternating 13-crossing rows were certified: **7,847 of 7,847**.
* Integer bounds differing from the author's: **0**. Heights outside the author's intervals: **0**.
* Zero-surgery has first Betti number 1 and filling the meridian gives trivial fundamental group in every row, so meridian and longitude are those of the knot in the three-sphere.

| Knot | My maximal height | Threshold |
|---|---:|---:|
| 12n_771 | 12.0578624768 | 12 |
| 12n_113 | 8.9568370321 | 6 |
| 12n_556 | 10.9962305465 | 12, not reached |
| 11n_179 | 12.0849825685 | 12 |

12n_771 is not a close call. Its margin is 0.0579 and my error is below 1e-10. The tightest rows among the ranges are 12n_517 (11.997627) and 12n_613 (11.992677), both safely below 12.

**Second route, floating point.** `src/second.py` builds each exterior with Regina, takes the shortest slope as meridian, and uses SnapPy's own maximal cusp. Over 2,970 knots it agrees with my certified values to 2e-11, and with KnotInfo's 2V/|m| to 2e-8. The shortest slope always fills to a trivial group. The second-shortest slope is longer by at least 0.569.

**Known values.** 0 violations in 2,397 rows, and 0 in 4,877 rows at 13 crossings. 2,266 of the 2,397 are informative (bound at least 3), and 469 of them are tight. A constant of 5.5 would already fail 8 times, and 5 would fail 28 times.

**Upper bounds.** The seven state surfaces are connected and nonorientable with b1 = 4 (own circle and orientation code, same masks). I rebuilt the thirteen normal surfaces from their disk counts with my own gluing code. Each is connected and nonorientable with one boundary circle. chi is -2 for 12n_113 and -3 for the other twelve. Each meets the meridian edge once, and that filling is the three-sphere.

**Alternating data.** I recomputed the state minimum for all 4,878 alternating 13-crossing knots, not a sample: 0 differences. The same code matches all 1,851 KnotInfo values for alternating knots up to 12 crossings. My DT matching gives 4,678 matches and one disagreement, 13_0 = 13a_4878.

**Author's programs.** `run.sh` passes from the packed zip in 73 seconds. All corruption tests are rejected.

**Lean.** `Sweep.lean` builds with Lean 4.33.1, its generator reproduces it exactly, and both corruptions are rejected. It proves that the seven state descriptions have the stated circle counts and one orientation conflict, that 572 listed rows improve and 22 close given the listed numbers, and that an assumed inequality implies the integer bound. It does not prove any height, the geometric inequality, the normal surfaces, the PD codes, or any crosscap number. The author's `faithfulness.md` says this fairly.

## Not checked

* The proofs of the cited theorems of Boroczky, Gordon and Luecke, and Adams and Kindred, and Lackenby's Lemma 3.3 at its source.
* The internals of SnapPy, Spherogram and Regina. Two different exterior constructions agree, which limits the risk.
* Whether the three pairs are mutants. I inferred this from invariants and notation only.
* The live KnotInfo pages, except 12n_771, which still says [2,4]. The rest comes from the 2026.12.16 package.
* Every link for content. Of 39 non-GitHub links, 38 answered. The pnasnexus DOI returned 403 to a script. Zenodo 23561157 did so once and answered on a second try. GitHub links were not tested.
* Priority. One web search found no earlier determination of 12n_113. I did not repeat the author's full search.
