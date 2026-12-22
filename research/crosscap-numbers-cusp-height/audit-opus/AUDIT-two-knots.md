# Referee report: crosscap numbers of 11n_179 and 12n_669

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here.*

22 December 2026. No author file was edited. Scripts and logs are in this folder.

## Verdict: SOUND WITH FIXES

The theorem stands. I tried to break the inequality, the certificates, the diagrams and the upper bounds, and found no mathematical error. C(11n_179) = C(12n_669) = 4 is proved, subject to the usual trust in the cited theorems and a correct run of a 0.3 s checker.

The required fixes concern disclosure, credit and wording. The important one is **R1**. The height H can be computed in one line from cusp data KnotInfo already publishes, and the same bound numerically settles 20 more open entries. The files do not say this, and they call the pair "deliberately selected" with "no further supported extrapolation". That undersells the method and oversells the pair.

## Per-claim table

| # | Claim | Finding | How checked |
|---|---|---|---|
| 1 | H <= 6(b1-1) for every connected spanning surface | Correct | Line-by-line against Agol pp. 432-433 and 437; length estimate re-derived |
| 1a | Compressible, boundary-compressible and one-sided cases | Correct. Every surgery strictly raises chi, stays connected with odd total, and discards only pieces with chi <= 1 (loops) or <= 0 (arcs) | By hand |
| 1b | Disk, Mobius band, annulus, closed surface | Correctly excluded, by peripheral injectivity, malnormality and "g^2 in P implies g in P" | By hand |
| 1c | b1 = 1, 2, 3 separately | b1=1 needs -chi=0, but all candidates have -chi>0. b1=2 gives H<=6. b1=3 gives H<=12. The certificates give H>12 strictly | By hand |
| 1d | Target not known to be the knot exterior | Harmless. Only meridian to +-m and parallel to am+-l are used | By hand |
| 1e | Mapped, non-injective surfaces | Fine. Agol's conditions are on simple loops and simple lines, not pi_1-injectivity | Agol pp. 432-433 |
| 1f | Crosscap definition; orientable surfaces | Matches KnotInfo and Burton-Ozlen (nonorientable spanning surfaces). The lower bound also covers orientable ones, so the genus (3) plays no role | Sources read |
| 1g | H is a height, not a slope length | Correct. H = area/meridian length, at a non-maximal embedded cusp, which only weakens the bound | By hand and numerically |
| 2 | Certificates and check.py | Correct. The code tests what proof.md section 3-4 says | Read in full; 20,000 interval and 3,000 complex-division fuzz cases, 0 failures; derivatives confirmed; 22 extra corruptions all rejected (attack.log) |
| 2a | Target geometry | Confirmed with separate code: Regina, SnapPy, and an Arb Krawczyk test | indep.log |
| 2b | Relations and parallel word | Confirmed: residuals under 1e-66; l-coefficient -1 and +1; W matches SnapPy's longitude up to inversion and meridian powers | indep.log |
| 3 | PD codes | Equal to KnotInfo's; exteriors isometric to census K11n179 and K12n669 with meridian to +-meridian | prof.py, indep.log |
| 3a | Upper bound 4 | Correct. 8 circles/11 bands and 9 circles/12 bands, both connected and nonorientable | State graphs rebuilt; Lean |
| 4 | Sanity test of the bound | 2970 hyperbolic knots, 2397 with known crosscap number, **0 contradictions** | sanity.log |
| 5 | Author's programs | All reproduce: check.py output exact; mutate.py 19 rejections; Lean builds with the stated axioms and rejects both corruptions; data/build.py byte-identical | rerun_py.log, rerun_lean.log |
| 6 | Burton-Ozlen citation | Correct: both knots in v1 and v2, bounds 2 and 4, new fields blank, absent from the later fund_results.csv | CSVs read |
| 6a | Jaco-Rubinstein-Spreer-Tillmann citation | Correct: 196 values, neither knot in Tables 1-2 (arXiv or published) | Both PDFs read |
| 6b | Not immediate from published data | **Not disclosed adequately.** See R1 | sanity.py |
| 7 | Reader-facing wording | Fixes required below | Read and grepped; no gendered pronouns found |

### Heights

| | 11n_179 | 12n_669 |
|---|---:|---:|
| Author's certified interval | (12.002, 12.004) | (12.408, 12.411) |
| My value at the author's cusp | 12.0024252 | 12.4094901 |
| SnapPy, maximal cusp | 12.0849826 | 12.4687458 |
| From KnotInfo fields, 2 x cusp volume / meridian length | 12.0850 | 12.4687 |

The margin for 11n_179 is thin (0.0024 over 12) but it is certified, and the maximal cusp gives 0.085.

### How sharp is the bound?

It equals the known crosscap number for 528 of 2397 knots (59 with value 2, 339 with 3, 130 with 4). The ratio H/(6(b1-1)) gets as high as 0.981 (9_35), then 0.974 (10_61) and 0.969 (12a_1242), without passing 1. A constant below about 5.89 in place of 6 would already fail on real data, so this is a real stress test.

## Required fixes

### R1. Disclose that H is readable from KnotInfo, and that more entries follow

KnotInfo publishes `maximum_cusp_volume`, `meridian_length` and the cusp translations. H = 2 x `maximum_cusp_volume` / `meridian_length`. The lower bound is then Agol's Theorem 5.1 plus the short reduction lemma. The values are floating point, so the certificates still add something: rigour.

Numerically, the bound also:

* settles 19 further [2,4] entries as 4: 12n_140, 201, 206, 227, 266, 364, 365, 671, 682, 698, 766, 771, 781, 788, 819, 847, 865, 882, 883;
* settles 12n_113, listed [2,3], as 3 (H about 8.957);
* raises the lower end of 572 of the 573 unresolved ranges with cusp data (these two knots included).

An early script of the project [not published] already runs this filter, so the author's own project had the means to see it.

**RESULT.md, lines 18-20.** Replace the paragraph starting "The contribution is the lower bound four" with:

[The reviewer's replacement text, 138 words, is left out here.]

**CONJECTURES.md, lines 23-24.** Replace "The theorem needs only the forward map. I see no further supported extrapolation from this deliberately selected pair." with:

[The reviewer's replacement text, 137 words, is left out here.]

### R2. Credit the published length bound for knots

Burton and Kalfagianni's Theorem 2.4 states exactly l_C(S) <= 6|chi(S)| for homotopically essential mapped surfaces in hyperbolic knot complements, and credits Agol Theorem 5.1 and Lackenby Lemma 3.3. PRIOR.md mentions the paper only as "on geometric estimates".

**PRIOR.md, lines 31-36.** Replace from "The geometric estimate is due to" through "on cusp geometry and spanning surfaces." with:

[The reviewer's replacement text, 110 words, is left out here.]

**PRIOR.md, after line 18** ("individual results pages."), add:

> KnotInfo also lists the maximal cusp volume and meridian length from which the heights used here can be computed numerically.

**proof.md, "Length estimate" paragraph.** After "Agol's bound is $`\sum_i l_C(p_i)\le 6|\chi|`$." insert:

> See also Burton and Kalfagianni, [*Geometric estimates from spanning surfaces*, Theorem 2.4](https://arxiv.org/abs/1608.05035), who state it for knot complements and credit Lackenby as well.

### R3. The "unproved" representation claim is easy, so do not list it as open

SnapPy finds an isometry between each target and the exterior built from the PD code, and its positive answers are combinatorial. The homomorphism carries the peripheral group isomorphically to the peripheral group, so it has degree +-1 and is onto. The two groups are isomorphic and Hopfian, so it is an isomorphism.

**CONJECTURES.md, lines 3-7.** Replace with:

[The reviewer's replacement text, 102 words, is left out here.]

**CONJECTURES.md, lines 15-17.** Delete "This agreement with the marked periphery and the census provenance are why I expect the geometric representations."

**CONJECTURES.md, line 22.** Replace "I did not attempt an exhaustive recognition computation." with "The proof itself does not use the SnapPy comparison."

### R4. Remove internal prompt language

| File, line | Now | Replace with |
|---|---|---|
| RESULT.md 8 | were both **“[2,4]”**. The statement to settle was “Target **4** for both.” | were both **“[2,4]”** on 22 December 2026. This note proves that both values are 4. |
| RESULT.md 103-104 | I know of no remaining proof gap. | I know of no gap in the argument, but it has not been peer reviewed. |
| RESULT.md 111 | The renewed prior-work search found no earlier determination for either row. | My prior-work search found no earlier determination for either knot. |
| proof.md 8 | The requested statement is “Target **4** for both.” | We prove that both values are 4. |
| PRIOR.md 71 | the scout's broader audit | the earlier screening |
| PRIOR.md 92 | The earlier audit also distinguishes | The earlier screening also distinguishes |
| data/README.md 14 | The chosen masks came from the supplied scout notes. | The chosen masks came from an earlier exploratory search over states. |

**PRIOR.md, lines 3-10.** Replace the opening paragraph with:

[The reviewer's replacement text, 67 words, is left out here.]

**PRIOR.md, lines 97-99.** Replace "The claimed contribution is the lower bound four for each with explicit verification." with "The claimed contribution is a certified proof of the lower bound four for each."

### R5. Files to leave out of any public copy

`.sweep-prompt.txt`, `NOTES.md`, `ESCALATION.md`, `scout/`, and this folder's `venv/`, `papers/` and `rerun/`. The first four are internal working notes. `papers/` holds other people's copyrighted PDFs.

## Optional

* mutate.py does not aim at the parallel, orientation, edge-count, one-cusp, meridian or generator-coverage tests. My extra corruptions hit basis index, height, shape sign, seeds, charts and direction. All were rejected.
* RESULT.md could offer the PyPI package `database_knotinfo` as a second source for the PD codes. I matched them against version 2026.12.16.
* lean/faithfulness.md line 3: "as pinned by the Formal Conjectures toolchain" means little to an outside reader. "Use Lean 4.33.1." is enough.
* Certifying the other 20 knots with the same checker would be a much stronger result than this pair.

## What I did not check

* The online route of verify_input.py, its workbook SHA-256 and row numbers. It uses raw.githubusercontent.com, which I was told to avoid. The PD codes and ranges were confirmed through PyPI.
* The proofs of Agol's theorem beyond the length estimate, of Böröczky's bound, or of Lackenby's Lemma 3.3, which I know only through Burton and Kalfagianni.
* Rigorous versions of the 20 further cases or of the 572 improved ranges. They rest on KnotInfo's floating-point values.
* Lean's kernel, and the interpretation of the Lean statements beyond reading them.
* Every link in PRIOR.md for content. All answered 200 except the pnasnexus DOI, which returned 403 to a script. I read the main sources only.
* Priority. A short arXiv and web search found no earlier determination of either knot and no earlier use of cusp height for crosscap numbers. The search was not exhaustive.
