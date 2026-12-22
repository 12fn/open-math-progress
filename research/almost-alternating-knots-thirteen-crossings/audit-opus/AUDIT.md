# SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Referee audit of "Almost alternating knots through thirteen crossings", 22 December 2026.

| Claim | Verdict |
|---|---|
| 1. 12n_370 and 12n_488 are almost alternating | **SOUND** |
| 2. Upper bounds: all 6,236 rows have the stated switch count and genus | **SOUND** |
| 2. Lower bounds from Jones, extremal and width tests (82 + 4 + 4) | **SOUND** |
| 2. Lower bounds from the graph argument (256) | **SOUND WITH FIXES**: one missing step in Section 4, which I closed by an exact check |
| Lean | **SOUND** for the finite statements it makes, and no more |
| Counts and credit | **SOUND** |
| Wording | **SOUND WITH FIXES**: one published statement is false |

Two things must change before publication. Neither changes a row of `results.tsv`. I tried to break the negatives and did not.

## Must fix

### 1. The HOMFLY-PT cross-check for 12n_749 is false

`README.md` line 56 says the last 14 candidates were "also checked separately by HOMFLY-PT". `METHODS.md` line 54, `NOTES.md` line 14, `collision.py` and `collisions.log` say the same. It is a software error.

All 14 candidates are diagrams of the torus knot 7_1. The knots 7_1 and 12n_749 have the same Jones and HOMFLY-PT polynomials, so HOMFLY-PT cannot tell them apart. `collision.py` hands Regina PD codes whose arcs are not numbered along the knot, so Regina reads a different diagram. With the arcs renumbered, HOMFLY-PT agrees in all 14 cases.

The exclusion itself stands. KnotInfo's Kauffman polynomials for 7_1 and 12n_749 reproduce the author's two pairs of residues exactly, and the pairs are disjoint. The volumes differ as well: 7_1 is not hyperbolic and 12n_749 has volume about 5.986.

**README.md**, replace "The remaining 14, all for 12n_749, were separated by the two-variable Kauffman test and also checked separately by HOMFLY-PT." with:

> The remaining 14, all for 12n_749, were separated by the two-variable Kauffman test. They are all diagrams of 7_1, which has the same Jones and HOMFLY-PT polynomials as 12n_749, so HOMFLY-PT cannot separate them. KnotInfo's Kauffman polynomials for 7_1 and 12n_749 give the same two pairs of residues.

**METHODS.md**, replace "**collision.py** reproduces these comparisons and checks the same exclusions separately with Regina's HOMFLY-PT polynomials in both mirror conventions. That additional computation is not needed by the proof." with:

> **collision.py** reproduces these comparisons. It also confirms with Regina that the HOMFLY-PT polynomials of all 14 candidates agree with that of 12n_749. The candidates are diagrams of 7_1, which shares its Jones and HOMFLY-PT polynomials with 12n_749. The Kauffman evaluation is therefore essential here.

**NOTES.md** line 14, replace "Kauffman F separates them, corroborated independently with Regina HOMFLY." with:

> Kauffman F separates them. Correction: the earlier HOMFLY corroboration was an error caused by unnumbered PD arcs. HOMFLY agrees, since all 14 are diagrams of 7_1.

**collision.py**: use `audit-opus/src/collision_fixed.py`, which renumbers the arcs and requires agreement. Then regenerate `collisions.log`, its digest if one is recorded, and `verification-bundle.zip`.

### 2. Section 4 never shows that the mutant K' is nonalternating

The proof uses this twice: "a nugatory dealternator would give an alternating knot" and "making $K'$ alternating". Neither is a contradiction until K' is known to be nonalternating. The text gives no reason why mutation should preserve this. The Jones polynomial alone will not do it, since 15 of the 346 negatives share a Jones polynomial with an alternating knot of at most twelve crossings, and ten of those also share HOMFLY-PT.

The gap closes exactly. I evaluated KnotInfo's Kauffman polynomials at (3^±1, 5) modulo 2^64 for all 346 negatives and all 6,729 prime alternating knots through thirteen crossings. There is no coincidence. The script is `src/altmutant_exact.py`.

**proof.md**, Section 4, insert after "Thus $K'$ cannot be composite.":

> $K'$ is also nonalternating. Suppose it were alternating. It is prime and nontrivial, so its crossing number is the span of its Jones polynomial, which is the span for $K$ and is at most twelve by the strict bound in Section 1. The Kauffman polynomial is also unchanged by mutation. We evaluated it at $(3,5)$ and $(1/3,5)$ modulo $2^{64}$ for the 256 knots treated here and for every prime alternating knot through thirteen crossings, using the KnotInfo polynomials. No value for one of the 256 knots occurs for an alternating knot. This covers mirror images. So $K'$ is not alternating.

Ship the check with the bundle and add it to `check.sh`. Add the KnotInfo Kauffman polynomials to the list of inputs under "Trust and limitations". Adjust the section reference if the span bound is moved.

## Minor

3. **How much rests on the Kauffman step.** I found that 9,304 of the 18,093 planar survivors, for 34 targets, share both the Jones and HOMFLY-PT polynomials of the target. Suggested addition to README.md after the corrected sentence:

   > This step is essential. Of the planar survivors, 9,304, for 34 of the target knots, have the same Jones and HOMFLY-PT polynomials as the target.

4. **Cheng and Gao.** The link returned error 403, so I could not read the paper. The fact needed is standard, and the proof already gives the geometric reason. No change is required, but a second reference would help readers who cannot open it.

## What I computed myself

My programs are in `src/`. Except where stated, they do not use the author's code.
Large intermediate files were deleted; run `extract_own.py` first to rebuild `own_rows.json`.

**The two targets.** My own diagram program starts from the KnotInfo PD codes and replays both move lists.

| Knot | Moves | State circles, start to end | Crossings at end | Only dealternating crossing |
|---|---|---|---:|---:|
| 12n_370 | four III, one I, one III | 5,5 to 8,5 | 13 | 13 |
| 12n_488 | five III, one I, one III | 6,4 to 9,4 | 13 | 13 |

The endpoints match the PD codes in `proof.md`. Jones and HOMFLY-PT are unchanged. SnapPy finds isometries that preserve orientation and extend to the knots.

**All upper bounds.** The same program replayed all 6,236 certificates: 21,110 type III, 11,120 type I and 300 type II moves. Every endpoint, switch set, state count and table entry agrees.

**The 90 easy lower bounds.** Recomputed from KnotInfo Khovanov data and Regina Jones polynomials. I get the same 82, 4 and 4 knots.

**The forced vertex count.** My list of forced orders equals the author's `forced` exactly: 372 graph sides, 132 with a nonunit end, four with two cells and four with fewer than three vertices. I also tested the formulas of Sections 4 and 5 on all 6,019 eligible sides of the positive examples. None failed.

**The enumeration.** I wrote a second enumerator with a different modulus, 31^12, and without the author's cuts. At seven vertices I added only the edge bound for planar graphs.

| Vertices | My survivors, up to isomorphism | Author's | Author's missing from mine |
|---:|---:|---:|---:|
| 3 | 0 | 0 | 0 |
| 4 | 22 | 8 | 0 |
| 5 | 1,017 | 378 | 0 |
| 6 | 11,828 | 2,337 | 0 |
| 7 | 15,727 | 292 | 0 |

My extra survivors are links with several components, nonplanar graphs, or graphs with the wrong Jones polynomial. At six and seven vertices my modulus left 1,392 and 11,111 cases with one large multiplicity unresolved. An exact integer calculation showed all of them impossible.

This settles **121 of the 256 graph negatives** with my own enumeration, including 11n_118, which has no survivors at all. The other 135 have at least one side with eight or more vertices.

**Survivors.** I rebuilt all 18,350 of the author's survivors with my own diagram code. 257 are nonplanar and 8,789 have a different HOMFLY-PT polynomial. For the remaining 9,304, hyperbolic volume, which mutation preserves, differs from the target in every case. The closest is 13n_4295, at 14.436 against 14.444. The author's Kauffman and Q programs agree with KnotInfo on all 1,040 knots I sampled.

**Attempt to break the negatives.** I switched each crossing of every prime alternating diagram in the SnapPy table with 9 to 14 crossings and compared Jones polynomial and volume with the 346 negatives. No match. SnapPy found no hyperbolic volume for 85 diagrams that share a Jones polynomial with 12n_749, 12n_462, 13n_585 or 13n_593. The Kauffman polynomial, computed with the author's program, rules out all 85. This search covers one diagram per alternating knot, so flype-related diagrams were not tried.

**The author's checks.** `check.sh full` in a scratch copy finished with every check passing, in 21 minutes. The regenerated `b3` to `b11`, `forced`, `checked.tsv` and `rows.json` are identical to the supplied files. All corruption tests were rejected.

**Counts.** Confirmed against the workbook, whose digest matches: 6,236 = 3 + 8 + 42 + 185 + 888 + 5,110; 5,890 positive and 346 negative; 25 genus intervals. Jablan's 35 knots are the 24 twelve-crossing intervals plus the eleven known negatives, and only the two targets are positive. No recorded KnotInfo value is contradicted. The author's script reproduces 159 pairs and 80 names from the Zeković et al. supplement.

## What the Lean proves

It compiles, uses only the axiom `propext`, contains no `sorry`, and rejects the corrupted switch. For each target it proves finite facts about explicit lists:

- the starting word fits the PD code and has 14 faces
- each step satisfies the checker's definition of a move
- the final word fits its PD code and alternates after the stated switch
- the state circle counts are as listed

It does not prove that those moves are isotopies, that the PD codes are the named knots, that the knots are nonalternating, or anything about Turaev genus. It says nothing about the other 6,234 knots. `faithfulness.md` states this honestly.

## The proof, step by step

I checked these by hand and found no other error: primeness of the mutant, the vertex formula, passage from rational to mod-two homology, mirror duality, the cut bounds, the coefficient lemma, coverage of all multiplicities by the congruence test, completeness of supports, and the use of a single embedding.

The hypotheses of these results match their use: Armond–Lowrance Corollary 1.3, Dasbach–Lowrance (Definition 1.1, Theorems 1.3, 3.4 and 4.4, Corollary 4.5, Examples 5.3 and 6.2) and Bloom Corollary 2.

## Credit and wording

The Jablan quotation is accurate. Prior negatives, the counts of others and the scout's role are credited, and the novelty statement is suitably limited. I found no gendered pronoun for a named person.

## What I did not check

- **Enumeration at eight to eleven vertices by my own program.** 135 negatives rest here on my reading of the author's code and on the full replay.
- The text of Cheng and Gao.
- The literature search beyond the supplied papers, so I do not vouch for novelty.
- KnotInfo's names, primeness, completeness and polynomial tables, which are inputs.
- Rigorous volumes. Mine are numerical and serve only as a second check. The proof does not need them.
