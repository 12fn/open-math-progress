# Hostile audit: locally flat annuli and the LinkInfo genus census

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Auditor: Claude (Opus), 22 December 2026. All code below is my own unless stated. It imports nothing from the package under audit.

## Verdicts

| Claim | Verdict |
|---|---|
| 1. Nine oriented links bound locally flat annuli | **SOUND** |
| 2. Four oriented links have topological four-genus exactly 1 | **SOUND** |
| 3. Census: 483 locally flat, 485 cyclic/algebraic, 473 smooth, 75 strict gaps | **SOUND WITH FIXES**. Every number is right. The framing overstates how much is new. |
| 4. Realization theorem | **SOUND**, with one wording fix |
| Lean package | **SOUND WITH FIXES**. The shipped wrapper fails from a clean unpack; a one-line fix repairs it. |

I found no mathematical error and no wrong row. Fixes 1 to 5 should be made before anything is published. Fixes 6 to 9 are smaller.

## Evidence

### Forms and conventions (all 485 rows)
- I wrote my own workbook parser, PD orienter, Goeritz signature, Fox-calculus Alexander polynomial, and Seifert matrices from braid notation.
- The PD orientation matching each name's linking matrix is unique on every row.
- The author's Seifert matrix agrees with my PD invariants (Alexander polynomial, signature, nullity, determinant) and with LinkInfo's columns on all 485 rows. The braid forms agree on Alexander polynomial and signature.

### Claim 1: the nine
- Feller-Lewark Theorem 1 (arXiv:1611.02679v3) is stated for all links. Its surfaces are connected, oriented and locally flat, and Definition 19 and the proof treat r-component links. It applies to two-component links, and the quotation is accurate.
- I rebuilt each link from its braid notation, S-reduced it with my own code, and found a full-rank Alexander-trivial block by my own search.

| Link | Reduced size | Covector whose kernel is the block |
|---|---:|---|
| L10n14{1} | 3 | (1,-1,0) |
| L11n15{0}, L11n15{1} | 3 | (1,0,-1) |
| L11n30{0}, L11n30{1} | 3 | (0,1,1) |
| L11n39{0} | 3 | (0,1,0) |
| L11n112{0} | 3 | (1,-1,0) |
| L11n113{1} | 5 | (1,0,0,1,0) |
| L11n139{1} | 1 | none needed; the form is [-1], that of a Hopf link |

### Claim 2: the four
A brute-force search on the linking form of the double branched cover, starting from the braid forms, finds no form compatible with an annulus.

| Link | Determinant | Obstructing primes |
|---|---:|---|
| L9a20{1} | 66 | 3, 11 |
| L9a30{1} | 30 | 3, 5 |
| L10a63{1} | 70 | 5, 7 |
| L11a2{0} | 168 | 3, 7 |

The paper's isotropic-plane argument is complete for odd exponent and excludes every locally flat annulus, not only those with cyclic complement.

### Claim 3: the census
- All 485 Alexander-trivial blocks verified exactly.
- Lower bounds re-derived for every row, not a sample: Arf (282), signature/nullity (38), minor (63), cyclic (4), double (2), singular (2). The 94 `sharp` rows need no new lower bound. Arf was confirmed by crossing fusion and by Gauss sum.
- The rows are exactly the interval rows of the 4,188-row table. The counts 483, 485, 473 and 75 are correct.
- Smooth lower bounds for the 75 gaps: my own Lee-homology program gives the claimed bound on 75 of 75. On 300 sampled links with known smooth genus it gave no violation, and was sharp on 279.
- Smooth upper bounds: every one of the 485 equals LinkInfo's existing upper endpoint. I replayed the author's movies but did not write a second movie checker.
- Theorem hypotheses opened and checked in the arXiv sources: Feller-Lewark; Feller-Park-Powell Theorem 1.2 and Corollary 1.4; Florens-Orevkov Theorems 5.6 and 6.7 and Lemma 5.7; Geske-Kjuchukova-Shaneson Theorem 1; Lee Lemma 3.3 (knots only, as the author says); Hedden Theorem 1.4; Dai et al.

Where the 483 locally flat values come from:

| Source | Rows |
|---|---:|
| Classical (282 Arf, 38 signature/nullity) | 320 |
| Already forced by a smooth value in the same table (9 sharp, 2 cyclic) | 11 |
| Other uses of the Feller-Lewark upper bound | 85 |
| Minor test | 63 |
| Double and singular tests | 4 |

So **152 rows** (85 + 63 + 4) are neither classical nor already forced.

Where the 473 smooth values come from: 222 were already exact in LinkInfo. Of the other 251, 247 follow from the classical Arf test, 2 from the singular test, and 2 (L11n274{1,0} and {0,1}) from Lee homology. Avci already reports those last 2.

### Claim 4: realization theorem
- Checked by hand: the signature forces g_t >= a, mod-3 nullity forces g_Z >= b, and tau forces g_s >= c. The matching surfaces exist, the linking-number tree makes the link nonsplit, and the infinitude argument works.
- Checked by code: 320 parameter choices (r = 2 to 5, 0 <= a <= b <= 3, a <= c <= 4, linking size 3 or 6), all consistent with the signature bound, the mod-3 bound and the block upper bound. The smooth bound was checked by hand only.
- The multiple-of-three hypothesis is really used by this proof: with linking size 2 and three or more components, the mod-3 bound drops below b.

### Mutation tests
- The author's `verify.sh` passes on a private copy in 12 s, and its 2,905 rejections reproduce.
- My own mutations: all 485 transposed forms, 484 swapped certificates, 376 dropped blocks, 485 altered congruences, 970 altered movies, 1,953 wrong verdicts and the altered Lee terms were refused.
- Of 1,128 random basis changes, 318 were accepted. All 318 are genuinely valid blocks. The 810 refused are all genuinely invalid.
- Ten relabelled methods were accepted. Nine are legitimate alternative proofs of the same row. I did not separately check the tenth (L10n81{0,1} as `double`).
- `check.py` alone hard-codes the names behind the L10a69{1}/L10a79{0} zeroes and the L11n274 gaps. Those facts rest on `movies.py` and `lee_check.py`, so `check.py` must not be described as sufficient by itself.

### Lean
- **Bug:** `bash verify_lean.sh` fails from a clean unpack with `unknown module prefix 'Diagram'`. `lean/check.sh` loops over `lean/L*.lean`, which also matches `Lee.lean`, whose import has not been built yet.
- With the one-line change in Fix 5 the full wrapper passes in under 9 minutes under a 4 GB cap. All 1,058 statement reports list only `propext`, the logs match the author's byte for byte, and the four negative controls are rejected.
- The files prove finite matrix, diagram and Lee-arithmetic identities about literals. They contain no topology and no realization theorem. The author says so.

## Required fixes, with replacement text

### Fix 1. README.md, opening paragraph
Replace the last three sentences ("They prove 75 strict..." to the end of the paragraph) with:

> They also exhibit 75 strict smooth versus locally flat gaps. Most of these numbers are not new results. Of the 483 locally flat values, 320 follow from the classical Arf and signature/nullity bounds, and 11 more were already forced by smooth values in the same table. The remaining 152 use the Feller-Lewark upper bound (85 rows) or local tests on the Seifert form (67 rows). Of the 473 smooth values, 222 were already exact in LinkInfo.

### Fix 2. README.md, "Beyond the thirteen", smooth-interval bullet
Replace the sentence "The proofs give 251 smooth ones among them." with:

> The proofs show that 251 of them equal one. The classical Arf test gives 247, the singular test gives 2, and Lee homology gives 2 (L11n274{1,0} and L11n274{0,1}, both previously reported by Avci). Every smooth upper bound here equals the upper endpoint already listed in LinkInfo.

### Fix 3. README.md, strict-gaps bullet
Add at the end:

> All 75 smooth values are prior work, and LinkInfo's Rasmussen-invariant column already gives the smooth lower bound for 73 of them. The contribution here is the locally flat side.

### Fix 4. Credit for the local tests (README.md and PRIOR.md)
`proof.md` already cites the proof of Florens-Orevkov Theorem 5.6, but README.md presents the minor test as the paper's own. In README.md replace "and a two-component minor obstruction valid at every odd prime of odd exponent" with:

> and an explicit two-component minor test at odd primes of odd exponent. The minor, double and singular tests are local cases of the Seifert-form isotropy bound of [Florens and Orevkov](https://arxiv.org/abs/2405.14076) (Theorem 5.6 and section 6.1), which they already apply to a LinkInfo example.

In PRIOR.md, after "including examples for two components.", add:

> Their section 6.1 bounds the genus by the largest isotropic subspace of the symmetrized form and tests this locally. Our minor, double and singular tests are instances of that bound. We claim the row-by-row computation, not the method.

### Fix 5. `lean/check.sh`
Replace `for f in lean/L*.lean; do` with:

> `for f in lean/L[0-9]*.lean; do`

Rebuild `annuli.zip` afterwards, because the zip carries the same bug.

### Fix 6. README.md, realization theorem
Replace the sentence "The proof uses pretzel surfaces, ... rank obstruction." with:

> The proof is a connected-sum construction from standard pieces: twisted annuli, pretzel knots and positive untwisted Whitehead doubles, detected by the ordinary signature, a mod-three rank and the tau invariant. The links are composite in general. We do not claim prime examples.

### Fix 7. README.md, trust level
Replace "computer-assisted proof with independently checked exact certificates" with:

> computer-assisted proof with exact certificates. The checkers were written separately from the search code but by the same author. A later AI audit rebuilt the forms, the lower bounds and the 75 Lee bounds with its own code and found no wrong row. No human specialist has reviewed the topology.

### Fix 8. PRIOR.md, Avci paragraph
Unless a stated pronoun is found, change "His explicitly LinkInfo-labeled bounds leave the four minor examples at zero to one by his tests" to:

> Avci's explicitly LinkInfo-labeled bounds leave the four minor examples at zero to one by those tests

### Fix 9. README.md, scope note and two suspected table errors
Add after the census table:

> The census covers only rows whose locally flat genus was listed as an interval. An audit of the other 3,703 rows found two listed values that contradict classical bounds. For L11n459{1,1,1} the table gives locally flat genus 0, but signature of absolute value 6, nullity 1 and four components force at least 2, which is the listed smooth value. For L10a165{0,0,0} the table gives both genera as 0, but the link is proper with Arf invariant 1, so both are at least 1. We have not reported these to the maintainers.

For L10a165{0,0,0} three computations agree on Arf invariant 1: crossing fusion on the PD code, the mod-2 form from the braid notation, and the mod-2 form from the workbook's own Seifert matrix. The first two methods also agreed with each other on all 401 proper rows I compared.

## Not checked
- I read the arguments that use them, but did not open the originals of: Gordon-Litherland, Robertello, Ozsvath-Szabo and Beliakova-Wehrli.
- Avci's repository. I saw it only through the author's saved tables, so the overlap figures (272 of 282 Arf rows) are the author's.
- The author's literature search. I did not repeat it, so I cannot confirm that nobody has settled the nine or the four before.
- `search/`, `ESCALATION.md` and `auxiliary_check.py` were not read line by line. No proof depends on the search code.
- Smooth upper bounds by a second movie program.
- Whether LinkInfo's names and PD codes are right as inputs. Both sides of every comparison come from that workbook.

## Files
Scripts and logs are beside this file: `load.py`, `ind.py`, `t1.py` to `t8.py`, `lee_own.py`, `lee75.log`, `leecal.log`, `leecal2.log`, `verify_run.log`, `lean_run2.log`, `lean_run3.log`, `copy/mymut.py`.
