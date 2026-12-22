# Referee report: equitable symbol weight codes and block-five designs

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

22 December 2026.

## Verdict: SOUND WITH FIXES

The mathematics survived everything I threw at it. No certificate, bound, construction or count is wrong. The fixes are about what the results mean and how they are written up:

1. **The write-up misreads its own most interesting result.** It treats the seven arrays at 19, 22, 23, 24, 27, 28, 29 as "code only". By the way the source uses the term, they are GBTDs, so **Theorem 3.5(iv) becomes "exists for every m >= 5"**. Only the stronger question (all blocks distinct) stays open at those seven sizes.
2. **"Simple for every m >= 30" is not proved** and must not be implied. The published sizes were never checked for distinct blocks.
3. *[An item about removing working files and working terms before publication.]*
4. The priority notes say a dissertation could not be checked. It can be, and it confirms the gaps.

## Claim by claim

| Claim | Result |
|---|---|
| (1) Theorem 2.3(vii), last branch for all q >= 7, and Lemma 7.6 for all m >= 4 | Correct. The new content is q = 12 and 13. The rest is the published result. |
| (2) Theorem 2.3(iv) for all q >= 5 | Correct. 33 new values, plus the published ones. |
| (3) 26 further GBTD_4(5,m) with all blocks distinct | Correct for those 26. "So every m >= 30" is true for existence, not for distinct blocks. |
| (4) General construction for k >= 3 and large prime powers | Correct, including the bound sqrt(Q) > s(2k)^s with s = C(k+2,2), and the parity obstruction. |
| (5) Obstruction at 19 | Correct as stated: 221 completions, none works. It is narrow: one fixed 76-column prefix and one symmetry. |

## The source, version by version

All versions are arXiv:1304.0278. The "author's page" PDF is the journal version itself (J. Combin. Des. 23 (2015), 151-182, online 3 June 2014).

| Version | Mixed case, exceptions {12,13} | Final packing lemma, exceptions {12,13} | Block five |
|---|---|---|---|
| arXiv v1 | Theorem 2.3(ii) | Lemma 8.6 | absent |
| arXiv v2 | Theorem 2.3(v) | Lemma 7.6 | absent |
| arXiv v3 (10 Feb 2014) | Theorem 2.3(vii) | Lemma 7.6, PDF p. 32 | Theorems 2.3(iv) and 3.5(iv) |
| Journal / author's page | Theorem 2.3(vii) | Lemma 7.6, PDF p. 30 | Theorems 2.3(iv), PDF p. 4, and 3.5(iv), PDF p. 8 |

The lists in v3 and the journal are identical: m >= 62 or 5-18, 30, 42, 46, 48-50, 54-57. RESULT.md's quotations and page anchors are right. Kiah's dissertation repeats both lists unchanged (Theorem 3.3.1(iv), (vii); Lemma 4.6.6).

**Equitable weight per word:** yes, required of every codeword (section 2.2).

**Must blocks be distinct?** Read literally, yes: section 2.1 defines a set system with A a subset of 2^X. But the source does not use it that way:

- Theorem 3.5(ii) and (iii) say a GBTD_2(3,1) and a GBTD_3(4,1) exist. With m = 1 there is one row, and all 2 (or 3) cells hold the same block. Under the literal reading these do not exist.
- Theorem 3.4 says a GBTD exists **if and only if** the optimal code exists. Its proof turns any such code into an array and never makes the blocks distinct. Under the literal reading that proof fails.

So the operative convention allows repeated blocks, and then the seven arrays complete Theorem 3.5(iv). The write-up should state both readings.

**Upper bounds:** both correct, re-derived. The excess over the pair budget is 2q-13 for 2q+2 words and 5m-5 for 5m+1 words (in general k(m-1)). Neither needs equitable weights. The values for q = 3 to 6 are the source's Proposition 3.1.

## What I ran

- **Own checker** (`refcheck.py`, written before reading theirs): all 37 matrices pass on size, cell sizes, one cell per point per column, row frequencies, pair counts, distance and symbol weights. P12 has 252 of 252 distinct blocks and P13 has 299 of 299. All 27 D files have distinct blocks and every pair meets exactly 4 times. The C files have exactly the distinct-block counts RESULT.md states.
- **Own rebuild from the prose** (`rebuild.py`, written before reading build.py): 36 matrices (all but the control C31) and near19.txt come out the same from proof.md and the seeds. The prose is therefore complete.
- **Own enumeration at 19** (`enum19.cpp`, using all ten layer pairs rather than their three): 221 completions, 43 with three fixed classes, the same list as resolutions19.txt, and no row-zero placement for any.
- **Own test of claim (4)** (`general.py`): the field method gives verified designs with distinct blocks at (k,Q) = (3,19), (3,25), (4,13), (4,29), (4,37), (5,31), including a non-prime field. For k = 4 with Q = 9, 17, 25, 41 and k = 6 with Q = 13, 25 the difference identity never holds, as the obstruction says. For small Q it can also fail in the allowed parity (3,7), (3,13), (3,16), (5,41), so the size condition is doing real work.
- **Their suite:** `verify.sh` on a scratch copy exits 0. build.py, make19.py and make_near.py reproduce their files exactly.
- **My corruptions:** eight tried, all rejected. Five went to the checker: a duplicated column; the triple in P13 moved to another cell; one column of D20 relabelled, which keeps every distance; two cells of D61 swapped; and C27 passed off as a design. Three went to the suite: a duplicated row in D52, a missing D53, and a damaged saved completion.
- **Lean:** full rebuild with `formal.sh` on a scratch copy exits 0, with no errors, no warnings and no `sorry`. The only axioms used are propext, Classical.choice and Quot.sound. The regenerated Lean files match the originals.

## What Lean proves

- Both upper bounds in general, with no equitability assumption.
- Exact maxima, with floor/ceiling symbol counts, at q = 12, 13, 31, 19, 22, 23, 24, 27, 28, 29.
- The two mixed packings, and the full design at 31 with distinct cells.
- For the other 25 new design sizes, only finite tests on compressed data. The step from those tests to a design is on paper.

It does **not** prove Theorem 2.3(iv) or (vii) for all q, Lemma 7.6 for all m, the general construction in (4), or the obstruction at 19. `faithfulness.md` is honest about this. RESULT.md should also say that (4) and (5) are not in Lean.

## Prior work

I found no paper that closes these cases. OpenCitations lists two citers for the journal paper (one is the paper itself, the other Lamken 2015 on doubly resolvable designs) and two for Dai-Wang-Yin (a 2018 paper on unidirectional error detection and a 2022 enumeration paper). Its ten citers of Yin-Yan-Wang contain nothing on block five beyond the source, Dai-Wang-Yin and the frame papers. Shan and Wang-Yan settle **near** GBTDs with block size five, which are a different object with 5m+1 points. Kim-Rim gives only m = k = p. Jiang-Wang-Yin on frame-GBTDs is asymptotic.

The real risk is Dai-Wang-Yin (2013). It is one of the sources for Theorem 3.5, and neither the author nor I could read it. The source's later summary of it still leaves the 33 gaps, which is good but indirect evidence.

## Required fixes

*[The report gave 22 exact replacement texts here. They have been applied and are summarized, not repeated.]*

- **RESULT.md (1 to 8).** State both readings of "design" (repeated blocks allowed, or all blocks distinct) in the verdict, the design result and the table; say that the published designs were not checked for distinct blocks; say that the general construction and the obstruction at 19 are not formalized; replace internal working terms.
- **proof.md (9 to 15).** Replace internal working terms; say that the literal reading of section 2.1 is stronger than the one the source uses; call the seven arrays designs if repeated blocks are allowed; state that designs and optimal codes correspond in both directions.
- **Prior-work page (16 to 19).** Remove internal working terms, state the contribution plainly, and replace the statement that the dissertation could not be read with what its [full text](https://personal.ntu.edu.sg/hmkiah/docs/papers/PhDThesis_HMKiah.pdf) says.
- **CONJECTURES.md (20).** Add that without the word "distinct" the first statement is proved.
- **Other files (21 and 22).** *[These concerned an exploratory folder and an archive that are not published here.]*

I found no guessed pronouns and no broken relative links in the pages. `~/lean/formal-conjectures` in `lean/run.sh` and `faithfulness.md` is only a default that `FC` overrides, but say so for outside readers.

## Not checked

- The published theorems themselves, including the computer-found packings at m = 4 to 11 and every published GBTD_4(5,m).
- Whether those published block-five designs have distinct blocks.
- The full text of Dai-Wang-Yin (2013), and those of Yin-Yan-Wang, Jiang-Wang-Yin and Lamken 2015.
- Semantic Scholar's citation list for the source (rate-limited), Google Scholar, MathSciNet and zbMATH.
- The exploratory search programs *[not published here]*. Nothing depends on them.
- Conjecture 2, beyond the 20 orders listed.
