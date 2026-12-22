# Referee report: three-distance circular balance

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

**Verdict: SOUND WITH FIXES.**

The mathematics is right: orders 18 to 33 and every odd multiple of 243. I found no gap in the infinite argument. The fixes are all to the write-up: one false sentence, one prior-work dismissal the author had no basis for, no statement that an AI wrote this, internal jargon and a broken file reference.

This report was written by an AI agent. No human has refereed the proof.

## Per-claim table

| Claim | Result | How checked |
|---|---|---|
| Quote from §5, p. 949 | Correct | Read in the PDF; wording and page match. The source gives order 17 only. |
| §8, p. 955 asks again | Correct | "Are there other such designs with only n(n − 1) inner plots?" |
| Proposition 1 is the row development | Correct | p. 947. It covers distances 1 and 2; distance 3 needs the separate check the author makes. The order 17 row equals the partial sums of the source's vector. |
| "No exclusion ... even below 17" | **False** | The source, p. 949, excludes orders five or less by exhaustive search (F1). |
| Orders 18 to 33 | Correct | Own C++ checker. All 17 rows (17 to 33) balanced at 1, 2, 3. A one-letter change at any single position is rejected, for every order. |
| Strong 27 circle, 15-letter match | Correct | Own checker; own renaming built from the windows. |
| P is one cycle, six projections, position of −a | Correct for q = 9, 27 | Own field arithmetic. −a is at step 80 (q = 9) and 681 (q = 27), after d at step 2. |
| Four cuts keep balance at 1, 2, 3 | Correct for every b coprime to 6 | By hand, plus code: all relevant ring slope differences are nonzero with only 2 and 3 as prime factors. Brute force over all states and all 24 crossing pairs: q = 9 with b = 1, 5, 7, 11, 25, 35; q = 27 with b = 1, 5, 7. |
| Everything closes into one cycle | Correct | By hand (below); brute force for the same q, b. |
| Slopes outside the window | Correct | By hand; every sequence of up to 4 field blocks and up to 5 ring blocks checked. |
| Both kinds of circle and a new common stretch | Correct | By hand; both circles and the match checked at all nine orders below. |
| Iteration gives exactly 243 mod 486 | Correct | By hand; enumeration to 3,000,000 gives each such order exactly once and nothing else. |
| Explicit large orders | Correct | Own builder and verifier: 243, 729, 1215, 1701 (243·7), 2187 (243·9), 6075 (243·25), 6561 (243·27), 8505 (243·35), 10935 (243·45). |
| b coprime to 6 is needed by this construction | Consistent | Forced b = 3 and 9 fail at lag 1; b = 2 returns after half the states. |
| Author's checkers | Pass | `verify.sh examples lean` on a copy, exit 0. |
| Lean | Pass | Recompiled with 4.33.1; axiom report identical to `lean/axioms.log`; no `sorry`, `native_decide` or added axiom. The definition matches the claim. |
| Corruption is caught | Yes | Swapped entries in each of the four data files: the relevant author checker and mine both reject. Three damaged Lean files fail to compile. |
| strong, nine, join can be regenerated | Yes | The three search programs reproduce the files exactly. |
| No earlier source has these orders | **Not established** | See "Prior work". |

## The infinite argument, line by line

1. **High letters.** On diagonal states (v = y = 0) the letter is (u, x) whatever the slopes, so each equal pair occurs once. With distinct field slopes and a unit ring difference, the map from states to high pairs is a bijection, so the other states give exactly the unequal pairs. Correct.
2. **The cuts are permutations.** Each conditional step leaves its own condition unchanged. Correct.
3. **One cycle.** k returns to its own value before P: x changes only when k = 0, where negation does nothing. Over a round from k = a to k = 0:
   * x ≠ 0: y → −y + 1 at a, then → y − 1 at d. Net −1.
   * x = 0: the add-one test sees −k, so it fires at the traversal with k = −a, after both sign changes. Net +1. This is where "−a comes after d" is needed.
   * After b rounds the net is 1 − (b − 1) = 2 − b, and gcd(2 − b, b) = gcd(2, b) = 1. So the return time is q²b². Correct, including b = 1.
4. **Pairs crossing a cut.** The distance is 3 + r − l, so only r ≤ l occurs, and no pair crosses two cuts. At A and C, k is recovered first; at B and D, (x, y) first. I checked all six (l, r) at each cut, with both signs at A. At D the negated case reduces to property 2 by substituting −k. Correct.
5. **Outside the window.** The state is constant from triple 4 to the end of the next triple 0, and the blocks keep slopes within distance 3 distinct, including at the wraparound. Lengths of 12 or more are sums of fours and fives. Correct.
6. **Ordinary output.** Low pairs at crossing slots and inside triples 1 to 3 sit at the same slot in both base circles. Any other unequal low pair gets its equal high pairs from the ordinary path and its unequal ones from the strong path. Equal low pairs occur only on the strong path and give only unequal high pairs, so no self-pair arises. The length is nqb(nqb − 1). Correct.
7. **New match.** A non-diagonal state at triple 4 gives the same long stretch, with the same slopes, in both outputs. The lemma never assumes the 15 letters are distinct, so it can be applied again. Correct.
8. **Orders.** 27·9b·9^i = 3^(5+2i)·b and 27·27b·9^i = 3^(6+2i)·b cover every 3^(5+j)·b with gcd(b, 6) = 1, that is, every odd multiple of 243. Correct.

## Prior work

The source leaves the question open. None of the citing papers I could identify is known to give any of these orders, but one could not be ruled out.

* **Unresolved: X. Zhang, "Short k-radius sequences, k-difference sequences and universal cycles", J. Combin. Des. 2020, doi 10.1002/jcd.21711.** It cites the source. Its abstract says it also studies "new sequences which we call k-difference". The author dismisses the paper as "window coverage", which describes only the k-radius half. The definition of k-difference could be close to this problem. The publisher returned HTTP 403 and I have not read the paper. Someone with access must read that section before any novelty claim.
* Semantic Scholar (4 records) and OpenCitations (6 edges) returned lists consistent with PRIOR.md. OpenAlex returned 429, as it did for the author.
* Two R. A. Bailey slide sets on this work ([portbeam](https://webspace.maths.qmul.ac.uk/r.a.bailey/portbeam.pdf), [circqhand](https://webspace.maths.qmul.ac.uk/r.a.bailey/circqhand.pdf)) are not in PRIOR.md. A text search found distances one and two only. Two later files, rabPlymouth.pdf and rabAllKindshand.pdf, returned 404.
* MathOverflow 457784 is described correctly (odd n ≤ 25, undirected, two distances).

## Required fixes

**F1. False sentence. README.md, last paragraph.** Replace "There is no exclusion of orders outside the proved sets, even below 17." with:

> Balance at three distances implies balance at distances one and two, and the source reports (p. 949) an exhaustive search showing that this is impossible for orders two to five. We exclude no other order. In particular, orders 6 to 16 are not settled here.

**F2. Prior-work dismissal. README.md, "Prior work and limits".** Replace the paragraph starting "The supplied novelty audit" with:

> Aldred, Bailey, McKay and Wanless are the source of the order 17 example, the row development and the general theorem at distances one and two. [MathOverflow 457784](https://mathoverflow.net/questions/457784/eulerian-trails-in-complete-graphs) treats undirected edges and two-step endpoints. [Zhang, *Short k-radius sequences, k-difference sequences and universal cycles*](https://doi.org/10.1002/jcd.21711) cites the source and also introduces "k-difference" sequences. We could read only its abstract, so we cannot say how close that notion is to this problem. We found no earlier settlement in the sources we could read. **PRIOR.md** lists the searches and their limits, including incomplete citation coverage and blocked Zenodo queries. Priority is uncertain.

If the paper is read first, replace the two sentences about access with what it says.

**F3. The same dismissal in PRIOR.md.** Replace "[Short k-radius sequences](https://doi.org/10.1002/jcd.21711) concern a window." with:

> [Zhang, *Short k-radius sequences, k-difference sequences and universal cycles*](https://doi.org/10.1002/jcd.21711) concerns coverage within a window, and also introduces "k-difference" sequences. Only the abstract was read, so its overlap with this question is unresolved.

**F4. Say who did the work. README.md, directly under the title.** Insert:

> This result, its proof and its checks were produced by AI agents. No human mathematician has reviewed the proof.

**F5. README.md, "Trust and reproduction".** Replace the paragraph starting "**High confidence.**" with:

> **What has been checked.** The existence proofs for orders 17 to 33 and for the auxiliary circle at 27 are checked by the Lean 4.33.1 kernel. The multiplication lemma, and so the infinite family, has a written proof that is not formalized. Its finite inputs are checked in Python and again in Lean, by programs written by the same AI agent. A separate AI agent checked the written proof line by line and tested nine orders up to 10935 with its own program.

**F6. Broken file reference. README.md.** Replace "**faithfulness.md** explains the encoding." with:

> **lean/faithfulness.md** explains the encoding.

**F7. Internal terms.**

* README.md, "Short witnesses". Replace "The five rows for 18–22 came from the supplied scout work and were independently recovered and verified. The search here adds 23–33." with:
  > The rows for 18–33 were found by computer search and are new here as far as we know.
* proof.md, "Short certificates". Replace "and those at 18–22 were supplied by the scout." with:
  > and those at 18–33 were found by computer search.
* PRIOR.md, first paragraph. Replace the whole paragraph with:
  > Searches made on 22 December 2026 by AI agents. [Aldred, Bailey, McKay and Wanless](https://doi.org/10.1093/biomet/asu036) are the source of the row development, the two-distance solution and order 17 at three distances. We found no source that gives any other order, or a theorem implying the progression 243 mod 486. This is a search finding and does not establish priority.
* PRIOR.md. Replace "The audit also covered Bailey’s" with "We also checked Bailey’s"; "The earlier audit also searched deposits." with "An earlier search also covered deposits."; "## Fresh checks" with "## Databases and claim lists"; and "They do not repeat the entire scout crawl or inspect" with "They do not inspect".
* lean/faithfulness.md. Replace "Use Lean 4.33.1, the toolchain specified by the supplied formal-conjectures installation." with "Use Lean 4.33.1."


## Recommended fixes

**R1. README.md opening.** It answers "Yes" before the question is asked, and "least starting example" is unclear. Replace the first paragraph with:

> **Circular words balanced at distances one, two and three exist for every order from 18 through 33 and for every odd multiple of 243.** The infinite family is the residue class 243 modulo 486. It is built from two explicit circles on 27 letters.

**R2. proof.md theorem.** Add after the first sentence:

> Order 17 is due to Aldred, Bailey, McKay and Wanless.

**R3. PRIOR.md.** Add after the sentence on the Otago directory:

> Two slide sets by R. A. Bailey on this work ([one](https://webspace.maths.qmul.ac.uk/r.a.bailey/portbeam.pdf), [two](https://webspace.maths.qmul.ac.uk/r.a.bailey/circqhand.pdf)) discuss distances one and two only.

There are no gendered pronouns for real people. The conjectures are labelled unproved and their stated evidence matches rows.txt.

## Not checked

* The full text of doi 10.1002/jcd.21711 (HTTP 403).
* OpenAlex's citing list (HTTP 429), and the two missing Bailey files (404). I read the two available slide sets by text search only, so content held in images could be missed.
* The other citing papers were identified from index records, not read in full. I did not repeat the author's searches of Zenodo, DataCite, OEIS or the AI-claims sites.
* The search that found the rows (search/find.cpp) was not rerun. The rows are verified directly, so nothing depends on it.
* The infinite argument is checked by hand and by samples, not formally.

**Process note.** After the publisher's 403 I sent a command that included a second request for the same page. The permission system blocked it, and I stopped trying to get that paper.

## Files and reruns

From the project directory, using a scratch copy for the last command:

```sh
g++ -std=c++17 -O2 -o /path/to/scratch/bv audit-opus/build_verify.cpp
/path/to/scratch/bv . short 243 729 1215 1701 2187 6075 6561 8505 10935 bad:3 bad:9 bad:2
python3 audit-opus/lemma_check.py .
sh audit-opus/corrupt.sh /path/to/scratch/copy /path/to/scratch/bv
```

`corrupt.sh` needs a disposable copy on which `verify.sh lean` has already run. Logs: `build_verify.log`, `lemma_check.log`, `corrupt.log`. Checksums confirm the author's files are unchanged.
