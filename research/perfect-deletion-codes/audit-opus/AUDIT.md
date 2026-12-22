# Hostile audit: perfect deletion codes, lengths four and five

## Verdict: SOUND WITH FIXES

No fatal issue. One must-fix: a wrong word in the printed ten-word table in proof.md section 7. The correct word is in `cert/odd` and in Lean, so the theorem survives. The caveat on claim 1 is that I could not read Wei-Ge.

## Issues

### Must fix

**M1. proof.md line 149, the odd `d=2` ingredient, is false as printed.** The line reads

    0 0 6 0 2     8 6 6 4 0

The first word must be `0 0 6 8 5`, as in `cert/odd` line 9 and `oddWords` in lean/Parts.lean. The printed list covers (6,0) and (6,2) twice. It covers (0,2), which the text says is one of the seven missing edges. It also covers six arcs in one direction only: (0,2), (5,0), (5,6), (5,8), (8,0), (8,6). It is therefore not a symmetric collection and does not give `d=50-38-10=2`. This ingredient is used for every odd q with q = 2 mod 5, so as printed the proof fails for q = 7 mod 10.

The corrected list passes: no duplicates, 10 loops, 38 edges, degrees 6,6,8,...,8, and d=2.

No existing check catches this. ingredients.py and Lean both read their own copy of the list, never the proof's table. So the line "The finite tables and degree correction are independently checked in **ingredients.py**" is not true of the printed table. After the fix, compare the printed table with `cert/odd` mechanically.

### Optional

* **O1. proof.md line 74.** "Three occurrences give at least eight" is true of the word's *total* deficit, not of the tripled letter's own, whose minimum is 6. The previous sentence is about the letter alone, so this reads as a false claim. Suggested text: "Three occurrences give the word total deficit at least eight, with equality only if the other two positions are distinct singletons. Then three letters have positive deficit, which is impossible."
* **O2. proof.md line 162.** The spacing of "at least ten apart" is unnecessary. Every edge of the 20-point ingredient has an endpoint in residue 0 or 1 modulo 4, and those points are not in the zero construction. Distinct points suffice.
* **O3. Theorem A.** State beside the theorem that the exclusion of 14 and the attainment of 15 to 18 at q=9 rest on Wei-Ge alone. CGL leaves q=9 as a possible exception.
* **O4. exclude.cpp.** The author's program has no positive control at q=7 or 8 (`if(i>=7)continue;`). My second program now covers those two exclusions.

## Claim by claim

**1. Length four: the witnesses are correct; the completion is conditional on Wei-Ge.**
My checker deletes coordinates directly. 62 words on 19 letters cover 361 pairs once each. 196 words on 34 letters cover 1156 pairs once each. The histograms match the table. The 18 words on letters 24 to 33 are exactly CGL Lemma 7.3 shifted by 24.

Read in arXiv 1008.1343 and transcribed correctly: the definition (section 1), DU (Theorem 2.1), DL and Proposition 5.1, Theorem 2.3 with exceptions 13, 15, 19, 27, 34, Proposition 5.2, Lemmas 7.1 to 7.3, and Theorem 7.28 with its 19 possible exceptions. CGL gives the spectra at 4 and 6. At 9 it gives only the maximum, 19 (one below DU). My own search also found no code at (q,m) = (4,3) or (6,7), and found codes at (4,4), (6,6) and (6,8).

**Wei-Ge was not read.** The Academia link returned HTTP 403, and a further automated attempt was blocked by the session's permission policy, so I stopped. The abstract quotation, Theorem 1.4 and Lemma 3.1 are unchecked by me. My attempts to settle q=9 at sizes 14, 15, 16 and 19 by search timed out after 100 seconds each and show nothing.

**2. Theorem B part 1: sound after M1.**

* *Section 3, lower bound.* I enumerated all 52 equality patterns of five-letter words. Deficits are nonnegative. The only patterns with one or two positive letters and total at most eight are `01210` and `01201` (2 and 2, both loops owned) and `01203` and `01231` (1 and 1, one loop owned). The case analysis is exhaustive. Two letters can reach at most 4 in total, never 8.
* *Section 3, upper adjustment.* q(q-1)/2 is 1 mod 5 at residues 7 and 9. The single-unsaturated-vertex contradiction is correct.
* *Section 6.* BKLO Theorem 1.2 needs an F-divisible graph with minimum degree at least (1-1/t+eps)n and n large. It is quoted correctly and eps=1/(2t) works. The gadget has 71 edges and thirteen 11-cliques, pairwise edge-disjoint. The target loses degree 10 and each auxiliary vertex loses 20. The cap of 142 bars at most q/2 vertices, so the greedy choice works. The remaining edge count is divisible by 5 and even. Each ordered pair is covered once by the K_11 translates and by a K_5 listing with its reversal.
* *Section 7.* The identities for d, Q and the final size (Q+d)/5 are correct. I rebuilt every ingredient from the proof text. All pass on loops, multiplicity, symmetry, degree parity and d, except the table in M1. Gluing two copies of the d=5 ingredient to the zero construction (q=520) gives all loops, all degrees odd, no repeats and d=10.
* *Section 8.* The values of d_0, the joins [k,4k] and [3k,8k], the top value 5B(q)-Q and the step congruence are correct. Arithmetically the two ranges meet with no gap for every q from 79 to 5999, and linearly thereafter. This is not a threshold for the theorem. The number of letters left for the zero construction has the right parity, and the upper range leaves none.

**3. Theorem B part 2: sound.** All 31 witnesses pass. In exclude.cpp the first-word normalisation, the one-word-per-mask reduction and each prune are valid. The prune never fired on random subcollections of the real codes. My separate program uses a different branching rule and different symmetry breaking. It also finds no code at (4,2), (5,3), (6,4), (7,6) and (8,7), with 2,936,123 nodes for (7,6) and 8,445,129 for (8,7).

**4. Theorem B part 3: sound.** The group designs for u=7 and 9, read from the proof table, have the right differences. The affine-function expansion needs fields of order at least four, which holds. The formula carries from g to ug for u=5, 7, 9. The intervals 207-237 and 216-243 overlap. The power-of-five interval is correct, and the text rightly does not claim its left end is the minimum.

**5. Section 9: sound.** Ten words force ten distinct pairs per word, hence words xabcx. Each letter lies in three middle triples. The graph is cubic and every component is K_4, impossible on ten vertices. I checked the word-shape and link-triangle steps by enumeration and the rest by hand.

**6. Wording, credit and Lean.**

* "This completes the length-four spectrum for every alphabet size, using the published results below" is acceptable because of its qualifier. Keep the qualifier wherever the claim is repeated.
* The credits I could check against CGL are accurate, including that the maxima are Wang's apart from five possible orders. I did not read Wang, Mahmoodi or Bours.
* Lean: I ran check.sh on a copy and it exits 0. There is no `sorry`, added axiom or `native_decide`. Dependencies are within propext, Classical.choice and Quot.sound. `Perfect` states the definition correctly.
* `classification_of_previous` takes Wei-Ge as the hypothesis `PreviousResult`, and the text says so. I see no vacuity, provided Wei-Ge is as reported. `lowerFour` and `upperFour` match L_4 and U_4.
* Lean's `oddIngredient` proves the correct table, not the one printed in proof.md (see M1).

## Not checked

* The text of Wei-Ge, and so the inherited length-four cases, including q=9.
* The proof of the BKLO theorem, and the originals of Wang, Mahmoodi and Bours.
* The literature search in PRIOR_WORK.md. I did not repeat it.

## Files

* `verify_codes.py`: all 33 lists from the definition.
* `check_ingredients.py` and its log: ingredients rebuilt from the proof text, and the section 8 arithmetic.
* `sec3.py`: section 3 enumeration.
* `exclude2.cpp`, `ex576.log`, `ex587.log`: independent exclusions.
* `prune_and_ten.py`: prune test and section 9 local steps.

The author's `run.sh` also reproduced `logs/check.txt` exactly on a copy, which I then deleted.
