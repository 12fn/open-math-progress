# Hostile audit: balanced starphene maximises Din's index at every h >= 3

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Auditor: Opus, 22 December 2026. Independent code, no imports from the author's folder.

## Verdict: SOUND WITH FIXES

I tried to break it and could not. I found no mathematical error, no missing case and no gap between the finite and analytic ranges. The fixes concern credit, scope wording and two weak spots in the test suite. None changes the theorem. The 17-minute run time is explained by the input: the exact star formula and the eventual version of the theorem were already in `base/`.

| Claim | Verdict |
|---|---|
| Unique maximiser is the balanced three-arm starphene for every h >= 3 | **SOUND** |
| h = 3 gives phenanthrene, 12057/26 | **SOUND** (also Din's Table 1) |
| Table values at h = 3, 4, 5 | **SOUND**, exact |
| Formula (12) | **SOUND**. Derivation re-done, 127 ordered triples exact |
| Comparison lemma (2), bound (3) | **SOUND** |
| At least two nodes excluded analytically for h >= 121 | **SOUND** |
| Unbalanced stars excluded analytically for h >= 118 | **SOUND** |
| Finite star range 6 <= h <= 117, 47,267 triples | **SOUND**, count and comparisons reproduced |
| Finite multi-node range 6 <= h <= 120, recurrence (13) | **SOUND**, covers all trees and lengths |
| "Same rule for abstract trees of hexagons" | **SOUND** |
| Growth 32h^5/243 + O(h^4) | **SOUND**. It also follows from (2) here |
| Answers the maximum question in Din section 8(1) | **SOUND**, for that half of item (1) only (fix 2) |
| No earlier all-size solution | **NOT ESTABLISHED**, and the author says so. One web search by me found nothing |

## 1. Question and definition (read in Din's PDF)

- The PDF hash matches the one recorded in `base/audit/paper-sha256.txt`.
- Item (1) on p. 586 reads "Resolve Open Problem 1; identify the maximum of RKf_p over B_h." The quotation is fair.
- Section 7 (p. 584) defines B_h as the catacondensed benzenoid graphs with h hexagons. It is not all benzenoids. Page 585 explicitly has angular and branched members in mind, so trees are the right class.
- Din does not say whether non-planar helicene-type systems count. The theorem covers both readings, because the upper bound holds for abstract trees and the winner is a lattice graph.
- Definitions 1 and 3 (pp. 565, 567) match: conductance = fraction of perfect matchings containing the edge, sum over unordered pairs.
- Din states no conjecture for the maximum. Din says the data "do not determine a unique extremal family". The result answers a question. It does not prove a conjecture of Din's.

## 2. Line-by-line reading

**Section 1.** Correct: segment count E = q + b3 + 1, side sizes 4t + 2, ratios R_i <= k_i + 1, join resistance 1 + R1R2R3, rung resistance U, rail formula (1), U <= k + 2. `lemma.py` checks the segment data, U, rail symmetry and the join bound edge by edge against real matching counts on every tree with h <= 9.

**Comparison lemma (2).** This is where I expected trouble.
- Lower bound: forcing equal voltage in each column gives a cactus of paths and triangles. Costs 2C/3 per separating triangle and d(n-d)/2p per path step are right.
- Upper bound: the square completion on joins has the right direction. The mixed term cancels under the row swap, and sum zz^T = 2nI.
- The load differences 1/3, 1/3, 2/3 are right, and they give exactly (W_i + W_j + 4W_r)/36.
- Doubling W is needed only when two nodes share a rung, and it is applied there.

**Section 3.** Correct: superadditivity of (k+2)H_k, concentration of excess on one node, AM-GM with sum H+4-q for turns and branches, step (5), and the three residue classes for M*. The final inequality at H = 120 uses 95.5% of the available room and improves after that.

**Section 4.** I re-derived (6), the second difference, (7), (8), (9), (10) and (11).
- Tight constants at m = 120: P* >= 26/5 m^2 uses 99.98% of the room, the near-balance trace bound 99.8%, V <= m^2/289 97.7%, the final near-balance line 96.3%.
- All remain valid for larger m, because each side divided by the leading power is monotone.
- Zero arms (x = 1) are covered in (7), (9) and both variance cases.

**Threshold arithmetic.** H = h-1 and m = h+2. So H >= 120 is h >= 121, and m >= 120 is h >= 118. Finite ranges end at 120 and 117. h = 3, 4, 5 are done directly. No hole.

**Recurrence (13).**
- Every tree with q >= 2 has an internal segment, and cutting it gives one listed split.
- A turn is the option v = 0. Every mass split and every segment length is looped over.
- The rail charge is the same from both ends, so the cut direction does not matter.
- Integer widths are safe.

**Use of `base/`.** The proof relies only on formula (1)-(3) of `base/proof.md`, re-derived in section 5 and checked by me. The non-effective argument in `base/maximum.md` is not used for the theorem.

## 3. Independent computations

| Script | What it does | Result |
|---|---|---|
| `exhaustive.py` | All catafusenes from scratch, exact rationals, bond orders from a biadjacency inverse, checked by brute-force matching enumeration for h <= 6 | h = 3 to **10** (2, 5, 12, 37, 123, 446, 1689, 6693 systems). Balanced star wins every time, with no tie |
| `formula12.py` | (12) coded from the text against the exact index | Equal on 124 small ordered triples and the balanced ones at h = 12, 15, 20 |
| `lemma.py` | Each step of (1)-(3), (9) and the charges, on every tree with h <= 9 and random trees with 12 <= h <= 22. Exact to h = 7, floating point for the index above | All hold. **The largest charge found by listing trees equals the author's table exactly at h = 6, 7, 8, 9** |
| `dp3.cpp` | Third version of the recurrence, rooted at a leaf segment, 128-bit | Equals `bounds.txt` at all 115 sizes |
| `overlap.py` | Same bound for h = 121 to 126, inside the analytic range | Still below the balanced value (ratio 0.977) |
| `starbound.py` | Star bound re-coded, floating point, m = 8 to 140 | 47,267 triples below m = 120, all strict. Continues to hold to m = 140 |
| `constants.py` | Every displayed inequality of sections 3 and 4, exact, on a grid from the thresholds up | All hold |
| `big.cpp` star | Every star with 5 <= h <= 60, generic linear algebra | Balanced wins. Runner-up ratio at most 0.997 |
| `big.cpp` two | Every two-node system with 5 <= h <= 32, and h = 40 | Best is at most 0.90 of the balanced value |
| `big.cpp` climb | Hill climbing from random and two-branch starts, h = 10, 15, 20, 25, 30, 40, 60,000 graphs each | Nothing beats the balanced star. 13 to 24 of 24 climbs end exactly on it |

## 4. Rerun and mutation tests

`run.sh` and `audit.py` both pass in a scratch copy with the logged output (`rerun.log`). Results are in `mutate.log`. The mutants that survived:

- **Two star-bound mutants survive.** Replacing 2/3 by 3/5 in the main cost, or dropping L, leaves `check.py` passing. A bound that is wrongly too small is never compared with a true index. The formula is correct (`starbound.py`), but their suite would not notice if it were not (fix 4).
- **Skipping all triples with x = 1 survives.** The count 47,267 is printed but never asserted. My count agrees with it (fix 4).
- **Removing the k = 1 doubling leaves the table byte-identical**, because the maximum never uses such a segment. Neither author check exercises that term. My tree-by-tree comparison does.
- **Dropping k = 1 from the final cut also leaves the table identical.** The best tree has a longer internal segment to cut.
- **"Wrong matching count" in `small.py` is an equivalent mutant.** Scaling all counts by 2 cancels.
- The control edit survives, as it should.

## 5. Fixes (exact text)

**Fix 1, credit (required).** `proof.md` and `README.md` name no source for the star's matching count and bond orders. Add at the end of section 1 of `proof.md`:

> For stars, the matching count $M=1+(a+1)(b+1)(c+1)$ and the perimeter bond frequencies are known. See Fowler, Myrvold, Jenkinson and Bird, [*Perimeter ring currents in benzenoids from Pauling bond orders*, §7(iii)](https://eprints.whiterose.ac.uk/id/eprint/117226/1/AcceptedMs.pdf#page=7), PCCP 18 (2016), 11756–11764, and Chou, Li and Witek, [MATCH 68 (2012), 31–64, eq. (22)](https://match.pmf.kg.ac.rs/electronic_versions/Match68/n1/match68n1_31-64.pdf#page=9), who credit earlier counts. We claim no novelty for these.

**Fix 2, scope (required).** In `README.md`, replace the sentence beginning "**DONE.** [Proof with exact finite checks]" with:

> **Theorem, with a computer-assisted finite part.** [The proof](../proof.md) answers the maximum question in [Din, MATCH 97, §8(1), p. 586](https://match.pmf.kg.ac.rs/electronic_versions/Match97/n2/match97n2_561-588.pdf#page=26), "identify the maximum of $\mathrm{RKf}_p$ over $\mathcal B_h$", where $\mathcal B_h$ is the family of catacondensed benzenoids with $h$ hexagons. The other half of §8(1), Din's linear-acene minimum, is [false, already at $h=4$](../../resonance-kirchhoff-din-open-problem-1/README.md), and the true minimum is not determined here. Benzenoids with internal vertices are outside the question and outside this theorem.

Keep the following sentence, "For the uniform perfect-matching probabilities ...", unchanged.

**Fix 3, what is new, and "exact maximum" (required).** In `README.md`, replace "The exact maximum is (12) of [the proof](../proof.md) at these lengths, equivalently the second return value of [base/formula.py](../base/formula.py) at that triple. It grows as $32h^5/243+O(h^4)$ as in [the earlier asymptotic theorem](../../resonance-kirchhoff-din-open-problem-1/maximum.md)." with:

> The exact maximum is (12) of [the proof](../proof.md) at these lengths, equivalently the second return value of [base/formula.py](../base/formula.py) at that triple. This is a finite expression in ladder sums and inverse-matrix entries, evaluated by a short recurrence. It is not a closed form in $h$. It grows as $32h^5/243+O(h^4)$. We [released the same maximiser for all sufficiently large $h$](../../resonance-kirchhoff-din-open-problem-1/maximum.md), without a threshold, on 21 December 2026. New here are the explicit cutoffs and the finite check, which together give every $h\ge3$.

**Fix 4, test gap (recommended).** In `check.py`, make the star bound face true values. After `assert upper < winner[m-2], (x,y,z,upper)` add:

```python
                if m <= 24:
                    assert star(x-1,y-1,z-1)[1] <= upper, ('bound below true value',x,y,z)
```

At the end of the same function, before its `print`, add:

```python
    assert total == 47267
```

I tested the first addition in a scratch copy. It passes, and it catches both wrong-bound mutants.

In `README.md`, replace "The second computation reproduces" with:

> No automatic check here compares the multiple-node bounds with true index values. That was done separately in [the audit](AUDIT.md) for every tree with at most nine rings. The second computation reproduces

**Fix 5, helicenes (recommended).** In `proof.md`, after "Our upper bounds also allow abstract gluings along such a tree with no additional identifications." add:

> So the theorem holds whether or not helicene-type systems, which overlap when drawn on the lattice, are counted in $\mathcal B_h$.

**Fix 6, sharper constant (optional).** In (5) the constant 14 can be 2. No change is needed.

**Fix 7, stale label (before any release).** `TARGET.md` still carries "TAKEN" for this problem. That label refers to our own 21 December release. Leave `TARGET.md`, `CHECKPOINT.md` and `ESCALATION.md` out of a public folder, and remove the links to `TARGET.md` in `PRIOR.md`.

## 6. Not checked

- The analytic part is a human-style reading plus numerical tests of each inequality. It is not formalised.
- Beyond h = 10 no exhaustive true-index search was done. That range rests on the proof and the bound table. The larger searches are floating point.
- Priority. I ran one web search, did not repeat the author's searches, and did not use the GitHub API.
- The Fowler and Chou-Li-Witek page references are taken from `base/`. I did not reopen those papers.
- The Lean files in `base/` were not rebuilt. They do not cover this theorem.

## 7. Rerun

    python3 exhaustive.py 10; python3 lemma.py 9; python3 formula12.py; python3 constants.py; python3 starbound.py
    g++ -std=c++17 -O3 dp3.cpp -o /tmp/dp3 && /tmp/dp3 $(seq 6 126) > dp3.log && python3 overlap.py
    g++ -std=c++17 -O3 -include array big.cpp -o /tmp/big && /tmp/big star 5 60 && /tmp/big two 5 32 && /tmp/big two 40 40 && /tmp/big climb 20 20 24 2500
    bash mutate.sh COPY_OF_FOLDER WORKDIR
