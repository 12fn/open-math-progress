# Adversarial audit: no linear [22,4,17] code over GF(7)

**Verdict: SOUND.** It is a computer-assisted proof. I could not break it, and an independent re-derivation of every finite step, written from proof.md only, reproduces the exclusion.

Auditor: Opus, 2026-12-19. Scope: RESULT.md, proof.md, check.cpp, single.cpp, cert/*, lean/*, PRIOR.md. Everything I wrote is in this folder. No network was used, so citations were checked only for arithmetic and internal consistency (see I-5).

## 1. Line-by-line check of the reduction

| Step | Claim | Audit |
|---|---|---|
| §1 | weight ≥17 means ≤5 columns on every hyperplane | Correct: 22−17=5 zeros. |
| §1 | pencil count 8t+(22−t) ≤ 40, so t ≤ 2 | Correct (7t ≤ 18). This rules out zero columns, proportional columns and collinear triples, so the columns form a 22-cap in PG(3,7) with ≤5 points per plane. |
| §2 | projection from a column P is 21 distinct points with ≤4 per line | Correct. Two points collide only if they are collinear with P. Lines of the quotient are planes through P. |
| §2 | about O: groups have ≤3 points, sum 20, deficits sum 4; (1) is exactly the condition on lines missing O | Correct. Each line missing O meets each line through O exactly once. |
| §2 | direction normalisation to 5 shapes | Correct. Deficit partitions 3+1, 2+2, 2+1+1 and 1+1+1+1 give one orbit each under the 3-transitive PGL(2,7), except 1+1+1+1, which splits into the 2 cross-ratio orbits ({2,4,6} and {3,5}). That makes 5 shapes. **Independently confirmed** (Part B below): all 322 size vectors reach one of the 5 listed shapes. |
| §2 | height normalisation h ↦ αh+βU+γV, forcing 0,1 ∈ H_0 and 0 ∈ H_∞ | Correct. It fixes O and every direction line, and the parameter count is right. |
| §3 | lift to P=(0,0,0,1), Q=(0,0,1,0); X has the same direction sizes; x ↦ αx+βu+γv puts X in the catalogue of that same shape | Correct. P and Q are fixed projectively and Y is unchanged. The x values in a group are distinct because two columns with the same direction and the same x are collinear with Q. Using a column Q other than the original O is legitimate. |
| §3 | test 1 (collinear triple in one group) and test 2 (planes missing P and Q, ≤5) | These are only necessary conditions. That is all an exclusion needs. Planes through P or Q are already satisfied by Y, by X and by the group sizes. |
| §4 | least-threshold certificate | Minimality is extra integrity checking. Only "E_6 false for every pair" is logically needed. |
| §5 | alternative normalisation (basis heights 0, then scale to 1) | Correct. The second point of group 0 must have nonzero height, otherwise O and the first two points of group 0 are collinear. 3-subsets of F_7 under AGL(1,7) split into orbits of sizes 21 (APs) and 14, which confirms "{0,1,2} or {0,1,3}". |
| §6 | zero padding | Correct, and redundant anyway: Griesmer already gives n ≥ g_7(4,17) = 17+3+1+1 = 22, so lengths <22 are excluded outright. |

No code escapes the classification. Every code gives a 22-cap with ≤5 points per plane. Any column P and any projected point O then lead to a catalogue word of one of the 5 shapes, which is a projective image of one of the 66 representatives. Every lift of every representative is excluded.

## 2. Independent re-derivation (my own code, sharing nothing with check.cpp, single.cpp or search.cpp)

`indep.cpp` (log `indep.log`, 4m19s, 1 core, <20 MB) reads **only the 66 representative words** from cert/cover. It ignores the matrices, the header count and cert/lift.

- **A.** All 66 representatives are (21,4)-arcs in PG(2,7). It checks all 57 lines and distinctness.
- **B.** Every one of the 322 size vectors (entries ≤3, sum 20) maps to one of the 5 shapes under GL(2,7).
- **C.** It builds its own DFS catalogue for each shape and reproduces exactly 16,056 / 17,757 / 20,016 / 22,140 / 25,290 words, 101,259 in total. Each word is re-verified as an arc.
- **D (coverage, without trusting the cover matrices).** For every representative R and every choice of origin O′ ∈ R, it applies **all** 98,784 elements of Stab(O) after a fixed map O′ → (0,0,1), and keeps the images that are normalised and have one of the 5 shapes. Result: 101,259 distinct images, equal to the catalogue (0 missing, 0 extra). *Mutation:* dropping representative 0, 40 or 65 leaves 2,664, 2,052 or 522 words uncovered, so the cover check has teeth.
- **E (exclusion by a third method).** For each representative it sets the heights to 0 on a noncollinear basis triple, sets the height of a fourth point to 0 or 1, and runs an MRV DFS over the other 17 heights. The only constraint is ≤5 lifted points on each of the 343 planes missing P (no collinearity bans). It visited 410M nodes and found **0 lifts**. This is a different normalisation and a different pruning rule from both of the author's checkers.
- **Positive controls for E** (`liftctl.cpp`, `control_gen.py`, `control_tight.py`). Random 22-point configurations with bound = their true maximum (8–9) are found 3/3 times. A tight control uses the real [23,4,17]_7 witness: drop a column, project from another, bound 6. It is found 3/3 times. So the search is not vacuously failing.

`sample_check.py` covers the author's certificates directly. It replays 40,000 random cover rows (matrix nonsingular, image equals the listed word), with 0 bad rows. It also replays 4,042 random lift pairs, including all 42 at threshold 4, against the least-threshold condition (E_k false and E_{k−1} true), using my own implementation of §3–4. 0 were bad. Line lengths in cert/lift match the catalogue sizes for each shape.

The author's own checkers, compiled into the scratchpad and run read-only, reproduce `ACCEPT`, "independent planar coverage OK" and "direct height exclusion OK" (`their_checkers.log`). `sha256sum -c SHA256SUMS` passes.

## 3. Bounds and witness

- Griesmer: g_7(4,17) = 22 and g_7(4,16) = 21. `witness_check.py` recomputes both.
- cert/G: I independently enumerated all 2,400 messages. The length-23 code has minimum weight 17, with weights 17..23 = 228, 360, 534, 540, 300, 342, 96 (this matches RESULT). The length-22 prefix has minimum weight 16, and both have dimension 4. So [22,4,16]_7 and [23,4,17]_7 exist, which settles d_7(22,4)=16 and n_7(4,17)=23 given the exclusion.

## 4. Issues

| ID | Location | Severity | Issue |
|---|---|---|---|
| I-1 | RESULT.md "Trust boundary", lean/faithfulness.md | Minor (disclosed) | The upper bound is not kernel-checked. `Seven.answer` takes `NoLift` as a hypothesis. This is honestly stated. I checked that the `Lift` predicate encodes the full hyperplane bound with P and Q as the leading columns, and `toLift` / `exclusion` are faithful. I did not re-run Lean. |
| I-2 | RESULT.md item 3 "alternative verification" | Minor | Both author checkers were written in the same run by the same agent and share the representative list. "Independent" here means separate code, not a separate author. My Parts C–E now supply an independent coverage and exclusion. |
| I-3 | proof.md §5, first paragraph | Cosmetic | The explanation of how 4 and 6 reduce to 2 and 5 reduces to 3 ("exchanging its role with 1") is terse to the point of being unclear. The claim itself is true (AGL(1,7) orbit sizes 21+14), and single.cpp also brute-forces it. |
| I-4 | proof.md §6, RESULT.md | Cosmetic | The zero-padding argument is correct but unnecessary, because the Griesmer bound already excludes n ≤ 21 at d ≥ 17. It would be worth one sentence saying so. |
| I-5 | RESULT.md, proof.md, PRIOR.md citations | Unverified (no network) | I could not confirm the Nomura–Maruta Table I row "17 22 0-1" or the codetables.de 16–17 interval offline. They are internally consistent: g=22, the interval [22,23], and the lower bound is supplied by the self-verified witness. Before publication, re-confirm the row against the PDF. Also do a literature check for general nonexistence theorems on Griesmer [g_q(4,d),4,d]_q codes and on m_5(3,7) or (n,5)-arcs in PG(3,7) that might already imply this. PRIOR.md searched but cannot exclude it. |
| I-6 | RESULT.md | None | The scope claim is exact: linear codes only, d_7(22,4)=16 and n_7(4,17)=23, with no nonlinear claim and no priority claim. It is not overstated. |

No Major or Critical issues found.

## Reproduce

```bash
S=<scratch>; g++ -std=c++17 -O3 indep.cpp -o $S/indep && $S/indep ../cert/cover      # ~4.5 min
g++ -std=c++17 -O3 liftctl.cpp -o $S/liftctl
python3 control_tight.py > $S/t.txt && $S/liftctl 6 < $S/t.txt                       # expect 3/3 lifts
python3 sample_check.py 4000 2026                                                     # cert sample replay
python3 witness_check.py ../cert/G
```
