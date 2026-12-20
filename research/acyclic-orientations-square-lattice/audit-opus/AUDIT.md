# Referee audit: α₀(sq) < 3 (single-source acyclic orientations of the square lattice)

**Verdict: SOUND.** It has only cosmetic wording gaps, none of which affect correctness.

Both claims hold: the elementary bound a₀(P_m □ P_n) ≤ 79^(⌊m/2⌋⌊n/2⌋), hence α₀(sq) ≤ 79^(1/4) ≈ 2.9813 < 3, and the certificate bound α₀(sq) ≤ 930550^(1/13) = 2.8782852 < 2.87829. I re-derived each proof step and brute-forced the definitions in C. I also wrote my own transfer matrix (validated against the brute force) and used it to **re-verify the entire 41,835-state certificate**, not a sample. None of the folder's checker code was used. My code is in this directory.

Auditor: Claude Opus 5.5 (adversarial referee), 2026-12-19.

## 1. Definitions vs Chang–Shrock (arXiv:1810.07357v1)

I checked these against the local copy `math-work/scouts/J-statphys/papers/1810.07357.txt`:

- **pp. 3–4:** a₀(G) is the number of acyclic orientations in which a *pre-chosen* vertex vᵢ is a source and is the only source. It is root-independent, and a₀ = T(G,1,0) = (−1)^{n−1} P_r(G,0) (eqs. 1.4–1.5).
- **(1.11) and (3.2):** α₀ = lim a₀^{1/n}, with n the number of vertices, taken via strips with BCy free or cyl.
- **p. 24:** (4.12) is α₀(Λ) < α₀,u,w(Λ), and (4.19) is α₀,u,w(sq) = 3. Both are quoted correctly in RESULT.md and proof.md. The paper presents (4.12) as a **conjecture** ("We conjecture that …"), so proving α₀(sq) < 3 settles it for Λ = sq.
- The previous rigorous bound quoted by Chang–Shrock is Merino–Welsh, α₀(sq) ≤ 3.21 (eq. 3.8). The new bounds are strictly better, and nothing in the paper already gives a value below 3.

The folder's definition matches: a unique **prescribed** source.

## 2. The short proof, line by line

| Step | Claim | Check |
|---|---|---|
| Lemma 1 | Acyclic orientations modulo source-to-sink flips correspond bijectively to forward-count systems on closed walks. Each class contains exactly one orientation whose unique source is r. | Classical (Pretzel / Gioan). The termination argument is correct: r never flips, and between two flips of x each neighbour flips, so x flips at most dist(r,x) times. The uniqueness argument is correct: both orientations with unique source r make every vertex reachable from r, and the potential is monotone in opposite directions along their arrows, so it is constant. |
| Lemma 2 | On a planar grid the face (unit-square) counts determine every closed-walk count, so a₀ = #distinct face-count vectors over **all** acyclic orientations. | The unit squares form a cycle-space basis, and d is additive, so this is correct. **Brute-force confirmed:** #distinct face vectors equals a₀ on 2×2, 2×3, 3×3, 3×4, 2×6, 3×5 and 4×4 (see §3). |
| Block injection | Partition the faces into blocks. The global vector restricted to a block is realised by the restricted orientation, which is still acyclic, so #vectors ≤ ∏ B(block). | Correct. Only restriction is used, not gluing, so shared boundary edges are harmless. |
| Why 79 | Each face count is in {1,2,3}, because 0 or 4 would make a directed 4-cycle. In a 2×2-face block the 4 internal edges each appear in two faces with opposite counterclockwise sense, contributing exactly 1 each. So Σ = 4 + rim count, and the 8-cycle rim has count in [1,7]. That forbids Σ = 4 (all 1s) and Σ = 12 (all 3s), leaving 3⁴ − 2 = 79. | Correct. **Tight:** brute force gives a₀(3×3) = 79, and all 79 patterns occur. |
| Padding | Pad the (m−1)×(n−1) face array to even size. The number of blocks is ⌈(m−1)/2⌉⌈(n−1)/2⌉ = ⌊m/2⌋⌊n/2⌋. | Correct. See issue B1 on the wording. |
| Limit | B(m,n)^{1/(mn)} ≤ 79^{⌊m/2⌋⌊n/2⌋/(mn)} ≤ 79^{1/4}. This holds for **every** finite free rectangle, so for any order of limits. | Correct. 79^{1/4} = 2.98131 < 3. |
| Limits exist / BCs (§3) | Superadditivity holds by joining two rectangles with all cross edges directed into the second, which kills its root as a source. Periodic BCs cost at most (m−1)^n(n−1)^m by extra cycle counts. | Correct, and only needed for "the limit exists". The upper bound already holds for the limsup. |

"Submultiplicativity/gluing": the upper bound needs **no** gluing. It is an injection into a product of local alphabets. Gluing (superadditivity) is used only for existence of the limit, and that argument is right.

## 3. Brute force of the definitions (`brute.c`: all 2^E orientations, Kahn acyclicity)

| grid | E | acyclic | a₀ (root 0) | a₀ (other root) | distinct face vectors | 79^{⌊m/2⌋⌊n/2⌋} |
|---|---|---|---|---|---|---|
| 2×2 | 4 | 14 | 3 | 3 | 3 | 79 |
| 2×3 | 7 | 98 | 9 | 9 | 9 | 79 |
| 3×3 | 12 | 2398 | **79** | 79 | 79 | 79 |
| 3×4 | 17 | 58670 | 691 | 691 | 691 | 6241 |
| 2×6 | 16 | 33614 | 243 | 243 | 243 | 493039 |
| 3×5 | 22 | 1435414 | 6041 | 6041 | 6041 | 6241 |
| 4×4 | 24 | 5015972 | 17493 | 17493 | 17493 | 38950081 |

The bound was also checked with my transfer matrix (`xfer.py`, which matches every brute-force value above) for all 2 ≤ m ≤ 6 and m ≤ n ≤ 10 (to 7 when m = 6). There were **0 violations**. The tightest cases are 3×3 (79 vs 79) and 3×5 (6041 vs 6241). Root independence and m↔n symmetry hold in every case.

## 4. The 930550 certificate

**What it is:** a positive integer vector v on 41,835 set partitions of the 14 sites of a row (restricted-growth words). It satisfies e_* ≤ v and Tv ≤ R·v with R = 930550, where T is the row-to-row deletion–contraction transfer for a₀ = T(G,1,0) on width-14 strips. T and D are nonnegative, so F_L = B(14,L) = D T^{L−1} e_* ≤ (Dv) R^{L−1}. Lemma 2 with strips of 13 face columns gives B(13j+1, L) ≤ F_L^j, and hence α₀ ≤ R^{1/13}.

**My verification:**
- I wrote my own transfer (`xfer.py`). The state is the partition of the current row with the row's horizontal edges pending. Each edge is deleted or contracted, and loops kill the state. Each old site is forgotten after its vertical edge, and a stranded singleton block kills the state. States with adjacent equal sites are dropped.
- I validated it against brute force: F(w,L) reproduces 3, 9, 79, 691, 243, 6041 and 17493 above, including both orientations of each grid.
- I ran it on the **whole** certificate (`cert.py`, 68 s, 1 core, under a 6G scope). Every word is canonical and the coordinates are distinct and positive. The all-singleton state has weight ≥ 1. The intermediate has 2,674,440 states, and the output support is 41,835 states, all inside the listed support. **0 violations of Tv ≤ Rv.** max (Tv)_p / v_p = 930549.491, which is just under R.
- Exact integer check: 930550·10^65 < 287829^13 is true. R^{1/13} = 2.8782852.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| B1 | proof.md §2, "The same exclusions hold in any block meeting the padding" | Cosmetic | This is imprecise: a padded block cannot be all-1s or all-3s anyway. The bound still holds trivially, because a block with k ≤ 2 real faces has at most 3^k ≤ 9 < 79 patterns. It should say that instead. |
| B2 | proof.md §1, the convention that A on disconnected graphs is the product of component counts, versus 0 in §4 | Cosmetic | There are two conventions for the same symbol. Each is flagged locally, and neither is misused. |
| B3 | RESULT.md "Why the bound is strict" | Cosmetic | This says 79 is the alphabet size. It is also exactly a₀(3×3) (verified), which the text implies but should state. |
| B4 | Lean files, C++ `strip.cpp`, `signed.py` | Not audited | I bypassed them with an independent full re-verification, so this is not needed for the verdict. |
| B5 | Novelty | Info | Chang–Shrock list Merino–Welsh 3.21 as the prior rigorous upper bound. I did not do a literature search beyond that, and the zenodo hit in `sources/metadata.log` concerns α, not α₀. |

No step is wrong. The constant-free bound α₀(sq) ≤ 79^{1/4} < 3 is a complete, short and correct proof of Chang–Shrock's conjectured (4.12) at Λ = sq.

## Reproduce

```sh
cd audit-opus
gcc -O2 -o brute brute.c && for g in "3 3 4" "3 5 7" "4 4 5"; do ./brute $g; done
python3 xfer.py                                                # validation table
systemd-run --user --scope -q -p MemoryMax=6G python3 cert.py  # full certificate check, ~70 s, fits in the 6G scope
```
