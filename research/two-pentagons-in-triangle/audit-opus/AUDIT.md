# Adversarial audit: two free-size regular pentagons in a unit equilateral triangle

**Verdict: SOUND.**

The claimed optimum is M = (3q³+11q²−11q−38)/10 with q = 2cos(π/15), which is 0.503951163145168169… I couldn't beat it. The witness checks out to 60 digits in plain Cartesian coordinates. Every logical step of the upper-bound proof checks out. A dense independent evaluation of the key inequality (1) has no violations, and the Lean development replays cleanly with only the standard axioms.

## What I did (code in this folder)

1. **Construction (`construct.py`, mpmath at 60 digits, Cartesian triangle).** I built pentagon A = (V₂+V₃)/2 and pentagon B = yV₁+(0,0,1−y), with y = K−q/2, from the §2 table.
   - All five sides of each are equal, and all diagonal/side ratios equal φ to 20 digits, so both are regular.
   - Sides are 0.36011361198391… and 0.14383755116125…, and they sum to M with an error of 1e−61.
   - All barycentric coordinates are ≥ 0, so both are contained; each touches walls.
   - The separating-axis gap is 0 up to 1e−62, so the pentagons touch with disjoint interiors.
   - The level functional u₂+Tu₁ has max over A equal to min over B (0.70448853…), as §5 says.
   - The `D·K = M` identity holds.
2. **Parameterization (`ineq_check.py`).** At 2001 values of z in each of the 3 sectors:
   - Each reference pentagon F_s(z) is regular, with side exactly D·d(z) (error 1e−14).
   - It touches all three walls (min coordinate 0 per wall).
   - Its first-edge angle covers all of [0°, 72°) with no gap larger than 0.012°. This is the §2 orientation coverage claim.
3. **Inequality (1), checked densely without the certificate's corner or chord machinery.** On a 2001×2001 (z,t) grid for each sector:
   - min[P − (1+(d_A−K)R(t))] = +8.3e−6, tight only near the equality point z=½, t=T.
   - min[Q − d_B R(t)] = −1.4e−15, which is float round-off at the tight contacts (14 exact zeros are claimed).

   So (1) holds independently of the 21-rectangle certificate. The sweep's exact checker `check.py` also passes (21 rectangles, 84 corners, 14 tight).
4. **§3–§4 logic, checked line by line.**
   - The separation step: weak separation by a nonconstant affine functional is equivalent to disjoint interiors.
   - The normalization: vertex levels 0,t,1, then relabel by a triangle isometry and re-list the pentagon counterclockwise.
   - The budget xP+yQ ≤ 1. Its necessity follows from offsets ≥ 0; its sufficiency comes from the explicit offsets.
   - The WLOG P·d_B ≤ Q·d_A. Negation plus the coordinate swap 0↔2 sends t→1−t and exchanges roles, so P′ = Q and Q′ = P, and one of the two orientations satisfies the ordering.
   - The four-line chain Q(x d_A + y d_B) ≤ QK. Each step uses exactly the stated facts: the budget, x ≤ 1 with a nonnegative coefficient, (1A), then (1B) with K > 1 ≥ d_A.

   No error found.
5. **Global numerical attack (`lpsearch.py`).** For fixed rotations θ₁, θ₂ and separator direction φ, maximizing s₁+s₂ is an exact LP in (s₁, s₂, c₁, c₂, λ): containment and separation are linear in these. I used two search strategies.
   - **Grids with the separating-axis reduction.** The separator was restricted to the 20 edge normals of the two pentagons, which loses nothing for convex polygons. On the aligned 0.5° grid (20,736 rotation pairs, 414,720 LPs) the best value was 0.503951163145168 at θ = (54°, 18°), equal to M to 15 digits. On an offset 0.5° grid the best was 0.503824 < M.
   - **Refinements and searches without the reduction:**
     - Nelder–Mead refinement of 40 grid starts.
     - 100,000 random (θ₁, θ₂, φ) LPs with free φ.
     - 200 random-start 3-angle Nelder–Mead runs with free φ.

     Results are in `lpsearch_out.txt` and summarized below.
6. **Lean replay.** I built all 12 modules in a scratch copy, since deleted. Exit status was 0. Every printed theorem, including `pentagons_in_triangle`, `solved` and `sharp`, depends only on `propext, Classical.choice, Quot.sound`, and there is no `sorry` or `native_decide`. `Possible` (Edges.lean) faithfully encodes two regular pentagons:
   - The pentagons are given by barycentric vertices, all inside the triangle.
   - Each has a positive first edge and a 72° edge recurrence. I re-derived the quarter-turn matrix in the 60° basis; the basis orientation is counterclockwise.
   - The separator is weak and nonconstant, and the objective is the sum of the first edge lengths.

## Numerical results (global optimisation)

All values below are from `lpsearch_out.txt`, `lpsearch_out_run1.txt` and `tight.py`. M = 0.503951163145168.

| Search | Best s₁+s₂ | Excess over M |
|---|---|---|
| Aligned 0.5° grid, SAT-reduced φ (414,720 LPs) | 0.503951163145168 at θ=(54°,18°) | 0 (to 1e−15) |
| Offset 0.5° grid, SAT-reduced φ | 0.503824230884 | −1.3e−4 |
| Nelder–Mead from 40 grid starts (default HiGHS tol 1e−7) | 0.503951181 at (66°,30°) | +1.8e−8 |
| 100,000 random (θ₁,θ₂,φ) LPs, free φ | 0.503588727 | −3.6e−4 |
| 200 random-start free 3-angle Nelder–Mead | 0.503951179 | +1.6e−8 |
| Same suspicious points re-solved at tolerance 1e−10 (violation ≤ 4e−16) | 0.5039511631451683 | ≤ +1.1e−16 |
| Tight-tolerance Nelder–Mead around (66°,30°) | 0.50395116320 | +5.6e−11, with constraint violation exactly 1.0e−10 = solver tolerance |

The apparent excesses all come from LP feasibility tolerance. At (66°, 30°), the pair (54°, 18°) rotated by 120°, which is the same packing, the excess drops from 1.8e−8 to ≤ 1e−16 when the LP is solved to feasibility ≤ 4e−16. With tolerance 1e−10, the residual excess of 5.6e−11 sits exactly at the 1e−10 violation the solver is allowed. Every local maximum that the multistart searches find is the claimed packing or one of its symmetric images. No competing configuration came within 1e−5. The independent barycentric-model grid in `ineq_check.py` also tops out below M: 0.5039054 on a 121-orientation grid.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | proof.md §3, disjoint interiors ⇔ weak separation | Minor | The shrink-and-limit argument is correct but terse. This dictionary, and the reading of the barycentric metric and turn as Euclidean, are outside Lean (faithfulness.md says so). Both are standard; I re-derived the rotation matrix. |
| 2 | proof.md §2, "the recurrence forces the pentagon to have vertices xF_{si}(z)+o" | Minor (expository) | This needs the observation that a regular pentagon is determined up to translation by its first directed edge, and that the edge direction is in the cone of E_{si}, E_{s+1,i} with the correct length scaling x·D·d(z). That is true and verified numerically (item 2), but stated quickly. |
| 3 | RESULT.md "No uniqueness" | Note | Correctly disclaimed. The LP search found the optimum only at the witness orientations, up to symmetry. |
| 4 | Novelty | Note | The value matches Friedman's displayed record .50395+ (Viquerat, June 2026). What's new is the proof of optimality, not the packing. I couldn't verify priority (no network). |

## Bottom line

The upper bound and the matching construction are both correct. Brute-force LP optimisation over all rotations and separators reaches M and never exceeds it beyond LP tolerance.
