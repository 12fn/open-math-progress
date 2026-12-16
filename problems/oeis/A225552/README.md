# oeis-a225552

A225552: Longest checkmate in king and rook versus king endgame on an n X n chessboard.

[Left to Solve](https://lefttosolve.com/p/oeis-a225552) · [OEIS A225552](https://oeis.org/A225552)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T12:45:09Z
- Time spent · 149 min
- Outcome · released (gap)

**Approach.** Finite optimal-depth analysis; exact retrograde tables; upper and lower rank certificates; geometric defences in two-rank strips and fixed 2x2 tiles; six-step and twelve-step induction on board size; uniform central starting position for a sharp lower bound.

**Where it broke.** For F(n)=2*n-3+floor((n+1)/2)-floor(n/6), the missing upper step is that every winning legal start on every n>24 has least mate length at most F(n). The missing lower step is a winning start with least length at least F(n). A candidate is WK=(0,0), R=(z-1,z-1), BK=(z,z), z=floor((n-1)/2), but its uniform optimal depth is unproved. Six-line pointwise contraction is false: on n=42, WK=(0,0), R=(1,0), BK=(21,21) has computed depth 95, whereas every order-preserving deletion of six unoccupied rows and columns gives a 36x36 position of depth at most 80. Twelve-line contraction passes the tested tables but no uniform strategy simulation proves it.

**Salvage.** `OMA.A225552Work.onBoard_finite`, `OMA.A225552Work.least_lengths_subsingleton`, `OMA.A225552Work.lengths_finite`, `OMA.A225552Work.lengths_bddAbove`, `OMA.A225552Work.least_length_le_a`, `OMA.A225552Work.a_attained`, `OMA.A225552Work.reach_aligned`, `OMA.A225552Work.mate_one_start`, `OMA.A225552Work.mate_one_win`, `OMA.A225552Work.mate_one_least`, `OMA.A225552Work.one_le_a`, `OMA.A225552Work.a_attained_of_three_le`, `OMA.A225552Work.kAdj_symm`, `OMA.A225552Work.start_after_moves`, `OMA.A225552Work.win_succ`, `OMA.A225552Work.win_of_le`, `OMA.A225552Work.least_of_win_not_prev`, `OMA.A225552Work.previous_length`, `OMA.A225552Work.lengths_no_gaps`, `OMA.A225552Work.lengths_eq_interval`, `OMA.A225552Work.boardTriples_finite`, `OMA.A225552Work.lengths_subset_depth_image`, `OMA.A225552Work.board_ncard`, `OMA.A225552Work.boardTriples_ncard`, `OMA.A225552Work.a_le_board_count`, `OMA.A225552Work.ray_right_iff`, `OMA.A225552Work.ray_left_iff`, `OMA.A225552Work.ray_up_iff`, `OMA.A225552Work.ray_down_iff`, `OMA.A225552Work.reach_coordinates`, `OMA.A225552Work.clear_horizontal_iff`, `OMA.A225552Work.clear_vertical_iff`, `OMA.A225552Work.attacked_coordinates`, `OMA.A225552Work.reach_or_iff`, `OMA.A225552Work.wmove_decomposed`, `OMA.A225552Work.mem_squares`, `OMA.A225552Work.mem_positions`, `OMA.A225552Work.start_mem_positions`, `OMA.A225552Work.wmove_mem_candidates`, `OMA.A225552Work.nonStalemate_iff`, `OMA.A225552Work.winCheck_iff`, `OMA.A225552Work.win_of_rank_certificate`, `OMA.A225552Work.a_le_of_all_start_win`, `OMA.A225552Work.a_le_of_rank_certificate`, `OMA.A225552Work.rank_le_of_win`, `OMA.A225552Work.a_eq_of_rank_certificates`, `OMA.A225552Work.mate_requires_close`, `OMA.A225552Work.wmove_king_distance`, `OMA.A225552Work.win_requires_king_distance`, `OMA.A225552Work.SquareInvolution.apply_twice`, `OMA.A225552Work.SquareInvolution.wmove`, `OMA.A225552Work.SquareInvolution.bmove`, `OMA.A225552Work.SquareInvolution.start`, `OMA.A225552Work.SquareInvolution.win_forward`, `OMA.A225552Work.SquareInvolution.win`, `OMA.A225552Work.swapInvolution`, `OMA.A225552Work.reflectXInvolution`, `OMA.A225552Work.win_swap`, `OMA.A225552Work.win_reflectX`, `OMA.A225552Work.targetValue_step`, `OMA.A225552Work.formula_of_six_step`, `OMA.A225552Work.cert3_0_0`, `OMA.A225552Work.cert3_0_1`, `OMA.A225552Work.cert3_0_2`, `OMA.A225552Work.cert3_0_3`, `OMA.A225552Work.cert3_0_4`, `OMA.A225552Work.cert3_0_5`, `OMA.A225552Work.cert3_0_6`, `OMA.A225552Work.cert3_0_7`, `OMA.A225552Work.cert3_0_8`, `OMA.A225552Work.cert3_1_0`, `OMA.A225552Work.cert3_1_1`, `OMA.A225552Work.cert3_1_2`, `OMA.A225552Work.cert3_1_3`, `OMA.A225552Work.cert3_1_4`, `OMA.A225552Work.cert3_1_5`, `OMA.A225552Work.cert3_1_6`, `OMA.A225552Work.cert3_1_7`, `OMA.A225552Work.cert3_1_8`, `OMA.A225552Work.cert3_2_0`, `OMA.A225552Work.cert3_2_1`, `OMA.A225552Work.cert3_2_2`, `OMA.A225552Work.cert3_2_3`, `OMA.A225552Work.cert3_2_4`, `OMA.A225552Work.cert3_2_5`, `OMA.A225552Work.cert3_2_6`, `OMA.A225552Work.cert3_2_7`, `OMA.A225552Work.cert3_2_8`, `OMA.A225552Work.cert3_3_0`, `OMA.A225552Work.cert3_3_1`, `OMA.A225552Work.cert3_3_2`, `OMA.A225552Work.cert3_3_3`, `OMA.A225552Work.cert3_3_4`, `OMA.A225552Work.cert3_3_5`, `OMA.A225552Work.cert3_3_6`, `OMA.A225552Work.cert3_3_7`, `OMA.A225552Work.cert3_3_8`, `OMA.A225552Work.cert3_4_0`, `OMA.A225552Work.cert3_4_1`, `OMA.A225552Work.cert3_4_2`, `OMA.A225552Work.cert3_4_3`, `OMA.A225552Work.cert3_4_4`, `OMA.A225552Work.cert3_4_5`, `OMA.A225552Work.cert3_4_6`, `OMA.A225552Work.cert3_4_7`, `OMA.A225552Work.cert3_4_8`, `OMA.A225552Work.cert3_5_0`, `OMA.A225552Work.cert3_5_1`, `OMA.A225552Work.cert3_5_2`, `OMA.A225552Work.cert3_5_3`, `OMA.A225552Work.cert3_5_4`, `OMA.A225552Work.cert3_5_5`, `OMA.A225552Work.cert3_5_6`, `OMA.A225552Work.cert3_5_7`, `OMA.A225552Work.cert3_5_8`, `OMA.A225552Work.cert3_6_0`, `OMA.A225552Work.cert3_6_1`, `OMA.A225552Work.cert3_6_2`, `OMA.A225552Work.cert3_6_3`, `OMA.A225552Work.cert3_6_4`, `OMA.A225552Work.cert3_6_5`, `OMA.A225552Work.cert3_6_6`, `OMA.A225552Work.cert3_6_7`, `OMA.A225552Work.cert3_6_8`, `OMA.A225552Work.cert3_7_0`, `OMA.A225552Work.cert3_7_1`, `OMA.A225552Work.cert3_7_2`, `OMA.A225552Work.cert3_7_3`, `OMA.A225552Work.cert3_7_4`, `OMA.A225552Work.cert3_7_5`, `OMA.A225552Work.cert3_7_6`, `OMA.A225552Work.cert3_7_7`, `OMA.A225552Work.cert3_7_8`, `OMA.A225552Work.cert3_8_0`, `OMA.A225552Work.cert3_8_1`, `OMA.A225552Work.cert3_8_2`, `OMA.A225552Work.cert3_8_3`, `OMA.A225552Work.cert3_8_4`, `OMA.A225552Work.cert3_8_5`, `OMA.A225552Work.cert3_8_6`, `OMA.A225552Work.cert3_8_7`, `OMA.A225552Work.cert3_8_8`, `OMA.A225552Work.rank3_certificate`, `OMA.A225552Work.a_three_le`, `OMA.A225552Work.lower_three_check`, `OMA.A225552Work.lower_three_start`, `OMA.A225552Work.lower_three_not_win`, `OMA.A225552Work.a_three`, `OMA.A225552Work.mate_requires_edge`, `OMA.A225552Work.wmove_kings_separated`, `OMA.A225552Work.interior_not_win`, `OMA.A225552Work.strip_black`, `OMA.A225552Work.strip_checked_black`, `OMA.A225552Work.strip_king_move`, `OMA.A225552Work.strip_rook_move`, `OMA.A225552Work.strip_has_reply`, `OMA.A225552Work.strip_win`, `OMA.A225552Work.bottom_reply`, `OMA.A225552Work.bottom_not_win`, `OMA.A225552Work.linear_lower_bound`, `OMA.A225552Work.horizontal_mate_near`, `OMA.A225552Work.vertical_mate_near`, `OMA.A225552Work.mate_keeps_king`, `OMA.A225552Work.bottom_not_win_sharp`, `OMA.A225552Work.linear_lower_bound_sharp`, `OMA.A225552Work.row_strip_reply`, `OMA.A225552Work.row_strip_not_win`, `OMA.A225552Work.win_king_y_bound`, `OMA.A225552Work.reflectYInvolution`, `OMA.A225552Work.win_requires_king_distance_sharp`, `OMA.A225552Work.tile_reply`, `OMA.A225552Work.tile_not_win`, `OMA.A225552Work.win_king_y_margin`, `OMA.A225552Work.win_requires_king_distance_margin`, `OMA.A225552Work.central_witness_start`, `OMA.A225552Work.central_witness_lower_bound`, `OMA.A225552Work.targetValue_twelve_step`, `OMA.A225552Work.formula_of_twelve_step`, `OMA.A225552Work.a_le_of_depth_compression`

**Closeness (self-estimate).** Structural reductions and original geometric bounds are proved, including n-2 <= a n <= n^6 for n>=3 and a 3=3. Neither sharp bound for unbounded n is proved; this is a mathematical gap rather than a remaining tactic or coercion issue.

**Recorded Lean result.** The final OMA.solution fails at omega: omega could not prove the goal. The available consequences n-2 <= a n and a n <= n^6, together with attainment of a n, do not imply the required equality. The final check reports REJECTED: does not compile. The separate consolidated salvage audit compiles and the audited declarations use only propext, Classical.choice and Quot.sound.

**Dead-end summary.**

DEAD END: the uniform sharp upper bound and matching lower bound remain unproved.

Let F(n)=2n-3+floor((n+1)/2)-floor(n/6). The final theorem still fails at
`omega`: the proved bounds n-2 <= a(n) <= n^6 do not determine F(n).
The final check reports `REJECTED: does not compile`.

The consolidated `salvage.lean` compiles. Its audited declarations use only
`propext`, `Classical.choice`, and `Quot.sound`. It contains 179 proved lemmas,
including finite and attained optimal depths, the interval description of
all optimal lengths, equivalence of a finite game checker with `Win`, exact
rank-certificate criteria, a(3)=3, board symmetries, the edge condition for
mate, a uniform strip mating strategy, and n-2 <= a(n) <= n^6 for n>=3.
The final mating White move must be a rook move. A win within k moves
requires king-coordinate distances at most k+1; if Black's edge distance is
E>=1, king Chebyshev distance D satisfies D+E<=k+2.

Two precise steps remain:

1. Every winning legal start on every n>24 has least mate length <=F(n).
2. Some legal start has least mate length >=F(n). A single candidate family
   works in all computed large cases: z=floor((n-1)/2), WK=(0,0),
   R=(z-1,z-1), BK=(z,z). `central_witness_start` proves its legality,
   but no uniform mating strategy and optimal defence have been proved.

The six-line contraction route has a concrete obstruction. On the 42x42
board WK=(0,0), R=(1,0), BK=(21,21) has computed depth 95. Every
order-preserving deletion of six unoccupied rows and six unoccupied columns
leaves WK=(0,0), R=(1,0), and BK=(x,y) with 15<=x,y<=21. The maximum
depth of those 49 positions on the 36x36 board is 80. Thus this proposed
pointwise induction step needs 15 moves, not 14.

A twelve-line contraction avoids that obstruction in the complete tested
tables for n=36,42,43,48, with allowance 28. `a_le_of_depth_compression`
formalizes the resulting bound if a uniform compression theorem is supplied;
`formula_of_twelve_step` reduces the target to the twelve base cases 25..36
and a(n+12)=a(n)+28. Those hypotheses remain unproved.

Original retrograde tables match F(n) for every n=25..36,42,43,48,55..60,64,66.
In particular the maxima at 55,56,57,58,59,60,64,66 are respectively
126,128,131,133,136,137,147,151. All complete-start counts match an independent
counting polynomial. These are numerical results, not kernel-certified
proofs of the large cases. No counterexample to the target was found.

The detailed informal arguments, failed stronger claims, and further
experimental potentials are in `proof.md`; exact table summaries are in
`numerical-results.json`; the successful consolidated axiom audit is in
`audit-complete.log`. No specific known-open-problem implication is claimed.

The final restricted-defence experiment preserves both the maximum and the
central witness on n=36 and42. It permits all replies when White's king is
near (distance at most4), otherwise prioritizes centre-preserving replies
or pursuit of an exposed rook; rook captures are retained. This supplies a
concrete candidate defensive rule, but no uniform proof of its optimal
length. Local central configurations also exhibit a twelve-step periodic
pattern in the computed tables, described precisely in `proof.md`.

**Logged details.**

- 2026-12-09T12:45:09Z · released · 149m

**Lean files.** [`Definitions.lean`](lean/Definitions.lean), [`certificate3.lean`](lean/certificate3.lean), [`compute3.lean`](lean/compute3.lean), [`data3.lean`](lean/unverified/data3.lean), [`edge-test.lean`](lean/edge-test.lean), [`edge.lean`](lean/unverified/edge.lean), [`finite.lean`](lean/unverified/finite.lean), [`geometry.lean`](lean/unverified/geometry.lean), [`king-bound-test.lean`](lean/king-bound-test.lean), [`king_bound.lean`](lean/unverified/king_bound.lean), [`lemmas.lean`](lean/unverified/lemmas.lean), [`lower3.lean`](lean/lower3.lean), [`lower_geometry.lean`](lean/unverified/lower_geometry.lean), [`mate-last-test.lean`](lean/mate-last-test.lean), [`mate_last.lean`](lean/unverified/mate_last.lean), [`period.lean`](lean/unverified/period.lean), [`prove3.lean`](lean/prove3.lean), [`rank.lean`](lean/unverified/rank.lean), [`Salvage.lean`](lean/Salvage.lean), [`scratch-lower.lean`](lean/scratch-lower.lean), [`scratch-period.lean`](lean/scratch-period.lean), [`scratch-rank.lean`](lean/scratch-rank.lean), [`scratch-symmetry.lean`](lean/scratch-symmetry.lean), [`scratch.lean`](lean/scratch.lean), [`small.lean`](lean/unverified/small.lean), [`strip-defence-test.lean`](lean/strip-defence-test.lean), [`strip-test.lean`](lean/strip-test.lean), [`strip.lean`](lean/unverified/strip.lean), [`strip_defence.lean`](lean/unverified/strip_defence.lean), [`symmetry.lean`](lean/unverified/symmetry.lean), [`tile-fast-test.lean`](lean/unverified/tile-fast-test.lean), [`tile-fast-test2.lean`](lean/unverified/tile-fast-test2.lean), [`tile-fast-test3.lean`](lean/tile-fast-test3.lean), [`tile-margin-fast.lean`](lean/tile-margin-fast.lean), [`tile-margin-test.lean`](lean/unverified/tile-margin-test.lean), [`tile-test.lean`](lean/unverified/tile-test.lean), [`tile.lean`](lean/unverified/tile.lean), [`twelve-test.lean`](lean/twelve-test.lean), [`twelve.lean`](lean/unverified/twelve.lean), [`witness-test.lean`](lean/witness-test.lean), [`witness.lean`](lean/unverified/witness.lean)

## Lemma index

### [`Definitions.lean`](lean/Definitions.lean)

**verified.**

No named theorems or lemmas found.

### [`certificate3.lean`](lean/certificate3.lean)

**verified.**

- `OMA.A225552Work.onBoard_finite` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.onBoard_finite (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.Finite
```

- `OMA.A225552Work.least_lengths_subsingleton` · line 97 · verified · axioms `propext`

```lean
OMA.A225552Work.least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
  {k | IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k}.Subsingleton
```

- `OMA.A225552Work.lengths_finite` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_finite (n : ℕ) : (OMA.A225552Work.lengths n).Finite
```

- `OMA.A225552Work.lengths_bddAbove` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_bddAbove (n : ℕ) : BddAbove (OMA.A225552Work.lengths n)
```

- `OMA.A225552Work.least_length_le_a` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k) : k ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained {n : ℕ} (h : (OMA.A225552Work.lengths n).Nonempty) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.reach_aligned` · line 125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (h : OMA.S_oeis_a225552.Reach blk q s) :
  q.1 = s.1 ∨ q.2 = s.2
```

- `OMA.A225552Work.mate_one_start` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_start {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Start n (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_win` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_win {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Win n 1 (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_least` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_least {n : ℕ} (hn : 3 ≤ n) : IsLeast {j | OMA.S_oeis_a225552.Win n j (1, 2) (2, 1) (0, 0)} 1
```

- `OMA.A225552Work.one_le_a` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained_of_three_le` · line 190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.kAdj_symm` · line 196 · verified · axioms `propext`

```lean
OMA.A225552Work.kAdj_symm {u v : ℤ × ℤ} (h : OMA.S_oeis_a225552.KAdj u v) : OMA.S_oeis_a225552.KAdj v u
```

- `OMA.A225552Work.start_after_moves` · line 200 · verified · axioms `propext`

```lean
OMA.A225552Work.start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk wk' q') (hb : OMA.S_oeis_a225552.BMove n wk' q' bk b) (hc : b ≠ q') :
  OMA.S_oeis_a225552.Start n wk' q' b
```

- `OMA.A225552Work.win_succ` · line 219 · verified · axioms `propext`

```lean
OMA.A225552Work.win_succ {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  OMA.S_oeis_a225552.Win n (k + 1) wk q bk
```

- `OMA.A225552Work.win_of_le` · line 229 · verified · axioms `propext`

```lean
OMA.A225552Work.win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ} (hij : i ≤ j) (h : OMA.S_oeis_a225552.Win n i wk q bk) :
  OMA.S_oeis_a225552.Win n j wk q bk
```

- `OMA.A225552Work.least_of_win_not_prev` · line 235 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n (k + 1) wk q bk)
  (hprev : ¬OMA.S_oeis_a225552.Win n k wk q bk) : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 1)
```

- `OMA.A225552Work.previous_length` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.previous_length {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 2)) :
  ∃ w r b, OMA.S_oeis_a225552.Start n w r b ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j w r b} (k + 1)
```

- `OMA.A225552Work.lengths_no_gaps` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_no_gaps {n k j : ℕ} (hk : k ∈ OMA.A225552Work.lengths n) (hj : 1 ≤ j) (hjk : j ≤ k) :
  j ∈ OMA.A225552Work.lengths n
```

- `OMA.A225552Work.lengths_eq_interval` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
  OMA.A225552Work.lengths n = Set.Icc 1 (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.boardTriples_finite` · line 293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_finite (n : ℕ) : (OMA.A225552Work.boardTriples n).Finite
```

- `OMA.A225552Work.lengths_subset_depth_image` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_subset_depth_image (n : ℕ) :
  OMA.A225552Work.lengths n ⊆ OMA.A225552Work.depth n '' OMA.A225552Work.boardTriples n
```

- `OMA.A225552Work.board_ncard` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.board_ncard (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.ncard = n ^ 2
```

- `OMA.A225552Work.boardTriples_ncard` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_ncard (n : ℕ) : (OMA.A225552Work.boardTriples n).ncard = n ^ 6
```

- `OMA.A225552Work.a_le_board_count` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_board_count {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.a n ≤ n ^ 6
```

- `OMA.A225552Work.ray_right_iff` · line 333 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 + ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 + ↑j, q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_left_iff` · line 354 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 - ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 - ↑j, q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_up_iff` · line 375 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 + ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 + ↑j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.ray_down_iff` · line 396 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 - ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 - ↑j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.reach_coordinates` · line 417 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)) ∨
      (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)) ∨
        (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)) ∨
          s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.clear_horizontal_iff` · line 428 · verified · axioms none

```lean
OMA.A225552Work.clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
  (∀ (x : ℤ), lo < x → x < hi → (x, y) ≠ w) ↔ ¬(lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `OMA.A225552Work.clear_vertical_iff` · line 438 · verified · axioms none

```lean
OMA.A225552Work.clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
  (∀ (y : ℤ), lo < y → y < hi → (x, y) ≠ w) ↔ ¬(lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `OMA.A225552Work.attacked_coordinates` · line 448 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.attacked_coordinates (w q b : ℤ × ℤ) :
  OMA.S_oeis_a225552.Attacked w q b ↔
    q.1 < b.1 ∧ q.2 = b.2 ∧ ¬(q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2) ∨
      b.1 < q.1 ∧ q.2 = b.2 ∧ ¬(b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2) ∨
        q.2 < b.2 ∧ q.1 = b.1 ∧ ¬(q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1) ∨
          b.2 < q.2 ∧ q.1 = b.1 ∧ ¬(b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1)
```

- `OMA.A225552Work.reach_or_iff` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach (fun t => p₁ t ∨ p₂ t) q s ↔
    OMA.S_oeis_a225552.Reach p₁ q s ∧ OMA.S_oeis_a225552.Reach p₂ q s
```

- `OMA.A225552Work.wmove_decomposed` · line 491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
  OMA.S_oeis_a225552.WMove n w q b w' q' ↔
    q' = q ∧
        OMA.S_oeis_a225552.OnBoard n w' ∧
          OMA.S_oeis_a225552.KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬OMA.S_oeis_a225552.KAdj w' b ∨
      w' = w ∧
        OMA.S_oeis_a225552.OnBoard n q' ∧
          q' ≠ w ∧ q' ≠ b ∧ OMA.S_oeis_a225552.Attacked w q q' ∧ OMA.S_oeis_a225552.Attacked b q q'
```

- `OMA.A225552Work.mem_squares` · line 513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mem_squares (n : ℕ) (s : ℤ × ℤ) : s ∈ OMA.A225552Work.squares n ↔ OMA.S_oeis_a225552.OnBoard n s
```

- `OMA.A225552Work.mem_positions` · line 531 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mem_positions (n : ℕ) (p : OMA.A225552Work.Position) :
  p ∈ OMA.A225552Work.positions n ↔
    OMA.S_oeis_a225552.OnBoard n p.1 ∧ OMA.S_oeis_a225552.OnBoard n p.2.1 ∧ OMA.S_oeis_a225552.OnBoard n p.2.2
```

- `OMA.A225552Work.start_mem_positions` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.start_mem_positions {n : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Start n wk q bk) :
  (wk, q, bk) ∈ OMA.A225552Work.positions n
```

- `OMA.A225552Work.wmove_mem_candidates` · line 542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_mem_candidates {n : ℕ} {wk q bk w r : ℤ × ℤ} (h : OMA.S_oeis_a225552.WMove n wk q bk w r) :
  (w, r) ∈ OMA.A225552Work.candidates n wk q
```

- `OMA.A225552Work.nonStalemate_iff` · line 559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.nonStalemate_iff (n : ℕ) (wk q bk : ℤ × ℤ) :
  OMA.A225552Work.nonStalemate n wk q bk ↔
    OMA.S_oeis_a225552.Attacked wk q bk ∨ ∃ b, OMA.S_oeis_a225552.BMove n wk q bk b
```

- `OMA.A225552Work.winCheck_iff` · line 576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.winCheck_iff (n k : ℕ) (p : OMA.A225552Work.Position) :
  OMA.A225552Work.winCheck n k p = true ↔ OMA.S_oeis_a225552.Win n k p.1 p.2.1 p.2.2
```

- `OMA.A225552Work.win_of_rank_certificate` · line 610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_of_rank_certificate (n : ℕ) (rank : OMA.A225552Work.Position → ℕ)
  (policy : OMA.A225552Work.Position → (ℤ × ℤ) × ℤ × ℤ)
  (h :
    ∀ p ∈ OMA.A225552Work.positions n,
      OMA.S_oeis_a225552.Start n p.1 p.2.1 p.2.2 → OMA.A225552Work.rankStep n rank policy p)
  (p : OMA.A225552Work.Position) :
  OMA.S_oeis_a225552.Start n p.1 p.2.1 p.2.2 → OMA.S_oeis_a225552.Win n (rank p) p.1 p.2.1 p.2.2
```

- `OMA.A225552Work.a_le_of_all_start_win` · line 632 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_of_all_start_win {n k : ℕ}
  (h : ∀ (wk q bk : ℤ × ℤ), OMA.S_oeis_a225552.Start n wk q bk → OMA.S_oeis_a225552.Win n k wk q bk) :
  OMA.S_oeis_a225552.a n ≤ k
```

- `OMA.A225552Work.a_le_of_rank_certificate` · line 639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_of_rank_certificate (n k : ℕ) (rank : OMA.A225552Work.Position → ℕ)
  (policy : OMA.A225552Work.Position → (ℤ × ℤ) × ℤ × ℤ)
  (hc :
    ∀ p ∈ OMA.A225552Work.positions n,
      OMA.S_oeis_a225552.Start n p.1 p.2.1 p.2.2 → OMA.A225552Work.rankStep n rank policy p)
  (hb : ∀ p ∈ OMA.A225552Work.positions n, OMA.S_oeis_a225552.Start n p.1 p.2.1 p.2.2 → rank p ≤ k) :
  OMA.S_oeis_a225552.a n ≤ k
```

- `OMA.A225552Work.cert3_0_0` · line 675 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_0_0 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 0) (0, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 0), (0, 0), b) ∧
        OMA.A225552Work.rank3 ((0, 0), (0, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_0_1` · line 682 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_0_1 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 0) (1, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 0), (1, 0), b) ∧
        OMA.A225552Work.rank3 ((0, 0), (1, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_0_2` · line 689 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_0_2 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 0) (2, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 0), (2, 0), b) ∧
        OMA.A225552Work.rank3 ((0, 0), (2, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_0_3` · line 696 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_0_3 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 0) (0, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 0), (0, 1), b) ∧
        OMA.A225552Work.rank3 ((0, 0), (0, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_0_4` · line 703 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_0_4 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 0) (1, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 0), (1, 1), b) ∧
        OMA.A225552Work.rank3 ((0, 0), (1, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_0_5` · line 710 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_0_5 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 0) (2, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 0), (2, 1), b) ∧
        OMA.A225552Work.rank3 ((0, 0), (2, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_0_6` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_0_6 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 0) (0, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 0), (0, 2), b) ∧
        OMA.A225552Work.rank3 ((0, 0), (0, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_0_7` · line 724 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_0_7 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 0) (1, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 0), (1, 2), b) ∧
        OMA.A225552Work.rank3 ((0, 0), (1, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_0_8` · line 731 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_0_8 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 0) (2, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 0), (2, 2), b) ∧
        OMA.A225552Work.rank3 ((0, 0), (2, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_1_0` · line 738 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_1_0 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 0) (0, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 0), (0, 0), b) ∧
        OMA.A225552Work.rank3 ((1, 0), (0, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_1_1` · line 745 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_1_1 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 0) (1, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 0), (1, 0), b) ∧
        OMA.A225552Work.rank3 ((1, 0), (1, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_1_2` · line 752 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_1_2 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 0) (2, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 0), (2, 0), b) ∧
        OMA.A225552Work.rank3 ((1, 0), (2, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_1_3` · line 759 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_1_3 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 0) (0, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 0), (0, 1), b) ∧
        OMA.A225552Work.rank3 ((1, 0), (0, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_1_4` · line 766 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_1_4 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 0) (1, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 0), (1, 1), b) ∧
        OMA.A225552Work.rank3 ((1, 0), (1, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_1_5` · line 773 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_1_5 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 0) (2, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 0), (2, 1), b) ∧
        OMA.A225552Work.rank3 ((1, 0), (2, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_1_6` · line 780 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_1_6 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 0) (0, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 0), (0, 2), b) ∧
        OMA.A225552Work.rank3 ((1, 0), (0, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_1_7` · line 787 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_1_7 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 0) (1, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 0), (1, 2), b) ∧
        OMA.A225552Work.rank3 ((1, 0), (1, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_1_8` · line 794 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_1_8 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 0) (2, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 0), (2, 2), b) ∧
        OMA.A225552Work.rank3 ((1, 0), (2, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_2_0` · line 801 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_2_0 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 0) (0, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 0), (0, 0), b) ∧
        OMA.A225552Work.rank3 ((2, 0), (0, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_2_1` · line 808 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_2_1 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 0) (1, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 0), (1, 0), b) ∧
        OMA.A225552Work.rank3 ((2, 0), (1, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_2_2` · line 815 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_2_2 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 0) (2, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 0), (2, 0), b) ∧
        OMA.A225552Work.rank3 ((2, 0), (2, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_2_3` · line 822 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_2_3 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 0) (0, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 0), (0, 1), b) ∧
        OMA.A225552Work.rank3 ((2, 0), (0, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_2_4` · line 829 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_2_4 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 0) (1, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 0), (1, 1), b) ∧
        OMA.A225552Work.rank3 ((2, 0), (1, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_2_5` · line 836 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_2_5 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 0) (2, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 0), (2, 1), b) ∧
        OMA.A225552Work.rank3 ((2, 0), (2, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_2_6` · line 843 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_2_6 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 0) (0, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 0), (0, 2), b) ∧
        OMA.A225552Work.rank3 ((2, 0), (0, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_2_7` · line 850 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_2_7 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 0) (1, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 0), (1, 2), b) ∧
        OMA.A225552Work.rank3 ((2, 0), (1, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_2_8` · line 857 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_2_8 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 0) (2, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 0), (2, 2), b) ∧
        OMA.A225552Work.rank3 ((2, 0), (2, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_3_0` · line 864 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_3_0 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 1) (0, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 1), (0, 0), b) ∧
        OMA.A225552Work.rank3 ((0, 1), (0, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_3_1` · line 871 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_3_1 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 1) (1, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 1), (1, 0), b) ∧
        OMA.A225552Work.rank3 ((0, 1), (1, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_3_2` · line 878 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_3_2 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 1) (2, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 1), (2, 0), b) ∧
        OMA.A225552Work.rank3 ((0, 1), (2, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_3_3` · line 885 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_3_3 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 1) (0, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 1), (0, 1), b) ∧
        OMA.A225552Work.rank3 ((0, 1), (0, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_3_4` · line 892 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_3_4 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 1) (1, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 1), (1, 1), b) ∧
        OMA.A225552Work.rank3 ((0, 1), (1, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_3_5` · line 899 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_3_5 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 1) (2, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 1), (2, 1), b) ∧
        OMA.A225552Work.rank3 ((0, 1), (2, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_3_6` · line 906 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_3_6 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 1) (0, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 1), (0, 2), b) ∧
        OMA.A225552Work.rank3 ((0, 1), (0, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_3_7` · line 913 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_3_7 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 1) (1, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 1), (1, 2), b) ∧
        OMA.A225552Work.rank3 ((0, 1), (1, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_3_8` · line 920 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_3_8 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 1) (2, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 1), (2, 2), b) ∧
        OMA.A225552Work.rank3 ((0, 1), (2, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_4_0` · line 927 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_4_0 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 1) (0, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 1), (0, 0), b) ∧
        OMA.A225552Work.rank3 ((1, 1), (0, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_4_1` · line 934 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_4_1 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 1) (1, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 1), (1, 0), b) ∧
        OMA.A225552Work.rank3 ((1, 1), (1, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_4_2` · line 941 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_4_2 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 1) (2, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 1), (2, 0), b) ∧
        OMA.A225552Work.rank3 ((1, 1), (2, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_4_3` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_4_3 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 1) (0, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 1), (0, 1), b) ∧
        OMA.A225552Work.rank3 ((1, 1), (0, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_4_4` · line 955 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_4_4 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 1) (1, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 1), (1, 1), b) ∧
        OMA.A225552Work.rank3 ((1, 1), (1, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_4_5` · line 962 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_4_5 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 1) (2, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 1), (2, 1), b) ∧
        OMA.A225552Work.rank3 ((1, 1), (2, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_4_6` · line 969 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_4_6 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 1) (0, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 1), (0, 2), b) ∧
        OMA.A225552Work.rank3 ((1, 1), (0, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_4_7` · line 976 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_4_7 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 1) (1, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 1), (1, 2), b) ∧
        OMA.A225552Work.rank3 ((1, 1), (1, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_4_8` · line 983 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_4_8 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 1) (2, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 1), (2, 2), b) ∧
        OMA.A225552Work.rank3 ((1, 1), (2, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_5_0` · line 990 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_5_0 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 1) (0, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 1), (0, 0), b) ∧
        OMA.A225552Work.rank3 ((2, 1), (0, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_5_1` · line 997 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_5_1 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 1) (1, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 1), (1, 0), b) ∧
        OMA.A225552Work.rank3 ((2, 1), (1, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_5_2` · line 1004 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_5_2 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 1) (2, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 1), (2, 0), b) ∧
        OMA.A225552Work.rank3 ((2, 1), (2, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_5_3` · line 1011 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_5_3 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 1) (0, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 1), (0, 1), b) ∧
        OMA.A225552Work.rank3 ((2, 1), (0, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_5_4` · line 1018 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_5_4 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 1) (1, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 1), (1, 1), b) ∧
        OMA.A225552Work.rank3 ((2, 1), (1, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_5_5` · line 1025 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_5_5 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 1) (2, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 1), (2, 1), b) ∧
        OMA.A225552Work.rank3 ((2, 1), (2, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_5_6` · line 1032 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_5_6 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 1) (0, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 1), (0, 2), b) ∧
        OMA.A225552Work.rank3 ((2, 1), (0, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_5_7` · line 1039 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_5_7 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 1) (1, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 1), (1, 2), b) ∧
        OMA.A225552Work.rank3 ((2, 1), (1, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_5_8` · line 1046 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_5_8 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 1) (2, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 1), (2, 2), b) ∧
        OMA.A225552Work.rank3 ((2, 1), (2, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_6_0` · line 1053 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_6_0 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 2) (0, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 2), (0, 0), b) ∧
        OMA.A225552Work.rank3 ((0, 2), (0, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_6_1` · line 1060 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_6_1 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 2) (1, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 2), (1, 0), b) ∧
        OMA.A225552Work.rank3 ((0, 2), (1, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_6_2` · line 1067 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_6_2 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 2) (2, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 2), (2, 0), b) ∧
        OMA.A225552Work.rank3 ((0, 2), (2, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_6_3` · line 1074 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_6_3 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 2) (0, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 2), (0, 1), b) ∧
        OMA.A225552Work.rank3 ((0, 2), (0, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_6_4` · line 1081 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_6_4 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 2) (1, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 2), (1, 1), b) ∧
        OMA.A225552Work.rank3 ((0, 2), (1, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_6_5` · line 1088 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_6_5 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 2) (2, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 2), (2, 1), b) ∧
        OMA.A225552Work.rank3 ((0, 2), (2, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_6_6` · line 1095 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_6_6 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 2) (0, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 2), (0, 2), b) ∧
        OMA.A225552Work.rank3 ((0, 2), (0, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_6_7` · line 1102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_6_7 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 2) (1, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 2), (1, 2), b) ∧
        OMA.A225552Work.rank3 ((0, 2), (1, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_6_8` · line 1109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_6_8 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 2) (2, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 2), (2, 2), b) ∧
        OMA.A225552Work.rank3 ((0, 2), (2, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_7_0` · line 1116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_7_0 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 2) (0, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 2), (0, 0), b) ∧
        OMA.A225552Work.rank3 ((1, 2), (0, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_7_1` · line 1123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_7_1 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 2) (1, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 2), (1, 0), b) ∧
        OMA.A225552Work.rank3 ((1, 2), (1, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_7_2` · line 1130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_7_2 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 2) (2, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 2), (2, 0), b) ∧
        OMA.A225552Work.rank3 ((1, 2), (2, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_7_3` · line 1137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_7_3 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 2) (0, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 2), (0, 1), b) ∧
        OMA.A225552Work.rank3 ((1, 2), (0, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_7_4` · line 1144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_7_4 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 2) (1, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 2), (1, 1), b) ∧
        OMA.A225552Work.rank3 ((1, 2), (1, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_7_5` · line 1151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_7_5 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 2) (2, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 2), (2, 1), b) ∧
        OMA.A225552Work.rank3 ((1, 2), (2, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_7_6` · line 1158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_7_6 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 2) (0, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 2), (0, 2), b) ∧
        OMA.A225552Work.rank3 ((1, 2), (0, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_7_7` · line 1165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_7_7 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 2) (1, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 2), (1, 2), b) ∧
        OMA.A225552Work.rank3 ((1, 2), (1, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_7_8` · line 1172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_7_8 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 2) (2, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 2), (2, 2), b) ∧
        OMA.A225552Work.rank3 ((1, 2), (2, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_8_0` · line 1179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_8_0 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 2) (0, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 2), (0, 0), b) ∧
        OMA.A225552Work.rank3 ((2, 2), (0, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_8_1` · line 1186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_8_1 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 2) (1, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 2), (1, 0), b) ∧
        OMA.A225552Work.rank3 ((2, 2), (1, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_8_2` · line 1193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_8_2 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 2) (2, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 2), (2, 0), b) ∧
        OMA.A225552Work.rank3 ((2, 2), (2, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_8_3` · line 1200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_8_3 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 2) (0, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 2), (0, 1), b) ∧
        OMA.A225552Work.rank3 ((2, 2), (0, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_8_4` · line 1207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_8_4 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 2) (1, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 2), (1, 1), b) ∧
        OMA.A225552Work.rank3 ((2, 2), (1, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_8_5` · line 1214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_8_5 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 2) (2, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 2), (2, 1), b) ∧
        OMA.A225552Work.rank3 ((2, 2), (2, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_8_6` · line 1221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_8_6 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 2) (0, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 2), (0, 2), b) ∧
        OMA.A225552Work.rank3 ((2, 2), (0, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_8_7` · line 1228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_8_7 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 2) (1, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 2), (1, 2), b) ∧
        OMA.A225552Work.rank3 ((2, 2), (1, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_8_8` · line 1235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_8_8 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 2) (2, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 2), (2, 2), b) ∧
        OMA.A225552Work.rank3 ((2, 2), (2, 2), b) ≤ 3
```

- `OMA.A225552Work.rank3_certificate` · line 1241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.rank3_certificate (p : OMA.A225552Work.Position) :
  p ∈ OMA.A225552Work.positions 3 →
    OMA.S_oeis_a225552.Start 3 p.1 p.2.1 p.2.2 →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 p ∧ OMA.A225552Work.rank3 p ≤ 3
```

- `OMA.A225552Work.a_three_le` · line 1333 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_three_le : OMA.S_oeis_a225552.a 3 ≤ 3
```

- `OMA.A225552Work.lower_three_check` · line 1340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lower_three_check : OMA.A225552Work.winCheck 3 2 ((0, 0), (1, 0), 0, 2) = false
```

- `OMA.A225552Work.lower_three_start` · line 1342 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.lower_three_start : OMA.S_oeis_a225552.Start 3 (0, 0) (1, 0) (0, 2)
```

- `OMA.A225552Work.lower_three_not_win` · line 1344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lower_three_not_win : ¬OMA.S_oeis_a225552.Win 3 2 (0, 0) (1, 0) (0, 2)
```

- `OMA.A225552Work.a_three` · line 1353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_three : OMA.S_oeis_a225552.a 3 = 3
```

### [`compute3.lean`](lean/compute3.lean)

**verified.**

- `OMA.A225552Work.onBoard_finite` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.onBoard_finite (n : ℕ) : {s | OnBoard n s}.Finite
```

- `OMA.A225552Work.least_lengths_subsingleton` · line 97 · verified · axioms `propext`

```lean
OMA.A225552Work.least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
  {k | IsLeast {j | Win n j wk q bk} k}.Subsingleton
```

- `OMA.A225552Work.lengths_finite` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_finite (n : ℕ) : (lengths n).Finite
```

- `OMA.A225552Work.lengths_bddAbove` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_bddAbove (n : ℕ) : BddAbove (lengths n)
```

- `OMA.A225552Work.least_length_le_a` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : Start n wk q bk)
  (hk : IsLeast {j | Win n j wk q bk} k) : k ≤ a n
```

- `OMA.A225552Work.a_attained` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained {n : ℕ} (h : (lengths n).Nonempty) :
  ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} (a n)
```

- `OMA.A225552Work.reach_aligned` · line 125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (h : Reach blk q s) : q.1 = s.1 ∨ q.2 = s.2
```

- `OMA.A225552Work.mate_one_start` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_start {n : ℕ} (hn : 3 ≤ n) : Start n (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_win` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_win {n : ℕ} (hn : 3 ≤ n) : Win n 1 (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_least` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_least {n : ℕ} (hn : 3 ≤ n) : IsLeast {j | Win n j (1, 2) (2, 1) (0, 0)} 1
```

- `OMA.A225552Work.one_le_a` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ a n
```

- `OMA.A225552Work.a_attained_of_three_le` · line 190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
  ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} (a n)
```

- `OMA.A225552Work.kAdj_symm` · line 196 · verified · axioms `propext`

```lean
OMA.A225552Work.kAdj_symm {u v : ℤ × ℤ} (h : KAdj u v) : KAdj v u
```

- `OMA.A225552Work.start_after_moves` · line 200 · verified · axioms `propext`

```lean
OMA.A225552Work.start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ} (hs : Start n wk q bk)
  (hw : WMove n wk q bk wk' q') (hb : BMove n wk' q' bk b) (hc : b ≠ q') : Start n wk' q' b
```

- `OMA.A225552Work.win_succ` · line 219 · verified · axioms `propext`

```lean
OMA.A225552Work.win_succ {n k : ℕ} {wk q bk : ℤ × ℤ} (h : Win n k wk q bk) : Win n (k + 1) wk q bk
```

- `OMA.A225552Work.win_of_le` · line 229 · verified · axioms `propext`

```lean
OMA.A225552Work.win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ} (hij : i ≤ j) (h : Win n i wk q bk) : Win n j wk q bk
```

- `OMA.A225552Work.least_of_win_not_prev` · line 235 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ} (h : Win n (k + 1) wk q bk)
  (hprev : ¬Win n k wk q bk) : IsLeast {j | Win n j wk q bk} (k + 1)
```

- `OMA.A225552Work.previous_length` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.previous_length {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : Start n wk q bk)
  (hk : IsLeast {j | Win n j wk q bk} (k + 2)) : ∃ w r b, Start n w r b ∧ IsLeast {j | Win n j w r b} (k + 1)
```

- `OMA.A225552Work.lengths_no_gaps` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_no_gaps {n k j : ℕ} (hk : k ∈ lengths n) (hj : 1 ≤ j) (hjk : j ≤ k) : j ∈ lengths n
```

- `OMA.A225552Work.lengths_eq_interval` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) : lengths n = Set.Icc 1 (a n)
```

- `OMA.A225552Work.boardTriples_finite` · line 293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_finite (n : ℕ) : (boardTriples n).Finite
```

- `OMA.A225552Work.lengths_subset_depth_image` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_subset_depth_image (n : ℕ) : lengths n ⊆ depth n '' boardTriples n
```

- `OMA.A225552Work.board_ncard` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.board_ncard (n : ℕ) : {s | OnBoard n s}.ncard = n ^ 2
```

- `OMA.A225552Work.boardTriples_ncard` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_ncard (n : ℕ) : (boardTriples n).ncard = n ^ 6
```

- `OMA.A225552Work.a_le_board_count` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_board_count {n : ℕ} (hn : 3 ≤ n) : a n ≤ n ^ 6
```

- `OMA.A225552Work.ray_right_iff` · line 333 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 + ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 + ↑j, q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_left_iff` · line 354 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 - ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 - ↑j, q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_up_iff` · line 375 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 + ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 + ↑j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.ray_down_iff` · line 396 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 - ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 - ↑j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.reach_coordinates` · line 417 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)) ∨
      (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)) ∨
        (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)) ∨
          s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.clear_horizontal_iff` · line 428 · verified · axioms none

```lean
OMA.A225552Work.clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
  (∀ (x : ℤ), lo < x → x < hi → (x, y) ≠ w) ↔ ¬(lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `OMA.A225552Work.clear_vertical_iff` · line 438 · verified · axioms none

```lean
OMA.A225552Work.clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
  (∀ (y : ℤ), lo < y → y < hi → (x, y) ≠ w) ↔ ¬(lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `OMA.A225552Work.attacked_coordinates` · line 448 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.attacked_coordinates (w q b : ℤ × ℤ) :
  Attacked w q b ↔
    q.1 < b.1 ∧ q.2 = b.2 ∧ ¬(q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2) ∨
      b.1 < q.1 ∧ q.2 = b.2 ∧ ¬(b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2) ∨
        q.2 < b.2 ∧ q.1 = b.1 ∧ ¬(q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1) ∨
          b.2 < q.2 ∧ q.1 = b.1 ∧ ¬(b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1)
```

- `OMA.A225552Work.reach_or_iff` · line 477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  Reach (fun t => p₁ t ∨ p₂ t) q s ↔ Reach p₁ q s ∧ Reach p₂ q s
```

- `OMA.A225552Work.mem_squares` · line 510 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mem_squares (n : ℕ) (s : ℤ × ℤ) : s ∈ squares n ↔ OnBoard n s
```

- `OMA.A225552Work.mem_positions` · line 528 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mem_positions (n : ℕ) (p : OMA.A225552Work.Position) :
  p ∈ positions n ↔ OnBoard n p.1 ∧ OnBoard n p.2.1 ∧ OnBoard n p.2.2
```

- `OMA.A225552Work.start_mem_positions` · line 532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.start_mem_positions {n : ℕ} {wk q bk : ℤ × ℤ} (h : Start n wk q bk) : (wk, q, bk) ∈ positions n
```

- `OMA.A225552Work.wmove_mem_candidates` · line 539 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_mem_candidates {n : ℕ} {wk q bk w r : ℤ × ℤ} (h : WMove n wk q bk w r) :
  (w, r) ∈ candidates n wk q
```

- `OMA.A225552Work.nonStalemate_iff` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.nonStalemate_iff (n : ℕ) (wk q bk : ℤ × ℤ) :
  nonStalemate n wk q bk ↔ Attacked wk q bk ∨ ∃ b, BMove n wk q bk b
```

- `OMA.A225552Work.winCheck_iff` · line 573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.winCheck_iff (n k : ℕ) (p : OMA.A225552Work.Position) : winCheck n k p = true ↔ Win n k p.1 p.2.1 p.2.2
```

### [`data3.lean`](lean/unverified/data3.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   OfNat ℕ 0
> numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
>   ℕ
> due to the absence of the instance above
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

No named theorems or lemmas found.

### [`edge-test.lean`](lean/edge-test.lean)

**verified.**

- `OMA.A225552Work.onBoard_finite` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.onBoard_finite (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.Finite
```

- `OMA.A225552Work.least_lengths_subsingleton` · line 13 · verified · axioms `propext`

```lean
OMA.A225552Work.least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
  {k | IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k}.Subsingleton
```

- `OMA.A225552Work.lengths_finite` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_finite (n : ℕ) : (OMA.A225552Work.lengths n).Finite
```

- `OMA.A225552Work.lengths_bddAbove` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_bddAbove (n : ℕ) : BddAbove (OMA.A225552Work.lengths n)
```

- `OMA.A225552Work.least_length_le_a` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k) : k ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained {n : ℕ} (h : (OMA.A225552Work.lengths n).Nonempty) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.reach_aligned` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (h : OMA.S_oeis_a225552.Reach blk q s) :
  q.1 = s.1 ∨ q.2 = s.2
```

- `OMA.A225552Work.mate_one_start` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_start {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Start n (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_win` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_win {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Win n 1 (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_least` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_least {n : ℕ} (hn : 3 ≤ n) : IsLeast {j | OMA.S_oeis_a225552.Win n j (1, 2) (2, 1) (0, 0)} 1
```

- `OMA.A225552Work.one_le_a` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained_of_three_le` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.kAdj_symm` · line 112 · verified · axioms `propext`

```lean
OMA.A225552Work.kAdj_symm {u v : ℤ × ℤ} (h : OMA.S_oeis_a225552.KAdj u v) : OMA.S_oeis_a225552.KAdj v u
```

- `OMA.A225552Work.start_after_moves` · line 116 · verified · axioms `propext`

```lean
OMA.A225552Work.start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk wk' q') (hb : OMA.S_oeis_a225552.BMove n wk' q' bk b) (hc : b ≠ q') :
  OMA.S_oeis_a225552.Start n wk' q' b
```

- `OMA.A225552Work.win_succ` · line 135 · verified · axioms `propext`

```lean
OMA.A225552Work.win_succ {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  OMA.S_oeis_a225552.Win n (k + 1) wk q bk
```

- `OMA.A225552Work.win_of_le` · line 145 · verified · axioms `propext`

```lean
OMA.A225552Work.win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ} (hij : i ≤ j) (h : OMA.S_oeis_a225552.Win n i wk q bk) :
  OMA.S_oeis_a225552.Win n j wk q bk
```

- `OMA.A225552Work.least_of_win_not_prev` · line 151 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n (k + 1) wk q bk)
  (hprev : ¬OMA.S_oeis_a225552.Win n k wk q bk) : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 1)
```

- `OMA.A225552Work.previous_length` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.previous_length {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 2)) :
  ∃ w r b, OMA.S_oeis_a225552.Start n w r b ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j w r b} (k + 1)
```

- `OMA.A225552Work.lengths_no_gaps` · line 178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_no_gaps {n k j : ℕ} (hk : k ∈ OMA.A225552Work.lengths n) (hj : 1 ≤ j) (hjk : j ≤ k) :
  j ∈ OMA.A225552Work.lengths n
```

- `OMA.A225552Work.lengths_eq_interval` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
  OMA.A225552Work.lengths n = Set.Icc 1 (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.boardTriples_finite` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_finite (n : ℕ) : (OMA.A225552Work.boardTriples n).Finite
```

- `OMA.A225552Work.lengths_subset_depth_image` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_subset_depth_image (n : ℕ) :
  OMA.A225552Work.lengths n ⊆ OMA.A225552Work.depth n '' OMA.A225552Work.boardTriples n
```

- `OMA.A225552Work.board_ncard` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.board_ncard (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.ncard = n ^ 2
```

- `OMA.A225552Work.boardTriples_ncard` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_ncard (n : ℕ) : (OMA.A225552Work.boardTriples n).ncard = n ^ 6
```

- `OMA.A225552Work.a_le_board_count` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_board_count {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.a n ≤ n ^ 6
```

- `OMA.A225552Work.ray_right_iff` · line 250 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 + ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 + ↑j, q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_left_iff` · line 271 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 - ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 - ↑j, q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_up_iff` · line 292 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 + ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 + ↑j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.ray_down_iff` · line 313 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 - ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 - ↑j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.reach_coordinates` · line 334 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)) ∨
      (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)) ∨
        (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)) ∨
          s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.clear_horizontal_iff` · line 345 · verified · axioms none

```lean
OMA.A225552Work.clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
  (∀ (x : ℤ), lo < x → x < hi → (x, y) ≠ w) ↔ ¬(lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `OMA.A225552Work.clear_vertical_iff` · line 355 · verified · axioms none

```lean
OMA.A225552Work.clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
  (∀ (y : ℤ), lo < y → y < hi → (x, y) ≠ w) ↔ ¬(lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `OMA.A225552Work.attacked_coordinates` · line 365 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.attacked_coordinates (w q b : ℤ × ℤ) :
  OMA.S_oeis_a225552.Attacked w q b ↔
    q.1 < b.1 ∧ q.2 = b.2 ∧ ¬(q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2) ∨
      b.1 < q.1 ∧ q.2 = b.2 ∧ ¬(b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2) ∨
        q.2 < b.2 ∧ q.1 = b.1 ∧ ¬(q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1) ∨
          b.2 < q.2 ∧ q.1 = b.1 ∧ ¬(b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1)
```

- `OMA.A225552Work.reach_or_iff` · line 393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach (fun t => p₁ t ∨ p₂ t) q s ↔
    OMA.S_oeis_a225552.Reach p₁ q s ∧ OMA.S_oeis_a225552.Reach p₂ q s
```

- `OMA.A225552Work.wmove_decomposed` · line 408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
  OMA.S_oeis_a225552.WMove n w q b w' q' ↔
    q' = q ∧
        OMA.S_oeis_a225552.OnBoard n w' ∧
          OMA.S_oeis_a225552.KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬OMA.S_oeis_a225552.KAdj w' b ∨
      w' = w ∧
        OMA.S_oeis_a225552.OnBoard n q' ∧
          q' ≠ w ∧ q' ≠ b ∧ OMA.S_oeis_a225552.Attacked w q q' ∧ OMA.S_oeis_a225552.Attacked b q q'
```

- `OMA.A225552Work.mate_requires_close` · line 425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_requires_close {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n) (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (ha : OMA.S_oeis_a225552.Attacked w q bk) (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w q bk b) :
  |w.1 - bk.1| ≤ 2 ∧ |w.2 - bk.2| ≤ 2
```

- `OMA.A225552Work.wmove_king_distance` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_king_distance {n : ℕ} {wk q bk w r : ℤ × ℤ} (h : OMA.S_oeis_a225552.WMove n wk q bk w r) :
  |wk.1 - w.1| ≤ 1 ∧ |wk.2 - w.2| ≤ 1
```

- `OMA.A225552Work.win_requires_king_distance` · line 482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_requires_king_distance {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
  (hboard : OMA.S_oeis_a225552.OnBoard n bk) (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  |wk.1 - bk.1| ≤ 2 * ↑k + 1 ∧ |wk.2 - bk.2| ≤ 2 * ↑k + 1
```

- `OMA.A225552Work.mate_requires_edge` · line 507 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_requires_edge {n : ℕ} {w q bk : ℤ × ℤ} (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (hsep : ¬(|w.1 - bk.1| ≤ 1 ∧ |w.2 - bk.2| ≤ 1)) (ha : OMA.S_oeis_a225552.Attacked w q bk)
  (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w q bk b) : bk.1 = 0 ∨ bk.1 = ↑n - 1 ∨ bk.2 = 0 ∨ bk.2 = ↑n - 1
```

- `OMA.A225552Work.wmove_kings_separated` · line 548 · verified · axioms `propext`

```lean
OMA.A225552Work.wmove_kings_separated {n : ℕ} {wk q bk w r : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk w r) : ¬(|w.1 - bk.1| ≤ 1 ∧ |w.2 - bk.2| ≤ 1)
```

- `OMA.A225552Work.interior_not_win` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.interior_not_win {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hinterior : ↑k ≤ bk.1 ∧ bk.1 < ↑n - ↑k ∧ ↑k ≤ bk.2 ∧ bk.2 < ↑n - ↑k) : ¬OMA.S_oeis_a225552.Win n k wk q bk
```

### [`edge.lean`](lean/unverified/edge.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a225552`

- `mate_requires_edge` · line 4 · unverified · axioms unavailable

```lean
lemma mate_requires_edge {n : ℕ} {w q bk : ℤ × ℤ}
    (hboard : OnBoard n bk) (hsep : ¬ (|w.1-bk.1| ≤ 1 ∧ |w.2-bk.2| ≤ 1))
    (ha : Attacked w q bk) (hno : ¬ ∃ b, BMove n w q bk b) :
    bk.1 = 0 ∨ bk.1 = n-1 ∨ bk.2 = 0 ∨ bk.2 = n-1
```

- `wmove_kings_separated` · line 45 · unverified · axioms unavailable

```lean
lemma wmove_kings_separated {n : ℕ} {wk q bk w r : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : WMove n wk q bk w r) :
    ¬ (|w.1-bk.1| ≤ 1 ∧ |w.2-bk.2| ≤ 1)
```

- `interior_not_win` · line 53 · unverified · axioms unavailable

```lean
lemma interior_not_win {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk)
    (hinterior : (k : ℤ) ≤ bk.1 ∧ bk.1 < n-k ∧
      (k : ℤ) ≤ bk.2 ∧ bk.2 < n-k) : ¬ Win n k wk q bk
```

### [`finite.lean`](lean/unverified/finite.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a225552`

- `mem_squares` · line 10 · unverified · axioms unavailable

```lean
lemma mem_squares (n : ℕ) (s : ℤ × ℤ) : s ∈ squares n ↔ OnBoard n s
```

- `mem_positions` · line 28 · unverified · axioms unavailable

```lean
lemma mem_positions (n : ℕ) (p : Position) :
    p ∈ positions n ↔ OnBoard n p.1 ∧ OnBoard n p.2.1 ∧ OnBoard n p.2.2
```

- `start_mem_positions` · line 32 · unverified · axioms unavailable

```lean
lemma start_mem_positions {n : ℕ} {wk q bk : ℤ × ℤ} (h : Start n wk q bk) :
    (wk,q,bk) ∈ positions n
```

- `wmove_mem_candidates` · line 39 · unverified · axioms unavailable

```lean
lemma wmove_mem_candidates {n : ℕ} {wk q bk w r : ℤ × ℤ}
    (h : WMove n wk q bk w r) : (w,r) ∈ candidates n wk q
```

- `nonStalemate_iff` · line 56 · unverified · axioms unavailable

```lean
lemma nonStalemate_iff (n : ℕ) (wk q bk : ℤ × ℤ) :
    nonStalemate n wk q bk ↔ Attacked wk q bk ∨ ∃ b, BMove n wk q bk b
```

- `winCheck_iff` · line 73 · unverified · axioms unavailable

```lean
lemma winCheck_iff (n k : ℕ) (p : Position) :
    winCheck n k p = true ↔ Win n k p.1 p.2.1 p.2.2
```

### [`geometry.lean`](lean/unverified/geometry.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a225552`

- `ray_right_iff` · line 4 · unverified · axioms unavailable

```lean
lemma ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1 + k, q.2) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1+j,q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧
      ∀ x : ℤ, q.1 < x → x < s.1 → ¬ blk (x,q.2)
```

- `ray_left_iff` · line 25 · unverified · axioms unavailable

```lean
lemma ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1 - k, q.2) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1-j,q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧
      ∀ x : ℤ, s.1 < x → x < q.1 → ¬ blk (x,q.2)
```

- `ray_up_iff` · line 46 · unverified · axioms unavailable

```lean
lemma ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1, q.2 + k) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1,q.2+j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧
      ∀ y : ℤ, q.2 < y → y < s.2 → ¬ blk (q.1,y)
```

- `ray_down_iff` · line 67 · unverified · axioms unavailable

```lean
lemma ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1, q.2 - k) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1,q.2-j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧
      ∀ y : ℤ, s.2 < y → y < q.2 → ¬ blk (q.1,y)
```

- `reach_coordinates` · line 88 · unverified · axioms unavailable

```lean
lemma reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ x : ℤ, q.1 < x → x < s.1 → ¬ blk (x,q.2)) ∨
    (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ x : ℤ, s.1 < x → x < q.1 → ¬ blk (x,q.2)) ∨
    (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ y : ℤ, q.2 < y → y < s.2 → ¬ blk (q.1,y)) ∨
    (s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ y : ℤ, s.2 < y → y < q.2 → ¬ blk (q.1,y))
```

- `clear_horizontal_iff` · line 99 · unverified · axioms unavailable

```lean
lemma clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
    (∀ x : ℤ, lo < x → x < hi → (x,y) ≠ w) ↔
      ¬ (lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `clear_vertical_iff` · line 109 · unverified · axioms unavailable

```lean
lemma clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
    (∀ y : ℤ, lo < y → y < hi → (x,y) ≠ w) ↔
      ¬ (lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `attacked_coordinates` · line 119 · unverified · axioms unavailable

```lean
lemma attacked_coordinates (w q b : ℤ × ℤ) :
    Attacked w q b ↔
    (q.1 < b.1 ∧ q.2 = b.2 ∧ ¬ (q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2)) ∨
    (b.1 < q.1 ∧ q.2 = b.2 ∧ ¬ (b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2)) ∨
    (q.2 < b.2 ∧ q.1 = b.1 ∧ ¬ (q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1)) ∨
    (b.2 < q.2 ∧ q.1 = b.1 ∧ ¬ (b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1))
```

- `reach_or_iff` · line 147 · unverified · axioms unavailable

```lean
lemma reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    Reach (fun t => p₁ t ∨ p₂ t) q s ↔ Reach p₁ q s ∧ Reach p₂ q s
```

- `wmove_decomposed` · line 162 · unverified · axioms unavailable

```lean
lemma wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
    WMove n w q b w' q' ↔
    ((q' = q ∧ OnBoard n w' ∧ KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬ KAdj w' b) ∨
      (w' = w ∧ OnBoard n q' ∧ q' ≠ w ∧ q' ≠ b ∧
        Attacked w q q' ∧ Attacked b q q'))
```

### [`king-bound-test.lean`](lean/king-bound-test.lean)

**verified.**

- `OMA.A225552Work.onBoard_finite` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.onBoard_finite (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.Finite
```

- `OMA.A225552Work.least_lengths_subsingleton` · line 13 · verified · axioms `propext`

```lean
OMA.A225552Work.least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
  {k | IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k}.Subsingleton
```

- `OMA.A225552Work.lengths_finite` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_finite (n : ℕ) : (OMA.A225552Work.lengths n).Finite
```

- `OMA.A225552Work.lengths_bddAbove` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_bddAbove (n : ℕ) : BddAbove (OMA.A225552Work.lengths n)
```

- `OMA.A225552Work.least_length_le_a` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k) : k ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained {n : ℕ} (h : (OMA.A225552Work.lengths n).Nonempty) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.reach_aligned` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (h : OMA.S_oeis_a225552.Reach blk q s) :
  q.1 = s.1 ∨ q.2 = s.2
```

- `OMA.A225552Work.mate_one_start` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_start {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Start n (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_win` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_win {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Win n 1 (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_least` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_least {n : ℕ} (hn : 3 ≤ n) : IsLeast {j | OMA.S_oeis_a225552.Win n j (1, 2) (2, 1) (0, 0)} 1
```

- `OMA.A225552Work.one_le_a` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained_of_three_le` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.kAdj_symm` · line 112 · verified · axioms `propext`

```lean
OMA.A225552Work.kAdj_symm {u v : ℤ × ℤ} (h : OMA.S_oeis_a225552.KAdj u v) : OMA.S_oeis_a225552.KAdj v u
```

- `OMA.A225552Work.start_after_moves` · line 116 · verified · axioms `propext`

```lean
OMA.A225552Work.start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk wk' q') (hb : OMA.S_oeis_a225552.BMove n wk' q' bk b) (hc : b ≠ q') :
  OMA.S_oeis_a225552.Start n wk' q' b
```

- `OMA.A225552Work.win_succ` · line 135 · verified · axioms `propext`

```lean
OMA.A225552Work.win_succ {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  OMA.S_oeis_a225552.Win n (k + 1) wk q bk
```

- `OMA.A225552Work.win_of_le` · line 145 · verified · axioms `propext`

```lean
OMA.A225552Work.win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ} (hij : i ≤ j) (h : OMA.S_oeis_a225552.Win n i wk q bk) :
  OMA.S_oeis_a225552.Win n j wk q bk
```

- `OMA.A225552Work.least_of_win_not_prev` · line 151 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n (k + 1) wk q bk)
  (hprev : ¬OMA.S_oeis_a225552.Win n k wk q bk) : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 1)
```

- `OMA.A225552Work.previous_length` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.previous_length {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 2)) :
  ∃ w r b, OMA.S_oeis_a225552.Start n w r b ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j w r b} (k + 1)
```

- `OMA.A225552Work.lengths_no_gaps` · line 178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_no_gaps {n k j : ℕ} (hk : k ∈ OMA.A225552Work.lengths n) (hj : 1 ≤ j) (hjk : j ≤ k) :
  j ∈ OMA.A225552Work.lengths n
```

- `OMA.A225552Work.lengths_eq_interval` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
  OMA.A225552Work.lengths n = Set.Icc 1 (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.boardTriples_finite` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_finite (n : ℕ) : (OMA.A225552Work.boardTriples n).Finite
```

- `OMA.A225552Work.lengths_subset_depth_image` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_subset_depth_image (n : ℕ) :
  OMA.A225552Work.lengths n ⊆ OMA.A225552Work.depth n '' OMA.A225552Work.boardTriples n
```

- `OMA.A225552Work.board_ncard` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.board_ncard (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.ncard = n ^ 2
```

- `OMA.A225552Work.boardTriples_ncard` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_ncard (n : ℕ) : (OMA.A225552Work.boardTriples n).ncard = n ^ 6
```

- `OMA.A225552Work.a_le_board_count` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_board_count {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.a n ≤ n ^ 6
```

- `OMA.A225552Work.ray_right_iff` · line 250 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 + ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 + ↑j, q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_left_iff` · line 271 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 - ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 - ↑j, q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_up_iff` · line 292 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 + ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 + ↑j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.ray_down_iff` · line 313 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 - ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 - ↑j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.reach_coordinates` · line 334 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)) ∨
      (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)) ∨
        (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)) ∨
          s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.clear_horizontal_iff` · line 345 · verified · axioms none

```lean
OMA.A225552Work.clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
  (∀ (x : ℤ), lo < x → x < hi → (x, y) ≠ w) ↔ ¬(lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `OMA.A225552Work.clear_vertical_iff` · line 355 · verified · axioms none

```lean
OMA.A225552Work.clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
  (∀ (y : ℤ), lo < y → y < hi → (x, y) ≠ w) ↔ ¬(lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `OMA.A225552Work.attacked_coordinates` · line 365 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.attacked_coordinates (w q b : ℤ × ℤ) :
  OMA.S_oeis_a225552.Attacked w q b ↔
    q.1 < b.1 ∧ q.2 = b.2 ∧ ¬(q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2) ∨
      b.1 < q.1 ∧ q.2 = b.2 ∧ ¬(b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2) ∨
        q.2 < b.2 ∧ q.1 = b.1 ∧ ¬(q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1) ∨
          b.2 < q.2 ∧ q.1 = b.1 ∧ ¬(b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1)
```

- `OMA.A225552Work.reach_or_iff` · line 393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach (fun t => p₁ t ∨ p₂ t) q s ↔
    OMA.S_oeis_a225552.Reach p₁ q s ∧ OMA.S_oeis_a225552.Reach p₂ q s
```

- `OMA.A225552Work.wmove_decomposed` · line 408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
  OMA.S_oeis_a225552.WMove n w q b w' q' ↔
    q' = q ∧
        OMA.S_oeis_a225552.OnBoard n w' ∧
          OMA.S_oeis_a225552.KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬OMA.S_oeis_a225552.KAdj w' b ∨
      w' = w ∧
        OMA.S_oeis_a225552.OnBoard n q' ∧
          q' ≠ w ∧ q' ≠ b ∧ OMA.S_oeis_a225552.Attacked w q q' ∧ OMA.S_oeis_a225552.Attacked b q q'
```

- `OMA.A225552Work.mate_requires_close` · line 425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_requires_close {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n) (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (ha : OMA.S_oeis_a225552.Attacked w q bk) (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w q bk b) :
  |w.1 - bk.1| ≤ 2 ∧ |w.2 - bk.2| ≤ 2
```

- `OMA.A225552Work.wmove_king_distance` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_king_distance {n : ℕ} {wk q bk w r : ℤ × ℤ} (h : OMA.S_oeis_a225552.WMove n wk q bk w r) :
  |wk.1 - w.1| ≤ 1 ∧ |wk.2 - w.2| ≤ 1
```

- `OMA.A225552Work.win_requires_king_distance` · line 482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_requires_king_distance {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
  (hboard : OMA.S_oeis_a225552.OnBoard n bk) (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  |wk.1 - bk.1| ≤ 2 * ↑k + 1 ∧ |wk.2 - bk.2| ≤ 2 * ↑k + 1
```

- `OMA.A225552Work.mate_requires_edge` · line 507 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_requires_edge {n : ℕ} {w q bk : ℤ × ℤ} (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (hsep : ¬(|w.1 - bk.1| ≤ 1 ∧ |w.2 - bk.2| ≤ 1)) (ha : OMA.S_oeis_a225552.Attacked w q bk)
  (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w q bk b) : bk.1 = 0 ∨ bk.1 = ↑n - 1 ∨ bk.2 = 0 ∨ bk.2 = ↑n - 1
```

- `OMA.A225552Work.wmove_kings_separated` · line 548 · verified · axioms `propext`

```lean
OMA.A225552Work.wmove_kings_separated {n : ℕ} {wk q bk w r : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk w r) : ¬(|w.1 - bk.1| ≤ 1 ∧ |w.2 - bk.2| ≤ 1)
```

- `OMA.A225552Work.interior_not_win` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.interior_not_win {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hinterior : ↑k ≤ bk.1 ∧ bk.1 < ↑n - ↑k ∧ ↑k ≤ bk.2 ∧ bk.2 < ↑n - ↑k) : ¬OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.strip_black` · line 583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_black {n : ℕ} {y z x t : ℤ} {b : ℤ × ℤ} (hx : 0 ≤ x ∧ x ≤ 1) (ht : t ≤ y - 2) (hz : y - 1 ≤ z)
  (h : OMA.S_oeis_a225552.BMove n (1, y) (2, z) (x, t) b) : 0 ≤ b.1 ∧ b.1 ≤ 1 ∧ b.2 ≤ y - 2 ∧ b ≠ (2, z)
```

- `OMA.A225552Work.strip_checked_black` · line 592 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_checked_black {n : ℕ} {y : ℤ} {b : ℤ × ℤ}
  (h : OMA.S_oeis_a225552.BMove n (1, y) (2, y - 2) (0, y - 2) b) : 0 ≤ b.1 ∧ b.1 ≤ 1 ∧ b.2 ≤ y - 3 ∧ b ≠ (2, y - 2)
```

- `OMA.A225552Work.strip_king_move` · line 600 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_king_move {n : ℕ} {y z x t : ℤ} (hn : 3 ≤ n) (hy : 3 ≤ y ∧ y < ↑n) (hx : 0 ≤ x ∧ x ≤ 1)
  (ht : t ≤ y - 3) : OMA.S_oeis_a225552.WMove n (1, y) (2, z) (x, t) (1, y - 1) (2, z)
```

- `OMA.A225552Work.strip_rook_move` · line 608 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_rook_move {n : ℕ} {y z z' x t : ℤ} (hx : 0 ≤ x ∧ x ≤ 1) (hz' : 0 ≤ z' ∧ z' < ↑n) (hn : 3 ≤ n)
  (hne : z' ≠ z) : OMA.S_oeis_a225552.WMove n (1, y) (2, z) (x, t) (1, y) (2, z')
```

- `OMA.A225552Work.strip_has_reply` · line 617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_has_reply {n : ℕ} {y z x t : ℤ} (hn : 3 ≤ n) (hy : 2 ≤ y) (hx : 0 ≤ x ∧ x ≤ 1)
  (ht : 0 ≤ t ∧ t ≤ y - 2 ∧ t < ↑n) (hz : y - 1 ≤ z) : ∃ b, OMA.S_oeis_a225552.BMove n (1, y) (2, z) (x, t) b
```

- `OMA.A225552Work.strip_win` · line 627 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_win (n Y : ℕ) (hn : 3 ≤ n) (hy : 2 ≤ Y ∧ Y < n) (z x t : ℤ) (hz : ↑Y - 1 ≤ z ∧ z < ↑n)
  (hx : 0 ≤ x ∧ x ≤ 1) (ht : 0 ≤ t ∧ t ≤ ↑Y - 2) : OMA.S_oeis_a225552.Win n (3 * Y - 4) (1, ↑Y) (2, z) (x, t)
```

- `OMA.A225552Work.bottom_reply` · line 698 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.bottom_reply {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n) (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (hb : bk.2 = 0 ∨ bk.2 = 1) (hw : 3 ≤ w.2) : ∃ b, OMA.S_oeis_a225552.BMove n w q bk b ∧ (b.2 = 0 ∨ b.2 = 1)
```

- `OMA.A225552Work.bottom_not_win` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.bottom_not_win {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n) (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (hb : bk.2 = 0 ∨ bk.2 = 1) (hfar : ↑k + 3 ≤ wk.2) : ¬OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.linear_lower_bound` · line 735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.linear_lower_bound {n : ℕ} (hn : 3 ≤ n) : n - 3 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.horizontal_mate_near` · line 764 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.horizontal_mate_near {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n) (hb : OMA.S_oeis_a225552.OnBoard n bk)
  (hx : q.1 ≠ bk.1) (hy : q.2 = bk.2) (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w q bk b) : |w.1 - bk.1| ≤ 1
```

- `OMA.A225552Work.vertical_mate_near` · line 779 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.vertical_mate_near {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n) (hb : OMA.S_oeis_a225552.OnBoard n bk)
  (hx : q.1 = bk.1) (hy : q.2 ≠ bk.2) (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w q bk b) : |w.2 - bk.2| ≤ 1
```

- `OMA.A225552Work.mate_keeps_king` · line 794 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_keeps_king {n : ℕ} {wk q bk w r : ℤ × ℤ} (hn : 2 ≤ n) (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hm : OMA.S_oeis_a225552.WMove n wk q bk w r) (ha : OMA.S_oeis_a225552.Attacked w r bk)
  (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w r bk b) : w = wk
```

- `OMA.A225552Work.bottom_not_win_sharp` · line 819 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.bottom_not_win_sharp {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n) (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hb : bk.2 = 0 ∨ bk.2 = 1) (hfar : ↑k + 2 ≤ wk.2) : ¬OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.linear_lower_bound_sharp` · line 849 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.linear_lower_bound_sharp {n : ℕ} (hn : 3 ≤ n) : n - 2 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.SquareInvolution.inv` · line 879 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.inv {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (self : OMA.A225552Work.SquareInvolution n f) :
  Function.Involutive f
```

- `OMA.A225552Work.SquareInvolution.board` · line 880 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.board {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (self : OMA.A225552Work.SquareInvolution n f)
  (s : ℤ × ℤ) : OMA.S_oeis_a225552.OnBoard n (f s) ↔ OMA.S_oeis_a225552.OnBoard n s
```

- `OMA.A225552Work.SquareInvolution.adj` · line 881 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.adj {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (self : OMA.A225552Work.SquareInvolution n f)
  (s t : ℤ × ℤ) : OMA.S_oeis_a225552.KAdj (f s) (f t) ↔ OMA.S_oeis_a225552.KAdj s t
```

- `OMA.A225552Work.SquareInvolution.attack` · line 882 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.attack {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (self : OMA.A225552Work.SquareInvolution n f)
  (w q b : ℤ × ℤ) : OMA.S_oeis_a225552.Attacked (f w) (f q) (f b) ↔ OMA.S_oeis_a225552.Attacked w q b
```

- `OMA.A225552Work.SquareInvolution.apply_twice` · line 889 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.apply_twice {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f)
  (s : ℤ × ℤ) : f (f s) = s
```

- `OMA.A225552Work.SquareInvolution.wmove` · line 891 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.SquareInvolution.wmove {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f)
  (wk q bk w r : ℤ × ℤ) :
  OMA.S_oeis_a225552.WMove n (f wk) (f q) (f bk) (f w) (f r) ↔ OMA.S_oeis_a225552.WMove n wk q bk w r
```

- `OMA.A225552Work.SquareInvolution.bmove` · line 895 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.bmove {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f)
  (w q bk b : ℤ × ℤ) : OMA.S_oeis_a225552.BMove n (f w) (f q) (f bk) (f b) ↔ OMA.S_oeis_a225552.BMove n w q bk b
```

- `OMA.A225552Work.SquareInvolution.start` · line 899 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.start {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f)
  (w q b : ℤ × ℤ) : OMA.S_oeis_a225552.Start n (f w) (f q) (f b) ↔ OMA.S_oeis_a225552.Start n w q b
```

- `OMA.A225552Work.SquareInvolution.win_forward` · line 903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.SquareInvolution.win_forward {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f)
  {k : ℕ} {wk q bk : ℤ × ℤ} (hw : OMA.S_oeis_a225552.Win n k wk q bk) : OMA.S_oeis_a225552.Win n k (f wk) (f q) (f bk)
```

- `OMA.A225552Work.SquareInvolution.win` · line 924 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.SquareInvolution.win {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f) (k : ℕ)
  (wk q bk : ℤ × ℤ) : OMA.S_oeis_a225552.Win n k (f wk) (f q) (f bk) ↔ OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.swapInvolution` · line 933 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.swapInvolution (n : ℕ) : OMA.A225552Work.SquareInvolution n Prod.swap
```

- `OMA.A225552Work.reflectXInvolution` · line 945 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reflectXInvolution (n : ℕ) : OMA.A225552Work.SquareInvolution n (OMA.A225552Work.reflectX n)
```

- `OMA.A225552Work.win_swap` · line 960 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_swap (n k : ℕ) (wk q bk : ℤ × ℤ) :
  OMA.S_oeis_a225552.Win n k wk.swap q.swap bk.swap ↔ OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.win_reflectX` · line 964 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_reflectX (n k : ℕ) (wk q bk : ℤ × ℤ) :
  OMA.S_oeis_a225552.Win n k (OMA.A225552Work.reflectX n wk) (OMA.A225552Work.reflectX n q)
      (OMA.A225552Work.reflectX n bk) ↔
    OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.row_strip_reply` · line 974 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.row_strip_reply {n : ℕ} {w q bk : ℤ × ℤ} {lo : ℤ} (hn : 2 ≤ n) (hrows : 0 ≤ lo ∧ lo + 1 < ↑n)
  (hboard : OMA.S_oeis_a225552.OnBoard n bk) (hb : bk.2 = lo ∨ bk.2 = lo + 1) (hw : lo + 3 ≤ w.2) :
  ∃ b, OMA.S_oeis_a225552.BMove n w q bk b ∧ (b.2 = lo ∨ b.2 = lo + 1)
```

- `OMA.A225552Work.row_strip_not_win` · line 994 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.row_strip_not_win {n k : ℕ} {wk q bk : ℤ × ℤ} {lo : ℤ} (hn : 2 ≤ n) (hrows : 0 ≤ lo ∧ lo + 1 < ↑n)
  (hs : OMA.S_oeis_a225552.Start n wk q bk) (hb : bk.2 = lo ∨ bk.2 = lo + 1) (hfar : lo + ↑k + 2 ≤ wk.2) :
  ¬OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.win_king_y_bound` · line 1025 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_king_y_bound {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n) (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.Win n k wk q bk) : wk.2 - bk.2 ≤ ↑k + 1
```

- `OMA.A225552Work.reflectYInvolution` · line 1040 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reflectYInvolution (n : ℕ) : OMA.A225552Work.SquareInvolution n (OMA.A225552Work.reflectY n)
```

- `OMA.A225552Work.win_requires_king_distance_sharp` · line 1046 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_requires_king_distance_sharp {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
  (hs : OMA.S_oeis_a225552.Start n wk q bk) (hw : OMA.S_oeis_a225552.Win n k wk q bk) :
  |wk.1 - bk.1| ≤ ↑k + 1 ∧ |wk.2 - bk.2| ≤ ↑k + 1
```

### [`king_bound.lean`](lean/unverified/king_bound.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a225552`

- `row_strip_reply` · line 5 · unverified · axioms unavailable

```lean
lemma row_strip_reply {n : ℕ} {w q bk : ℤ × ℤ} {lo : ℤ} (hn : 2 ≤ n)
    (hrows : 0 ≤ lo ∧ lo+1 < n) (hboard : OnBoard n bk) (hb : bk.2 = lo ∨ bk.2 = lo+1) (hw : lo+3 ≤ w.2) :
    ∃ b, BMove n w q bk b ∧ (b.2 = lo ∨ b.2 = lo+1)
```

- `row_strip_not_win` · line 25 · unverified · axioms unavailable

```lean
lemma row_strip_not_win {n k : ℕ} {wk q bk : ℤ × ℤ} {lo : ℤ} (hn : 2 ≤ n)
    (hrows : 0 ≤ lo ∧ lo+1 < n) (hs : Start n wk q bk) (hb : bk.2 = lo ∨ bk.2 = lo+1)
    (hfar : lo+(k:ℤ)+2 ≤ wk.2) : ¬ Win n k wk q bk
```

- `win_king_y_bound` · line 56 · unverified · axioms unavailable

```lean
lemma win_king_y_bound {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hs : Start n wk q bk) (hw : Win n k wk q bk) : wk.2-bk.2 ≤ (k:ℤ)+1
```

- `reflectYInvolution` · line 71 · unverified · axioms unavailable

```lean
lemma reflectYInvolution (n : ℕ) : SquareInvolution n (reflectY n)
```

- `win_requires_king_distance_sharp` · line 77 · unverified · axioms unavailable

```lean
lemma win_requires_king_distance_sharp {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hs : Start n wk q bk) (hw : Win n k wk q bk) :
    |wk.1-bk.1| ≤ (k:ℤ)+1 ∧ |wk.2-bk.2| ≤ (k:ℤ)+1
```

### [`lemmas.lean`](lean/unverified/lemmas.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a225552`

- `onBoard_finite` · line 7 · unverified · axioms unavailable

```lean
lemma onBoard_finite (n : ℕ) : {s | OnBoard n s}.Finite
```

- `least_lengths_subsingleton` · line 12 · unverified · axioms unavailable

```lean
lemma least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
    {k | IsLeast {j | Win n j wk q bk} k}.Subsingleton
```

- `lengths_finite` · line 17 · unverified · axioms unavailable

```lean
lemma lengths_finite (n : ℕ) : (lengths n).Finite
```

- `lengths_bddAbove` · line 27 · unverified · axioms unavailable

```lean
lemma lengths_bddAbove (n : ℕ) : BddAbove (lengths n)
```

- `least_length_le_a` · line 30 · unverified · axioms unavailable

```lean
lemma least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk) (hk : IsLeast {j | Win n j wk q bk} k) :
    k ≤ a n
```

- `a_attained` · line 35 · unverified · axioms unavailable

```lean
lemma a_attained {n : ℕ} (h : (lengths n).Nonempty) :
    ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} (a n)
```

- `reach_aligned` · line 40 · unverified · axioms unavailable

```lean
lemma reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ}
    (h : Reach blk q s) : q.1 = s.1 ∨ q.2 = s.2
```

- `mate_one_start` · line 46 · unverified · axioms unavailable

```lean
lemma mate_one_start {n : ℕ} (hn : 3 ≤ n) :
    Start n (1,2) (2,1) (0,0)
```

- `mate_one_win` · line 56 · unverified · axioms unavailable

```lean
lemma mate_one_win {n : ℕ} (hn : 3 ≤ n) :
    Win n 1 (1,2) (2,1) (0,0)
```

- `mate_one_least` · line 94 · unverified · axioms unavailable

```lean
lemma mate_one_least {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {j | Win n j (1,2) (2,1) (0,0)} 1
```

- `one_le_a` · line 102 · unverified · axioms unavailable

```lean
lemma one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ a n
```

- `a_attained_of_three_le` · line 105 · unverified · axioms unavailable

```lean
lemma a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} (a n)
```

- `kAdj_symm` · line 111 · unverified · axioms unavailable

```lean
lemma kAdj_symm {u v : ℤ × ℤ} (h : KAdj u v) : KAdj v u
```

- `start_after_moves` · line 115 · unverified · axioms unavailable

```lean
lemma start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : WMove n wk q bk wk' q')
    (hb : BMove n wk' q' bk b) (hc : b ≠ q') : Start n wk' q' b
```

- `win_succ` · line 134 · unverified · axioms unavailable

```lean
lemma win_succ {n k : ℕ} {wk q bk : ℤ × ℤ}
    (h : Win n k wk q bk) : Win n (k+1) wk q bk
```

- `win_of_le` · line 144 · unverified · axioms unavailable

```lean
lemma win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ}
    (hij : i ≤ j) (h : Win n i wk q bk) : Win n j wk q bk
```

- `least_of_win_not_prev` · line 150 · unverified · axioms unavailable

```lean
lemma least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ}
    (h : Win n (k+1) wk q bk) (hprev : ¬ Win n k wk q bk) :
    IsLeast {j | Win n j wk q bk} (k+1)
```

- `previous_length` · line 158 · unverified · axioms unavailable

```lean
lemma previous_length {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk)
    (hk : IsLeast {j | Win n j wk q bk} (k+2)) :
    ∃ w r b, Start n w r b ∧ IsLeast {j | Win n j w r b} (k+1)
```

- `lengths_no_gaps` · line 177 · unverified · axioms unavailable

```lean
lemma lengths_no_gaps {n k j : ℕ} (hk : k ∈ lengths n)
    (hj : 1 ≤ j) (hjk : j ≤ k) : j ∈ lengths n
```

- `lengths_eq_interval` · line 190 · unverified · axioms unavailable

```lean
lemma lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
    lengths n = Set.Icc 1 (a n)
```

- `boardTriples_finite` · line 208 · unverified · axioms unavailable

```lean
lemma boardTriples_finite (n : ℕ) : (boardTriples n).Finite
```

- `lengths_subset_depth_image` · line 211 · unverified · axioms unavailable

```lean
lemma lengths_subset_depth_image (n : ℕ) :
    lengths n ⊆ depth n '' boardTriples n
```

- `board_ncard` · line 216 · unverified · axioms unavailable

```lean
lemma board_ncard (n : ℕ) : {s | OnBoard n s}.ncard = n^2
```

- `boardTriples_ncard` · line 228 · unverified · axioms unavailable

```lean
lemma boardTriples_ncard (n : ℕ) : (boardTriples n).ncard = n^6
```

- `a_le_board_count` · line 232 · unverified · axioms unavailable

```lean
lemma a_le_board_count {n : ℕ} (hn : 3 ≤ n) : a n ≤ n^6
```

### [`lower3.lean`](lean/lower3.lean)

**verified.**

- `OMA.A225552Work.onBoard_finite` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.onBoard_finite (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.Finite
```

- `OMA.A225552Work.least_lengths_subsingleton` · line 97 · verified · axioms `propext`

```lean
OMA.A225552Work.least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
  {k | IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k}.Subsingleton
```

- `OMA.A225552Work.lengths_finite` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_finite (n : ℕ) : (OMA.A225552Work.lengths n).Finite
```

- `OMA.A225552Work.lengths_bddAbove` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_bddAbove (n : ℕ) : BddAbove (OMA.A225552Work.lengths n)
```

- `OMA.A225552Work.least_length_le_a` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k) : k ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained {n : ℕ} (h : (OMA.A225552Work.lengths n).Nonempty) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.reach_aligned` · line 125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (h : OMA.S_oeis_a225552.Reach blk q s) :
  q.1 = s.1 ∨ q.2 = s.2
```

- `OMA.A225552Work.mate_one_start` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_start {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Start n (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_win` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_win {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Win n 1 (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_least` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_least {n : ℕ} (hn : 3 ≤ n) : IsLeast {j | OMA.S_oeis_a225552.Win n j (1, 2) (2, 1) (0, 0)} 1
```

- `OMA.A225552Work.one_le_a` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained_of_three_le` · line 190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.kAdj_symm` · line 196 · verified · axioms `propext`

```lean
OMA.A225552Work.kAdj_symm {u v : ℤ × ℤ} (h : OMA.S_oeis_a225552.KAdj u v) : OMA.S_oeis_a225552.KAdj v u
```

- `OMA.A225552Work.start_after_moves` · line 200 · verified · axioms `propext`

```lean
OMA.A225552Work.start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk wk' q') (hb : OMA.S_oeis_a225552.BMove n wk' q' bk b) (hc : b ≠ q') :
  OMA.S_oeis_a225552.Start n wk' q' b
```

- `OMA.A225552Work.win_succ` · line 219 · verified · axioms `propext`

```lean
OMA.A225552Work.win_succ {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  OMA.S_oeis_a225552.Win n (k + 1) wk q bk
```

- `OMA.A225552Work.win_of_le` · line 229 · verified · axioms `propext`

```lean
OMA.A225552Work.win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ} (hij : i ≤ j) (h : OMA.S_oeis_a225552.Win n i wk q bk) :
  OMA.S_oeis_a225552.Win n j wk q bk
```

- `OMA.A225552Work.least_of_win_not_prev` · line 235 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n (k + 1) wk q bk)
  (hprev : ¬OMA.S_oeis_a225552.Win n k wk q bk) : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 1)
```

- `OMA.A225552Work.previous_length` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.previous_length {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 2)) :
  ∃ w r b, OMA.S_oeis_a225552.Start n w r b ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j w r b} (k + 1)
```

- `OMA.A225552Work.lengths_no_gaps` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_no_gaps {n k j : ℕ} (hk : k ∈ OMA.A225552Work.lengths n) (hj : 1 ≤ j) (hjk : j ≤ k) :
  j ∈ OMA.A225552Work.lengths n
```

- `OMA.A225552Work.lengths_eq_interval` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
  OMA.A225552Work.lengths n = Set.Icc 1 (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.boardTriples_finite` · line 293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_finite (n : ℕ) : (OMA.A225552Work.boardTriples n).Finite
```

- `OMA.A225552Work.lengths_subset_depth_image` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_subset_depth_image (n : ℕ) :
  OMA.A225552Work.lengths n ⊆ OMA.A225552Work.depth n '' OMA.A225552Work.boardTriples n
```

- `OMA.A225552Work.board_ncard` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.board_ncard (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.ncard = n ^ 2
```

- `OMA.A225552Work.boardTriples_ncard` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_ncard (n : ℕ) : (OMA.A225552Work.boardTriples n).ncard = n ^ 6
```

- `OMA.A225552Work.a_le_board_count` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_board_count {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.a n ≤ n ^ 6
```

- `OMA.A225552Work.ray_right_iff` · line 333 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 + ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 + ↑j, q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_left_iff` · line 354 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 - ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 - ↑j, q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_up_iff` · line 375 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 + ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 + ↑j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.ray_down_iff` · line 396 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 - ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 - ↑j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.reach_coordinates` · line 417 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)) ∨
      (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)) ∨
        (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)) ∨
          s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.clear_horizontal_iff` · line 428 · verified · axioms none

```lean
OMA.A225552Work.clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
  (∀ (x : ℤ), lo < x → x < hi → (x, y) ≠ w) ↔ ¬(lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `OMA.A225552Work.clear_vertical_iff` · line 438 · verified · axioms none

```lean
OMA.A225552Work.clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
  (∀ (y : ℤ), lo < y → y < hi → (x, y) ≠ w) ↔ ¬(lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `OMA.A225552Work.attacked_coordinates` · line 448 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.attacked_coordinates (w q b : ℤ × ℤ) :
  OMA.S_oeis_a225552.Attacked w q b ↔
    q.1 < b.1 ∧ q.2 = b.2 ∧ ¬(q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2) ∨
      b.1 < q.1 ∧ q.2 = b.2 ∧ ¬(b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2) ∨
        q.2 < b.2 ∧ q.1 = b.1 ∧ ¬(q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1) ∨
          b.2 < q.2 ∧ q.1 = b.1 ∧ ¬(b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1)
```

- `OMA.A225552Work.reach_or_iff` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach (fun t => p₁ t ∨ p₂ t) q s ↔
    OMA.S_oeis_a225552.Reach p₁ q s ∧ OMA.S_oeis_a225552.Reach p₂ q s
```

- `OMA.A225552Work.wmove_decomposed` · line 491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
  OMA.S_oeis_a225552.WMove n w q b w' q' ↔
    q' = q ∧
        OMA.S_oeis_a225552.OnBoard n w' ∧
          OMA.S_oeis_a225552.KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬OMA.S_oeis_a225552.KAdj w' b ∨
      w' = w ∧
        OMA.S_oeis_a225552.OnBoard n q' ∧
          q' ≠ w ∧ q' ≠ b ∧ OMA.S_oeis_a225552.Attacked w q q' ∧ OMA.S_oeis_a225552.Attacked b q q'
```

- `OMA.A225552Work.mem_squares` · line 513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mem_squares (n : ℕ) (s : ℤ × ℤ) : s ∈ OMA.A225552Work.squares n ↔ OMA.S_oeis_a225552.OnBoard n s
```

- `OMA.A225552Work.mem_positions` · line 531 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mem_positions (n : ℕ) (p : OMA.A225552Work.Position) :
  p ∈ OMA.A225552Work.positions n ↔
    OMA.S_oeis_a225552.OnBoard n p.1 ∧ OMA.S_oeis_a225552.OnBoard n p.2.1 ∧ OMA.S_oeis_a225552.OnBoard n p.2.2
```

- `OMA.A225552Work.start_mem_positions` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.start_mem_positions {n : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Start n wk q bk) :
  (wk, q, bk) ∈ OMA.A225552Work.positions n
```

- `OMA.A225552Work.wmove_mem_candidates` · line 542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_mem_candidates {n : ℕ} {wk q bk w r : ℤ × ℤ} (h : OMA.S_oeis_a225552.WMove n wk q bk w r) :
  (w, r) ∈ OMA.A225552Work.candidates n wk q
```

- `OMA.A225552Work.nonStalemate_iff` · line 559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.nonStalemate_iff (n : ℕ) (wk q bk : ℤ × ℤ) :
  OMA.A225552Work.nonStalemate n wk q bk ↔
    OMA.S_oeis_a225552.Attacked wk q bk ∨ ∃ b, OMA.S_oeis_a225552.BMove n wk q bk b
```

- `OMA.A225552Work.winCheck_iff` · line 576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.winCheck_iff (n k : ℕ) (p : OMA.A225552Work.Position) :
  OMA.A225552Work.winCheck n k p = true ↔ OMA.S_oeis_a225552.Win n k p.1 p.2.1 p.2.2
```

- `OMA.A225552Work.lower_three_check` · line 599 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lower_three_check : OMA.A225552Work.winCheck 3 2 ((0, 0), (1, 0), 0, 2) = false
```

- `OMA.A225552Work.lower_three_start` · line 601 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.lower_three_start : OMA.S_oeis_a225552.Start 3 (0, 0) (1, 0) (0, 2)
```

- `OMA.A225552Work.lower_three_not_win` · line 603 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lower_three_not_win : ¬OMA.S_oeis_a225552.Win 3 2 (0, 0) (1, 0) (0, 2)
```

### [`lower_geometry.lean`](lean/unverified/lower_geometry.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a225552`

- `mate_requires_close` · line 4 · unverified · axioms unavailable

```lean
lemma mate_requires_close {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hboard : OnBoard n bk) (ha : Attacked w q bk)
    (hno : ¬ ∃ b, BMove n w q bk b) :
    |w.1-bk.1| ≤ 2 ∧ |w.2-bk.2| ≤ 2
```

- `wmove_king_distance` · line 54 · unverified · axioms unavailable

```lean
lemma wmove_king_distance {n : ℕ} {wk q bk w r : ℤ × ℤ}
    (h : WMove n wk q bk w r) : |wk.1-w.1| ≤ 1 ∧ |wk.2-w.2| ≤ 1
```

- `win_requires_king_distance` · line 61 · unverified · axioms unavailable

```lean
lemma win_requires_king_distance {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hn : 2 ≤ n) (hboard : OnBoard n bk) (h : Win n k wk q bk) :
    |wk.1-bk.1| ≤ 2*(k : ℤ)+1 ∧ |wk.2-bk.2| ≤ 2*(k : ℤ)+1
```

### [`mate-last-test.lean`](lean/mate-last-test.lean)

**verified.**

- `OMA.A225552Work.onBoard_finite` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.onBoard_finite (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.Finite
```

- `OMA.A225552Work.least_lengths_subsingleton` · line 13 · verified · axioms `propext`

```lean
OMA.A225552Work.least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
  {k | IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k}.Subsingleton
```

- `OMA.A225552Work.lengths_finite` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_finite (n : ℕ) : (OMA.A225552Work.lengths n).Finite
```

- `OMA.A225552Work.lengths_bddAbove` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_bddAbove (n : ℕ) : BddAbove (OMA.A225552Work.lengths n)
```

- `OMA.A225552Work.least_length_le_a` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k) : k ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained {n : ℕ} (h : (OMA.A225552Work.lengths n).Nonempty) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.reach_aligned` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (h : OMA.S_oeis_a225552.Reach blk q s) :
  q.1 = s.1 ∨ q.2 = s.2
```

- `OMA.A225552Work.mate_one_start` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_start {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Start n (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_win` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_win {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Win n 1 (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_least` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_least {n : ℕ} (hn : 3 ≤ n) : IsLeast {j | OMA.S_oeis_a225552.Win n j (1, 2) (2, 1) (0, 0)} 1
```

- `OMA.A225552Work.one_le_a` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained_of_three_le` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.kAdj_symm` · line 112 · verified · axioms `propext`

```lean
OMA.A225552Work.kAdj_symm {u v : ℤ × ℤ} (h : OMA.S_oeis_a225552.KAdj u v) : OMA.S_oeis_a225552.KAdj v u
```

- `OMA.A225552Work.start_after_moves` · line 116 · verified · axioms `propext`

```lean
OMA.A225552Work.start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk wk' q') (hb : OMA.S_oeis_a225552.BMove n wk' q' bk b) (hc : b ≠ q') :
  OMA.S_oeis_a225552.Start n wk' q' b
```

- `OMA.A225552Work.win_succ` · line 135 · verified · axioms `propext`

```lean
OMA.A225552Work.win_succ {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  OMA.S_oeis_a225552.Win n (k + 1) wk q bk
```

- `OMA.A225552Work.win_of_le` · line 145 · verified · axioms `propext`

```lean
OMA.A225552Work.win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ} (hij : i ≤ j) (h : OMA.S_oeis_a225552.Win n i wk q bk) :
  OMA.S_oeis_a225552.Win n j wk q bk
```

- `OMA.A225552Work.least_of_win_not_prev` · line 151 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n (k + 1) wk q bk)
  (hprev : ¬OMA.S_oeis_a225552.Win n k wk q bk) : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 1)
```

- `OMA.A225552Work.previous_length` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.previous_length {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 2)) :
  ∃ w r b, OMA.S_oeis_a225552.Start n w r b ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j w r b} (k + 1)
```

- `OMA.A225552Work.lengths_no_gaps` · line 178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_no_gaps {n k j : ℕ} (hk : k ∈ OMA.A225552Work.lengths n) (hj : 1 ≤ j) (hjk : j ≤ k) :
  j ∈ OMA.A225552Work.lengths n
```

- `OMA.A225552Work.lengths_eq_interval` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
  OMA.A225552Work.lengths n = Set.Icc 1 (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.boardTriples_finite` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_finite (n : ℕ) : (OMA.A225552Work.boardTriples n).Finite
```

- `OMA.A225552Work.lengths_subset_depth_image` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_subset_depth_image (n : ℕ) :
  OMA.A225552Work.lengths n ⊆ OMA.A225552Work.depth n '' OMA.A225552Work.boardTriples n
```

- `OMA.A225552Work.board_ncard` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.board_ncard (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.ncard = n ^ 2
```

- `OMA.A225552Work.boardTriples_ncard` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_ncard (n : ℕ) : (OMA.A225552Work.boardTriples n).ncard = n ^ 6
```

- `OMA.A225552Work.a_le_board_count` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_board_count {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.a n ≤ n ^ 6
```

- `OMA.A225552Work.ray_right_iff` · line 250 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 + ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 + ↑j, q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_left_iff` · line 271 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 - ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 - ↑j, q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_up_iff` · line 292 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 + ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 + ↑j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.ray_down_iff` · line 313 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 - ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 - ↑j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.reach_coordinates` · line 334 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)) ∨
      (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)) ∨
        (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)) ∨
          s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.clear_horizontal_iff` · line 345 · verified · axioms none

```lean
OMA.A225552Work.clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
  (∀ (x : ℤ), lo < x → x < hi → (x, y) ≠ w) ↔ ¬(lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `OMA.A225552Work.clear_vertical_iff` · line 355 · verified · axioms none

```lean
OMA.A225552Work.clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
  (∀ (y : ℤ), lo < y → y < hi → (x, y) ≠ w) ↔ ¬(lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `OMA.A225552Work.attacked_coordinates` · line 365 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.attacked_coordinates (w q b : ℤ × ℤ) :
  OMA.S_oeis_a225552.Attacked w q b ↔
    q.1 < b.1 ∧ q.2 = b.2 ∧ ¬(q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2) ∨
      b.1 < q.1 ∧ q.2 = b.2 ∧ ¬(b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2) ∨
        q.2 < b.2 ∧ q.1 = b.1 ∧ ¬(q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1) ∨
          b.2 < q.2 ∧ q.1 = b.1 ∧ ¬(b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1)
```

- `OMA.A225552Work.reach_or_iff` · line 393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach (fun t => p₁ t ∨ p₂ t) q s ↔
    OMA.S_oeis_a225552.Reach p₁ q s ∧ OMA.S_oeis_a225552.Reach p₂ q s
```

- `OMA.A225552Work.wmove_decomposed` · line 408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
  OMA.S_oeis_a225552.WMove n w q b w' q' ↔
    q' = q ∧
        OMA.S_oeis_a225552.OnBoard n w' ∧
          OMA.S_oeis_a225552.KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬OMA.S_oeis_a225552.KAdj w' b ∨
      w' = w ∧
        OMA.S_oeis_a225552.OnBoard n q' ∧
          q' ≠ w ∧ q' ≠ b ∧ OMA.S_oeis_a225552.Attacked w q q' ∧ OMA.S_oeis_a225552.Attacked b q q'
```

- `OMA.A225552Work.mate_requires_close` · line 425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_requires_close {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n) (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (ha : OMA.S_oeis_a225552.Attacked w q bk) (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w q bk b) :
  |w.1 - bk.1| ≤ 2 ∧ |w.2 - bk.2| ≤ 2
```

- `OMA.A225552Work.wmove_king_distance` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_king_distance {n : ℕ} {wk q bk w r : ℤ × ℤ} (h : OMA.S_oeis_a225552.WMove n wk q bk w r) :
  |wk.1 - w.1| ≤ 1 ∧ |wk.2 - w.2| ≤ 1
```

- `OMA.A225552Work.win_requires_king_distance` · line 482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_requires_king_distance {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
  (hboard : OMA.S_oeis_a225552.OnBoard n bk) (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  |wk.1 - bk.1| ≤ 2 * ↑k + 1 ∧ |wk.2 - bk.2| ≤ 2 * ↑k + 1
```

- `OMA.A225552Work.mate_requires_edge` · line 507 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_requires_edge {n : ℕ} {w q bk : ℤ × ℤ} (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (hsep : ¬(|w.1 - bk.1| ≤ 1 ∧ |w.2 - bk.2| ≤ 1)) (ha : OMA.S_oeis_a225552.Attacked w q bk)
  (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w q bk b) : bk.1 = 0 ∨ bk.1 = ↑n - 1 ∨ bk.2 = 0 ∨ bk.2 = ↑n - 1
```

- `OMA.A225552Work.wmove_kings_separated` · line 548 · verified · axioms `propext`

```lean
OMA.A225552Work.wmove_kings_separated {n : ℕ} {wk q bk w r : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk w r) : ¬(|w.1 - bk.1| ≤ 1 ∧ |w.2 - bk.2| ≤ 1)
```

- `OMA.A225552Work.interior_not_win` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.interior_not_win {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hinterior : ↑k ≤ bk.1 ∧ bk.1 < ↑n - ↑k ∧ ↑k ≤ bk.2 ∧ bk.2 < ↑n - ↑k) : ¬OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.strip_black` · line 583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_black {n : ℕ} {y z x t : ℤ} {b : ℤ × ℤ} (hx : 0 ≤ x ∧ x ≤ 1) (ht : t ≤ y - 2) (hz : y - 1 ≤ z)
  (h : OMA.S_oeis_a225552.BMove n (1, y) (2, z) (x, t) b) : 0 ≤ b.1 ∧ b.1 ≤ 1 ∧ b.2 ≤ y - 2 ∧ b ≠ (2, z)
```

- `OMA.A225552Work.strip_checked_black` · line 592 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_checked_black {n : ℕ} {y : ℤ} {b : ℤ × ℤ}
  (h : OMA.S_oeis_a225552.BMove n (1, y) (2, y - 2) (0, y - 2) b) : 0 ≤ b.1 ∧ b.1 ≤ 1 ∧ b.2 ≤ y - 3 ∧ b ≠ (2, y - 2)
```

- `OMA.A225552Work.strip_king_move` · line 600 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_king_move {n : ℕ} {y z x t : ℤ} (hn : 3 ≤ n) (hy : 3 ≤ y ∧ y < ↑n) (hx : 0 ≤ x ∧ x ≤ 1)
  (ht : t ≤ y - 3) : OMA.S_oeis_a225552.WMove n (1, y) (2, z) (x, t) (1, y - 1) (2, z)
```

- `OMA.A225552Work.strip_rook_move` · line 608 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_rook_move {n : ℕ} {y z z' x t : ℤ} (hx : 0 ≤ x ∧ x ≤ 1) (hz' : 0 ≤ z' ∧ z' < ↑n) (hn : 3 ≤ n)
  (hne : z' ≠ z) : OMA.S_oeis_a225552.WMove n (1, y) (2, z) (x, t) (1, y) (2, z')
```

- `OMA.A225552Work.strip_has_reply` · line 617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_has_reply {n : ℕ} {y z x t : ℤ} (hn : 3 ≤ n) (hy : 2 ≤ y) (hx : 0 ≤ x ∧ x ≤ 1)
  (ht : 0 ≤ t ∧ t ≤ y - 2 ∧ t < ↑n) (hz : y - 1 ≤ z) : ∃ b, OMA.S_oeis_a225552.BMove n (1, y) (2, z) (x, t) b
```

- `OMA.A225552Work.strip_win` · line 627 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_win (n Y : ℕ) (hn : 3 ≤ n) (hy : 2 ≤ Y ∧ Y < n) (z x t : ℤ) (hz : ↑Y - 1 ≤ z ∧ z < ↑n)
  (hx : 0 ≤ x ∧ x ≤ 1) (ht : 0 ≤ t ∧ t ≤ ↑Y - 2) : OMA.S_oeis_a225552.Win n (3 * Y - 4) (1, ↑Y) (2, z) (x, t)
```

- `OMA.A225552Work.bottom_reply` · line 698 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.bottom_reply {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n) (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (hb : bk.2 = 0 ∨ bk.2 = 1) (hw : 3 ≤ w.2) : ∃ b, OMA.S_oeis_a225552.BMove n w q bk b ∧ (b.2 = 0 ∨ b.2 = 1)
```

- `OMA.A225552Work.bottom_not_win` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.bottom_not_win {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n) (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (hb : bk.2 = 0 ∨ bk.2 = 1) (hfar : ↑k + 3 ≤ wk.2) : ¬OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.linear_lower_bound` · line 735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.linear_lower_bound {n : ℕ} (hn : 3 ≤ n) : n - 3 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.horizontal_mate_near` · line 764 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.horizontal_mate_near {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n) (hb : OMA.S_oeis_a225552.OnBoard n bk)
  (hx : q.1 ≠ bk.1) (hy : q.2 = bk.2) (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w q bk b) : |w.1 - bk.1| ≤ 1
```

- `OMA.A225552Work.vertical_mate_near` · line 779 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.vertical_mate_near {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n) (hb : OMA.S_oeis_a225552.OnBoard n bk)
  (hx : q.1 = bk.1) (hy : q.2 ≠ bk.2) (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w q bk b) : |w.2 - bk.2| ≤ 1
```

- `OMA.A225552Work.mate_keeps_king` · line 794 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_keeps_king {n : ℕ} {wk q bk w r : ℤ × ℤ} (hn : 2 ≤ n) (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hm : OMA.S_oeis_a225552.WMove n wk q bk w r) (ha : OMA.S_oeis_a225552.Attacked w r bk)
  (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w r bk b) : w = wk
```

- `OMA.A225552Work.bottom_not_win_sharp` · line 819 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.bottom_not_win_sharp {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n) (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hb : bk.2 = 0 ∨ bk.2 = 1) (hfar : ↑k + 2 ≤ wk.2) : ¬OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.linear_lower_bound_sharp` · line 849 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.linear_lower_bound_sharp {n : ℕ} (hn : 3 ≤ n) : n - 2 ≤ OMA.S_oeis_a225552.a n
```

### [`mate_last.lean`](lean/unverified/mate_last.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a225552`

- `horizontal_mate_near` · line 4 · unverified · axioms unavailable

```lean
lemma horizontal_mate_near {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hb : OnBoard n bk) (hx : q.1 ≠ bk.1) (hy : q.2 = bk.2)
    (hno : ¬ ∃ b, BMove n w q bk b) : |w.1-bk.1| ≤ 1
```

- `vertical_mate_near` · line 19 · unverified · axioms unavailable

```lean
lemma vertical_mate_near {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hb : OnBoard n bk) (hx : q.1 = bk.1) (hy : q.2 ≠ bk.2)
    (hno : ¬ ∃ b, BMove n w q bk b) : |w.2-bk.2| ≤ 1
```

- `mate_keeps_king` · line 34 · unverified · axioms unavailable

```lean
lemma mate_keeps_king {n : ℕ} {wk q bk w r : ℤ × ℤ} (hn : 2 ≤ n)
    (hs : Start n wk q bk) (hm : WMove n wk q bk w r)
    (ha : Attacked w r bk) (hno : ¬ ∃ b, BMove n w r bk b) : w = wk
```

- `bottom_not_win_sharp` · line 59 · unverified · axioms unavailable

```lean
lemma bottom_not_win_sharp {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hs : Start n wk q bk) (hb : bk.2 = 0 ∨ bk.2 = 1)
    (hfar : (k:ℤ)+2 ≤ wk.2) : ¬ Win n k wk q bk
```

- `linear_lower_bound_sharp` · line 89 · unverified · axioms unavailable

```lean
lemma linear_lower_bound_sharp {n : ℕ} (hn : 3 ≤ n) : n-2 ≤ a n
```

### [`period.lean`](lean/unverified/period.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a225552`

- `targetValue_step` · line 7 · unverified · axioms unavailable

```lean
lemma targetValue_step (n : ℕ) : targetValue (n+6) = targetValue n + 14
```

- `formula_of_six_step` · line 12 · unverified · axioms unavailable

```lean
lemma formula_of_six_step
    (hbase : ∀ n : ℕ, 25 ≤ n → n ≤ 30 → (a n : ℤ) = targetValue n)
    (hstep : ∀ n : ℕ, 25 ≤ n → a (n+6) = a n+14) :
    ∀ n : ℕ, 24 < n → (a n : ℤ) = targetValue n
```

### [`prove3.lean`](lean/prove3.lean)

**verified.**

- `OMA.A225552Work.onBoard_finite` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.onBoard_finite (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.Finite
```

- `OMA.A225552Work.least_lengths_subsingleton` · line 97 · verified · axioms `propext`

```lean
OMA.A225552Work.least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
  {k | IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k}.Subsingleton
```

- `OMA.A225552Work.lengths_finite` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_finite (n : ℕ) : (OMA.A225552Work.lengths n).Finite
```

- `OMA.A225552Work.lengths_bddAbove` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_bddAbove (n : ℕ) : BddAbove (OMA.A225552Work.lengths n)
```

- `OMA.A225552Work.least_length_le_a` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k) : k ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained {n : ℕ} (h : (OMA.A225552Work.lengths n).Nonempty) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.reach_aligned` · line 125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (h : OMA.S_oeis_a225552.Reach blk q s) :
  q.1 = s.1 ∨ q.2 = s.2
```

- `OMA.A225552Work.mate_one_start` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_start {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Start n (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_win` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_win {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Win n 1 (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_least` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_least {n : ℕ} (hn : 3 ≤ n) : IsLeast {j | OMA.S_oeis_a225552.Win n j (1, 2) (2, 1) (0, 0)} 1
```

- `OMA.A225552Work.one_le_a` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained_of_three_le` · line 190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.kAdj_symm` · line 196 · verified · axioms `propext`

```lean
OMA.A225552Work.kAdj_symm {u v : ℤ × ℤ} (h : OMA.S_oeis_a225552.KAdj u v) : OMA.S_oeis_a225552.KAdj v u
```

- `OMA.A225552Work.start_after_moves` · line 200 · verified · axioms `propext`

```lean
OMA.A225552Work.start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk wk' q') (hb : OMA.S_oeis_a225552.BMove n wk' q' bk b) (hc : b ≠ q') :
  OMA.S_oeis_a225552.Start n wk' q' b
```

- `OMA.A225552Work.win_succ` · line 219 · verified · axioms `propext`

```lean
OMA.A225552Work.win_succ {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  OMA.S_oeis_a225552.Win n (k + 1) wk q bk
```

- `OMA.A225552Work.win_of_le` · line 229 · verified · axioms `propext`

```lean
OMA.A225552Work.win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ} (hij : i ≤ j) (h : OMA.S_oeis_a225552.Win n i wk q bk) :
  OMA.S_oeis_a225552.Win n j wk q bk
```

- `OMA.A225552Work.least_of_win_not_prev` · line 235 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n (k + 1) wk q bk)
  (hprev : ¬OMA.S_oeis_a225552.Win n k wk q bk) : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 1)
```

- `OMA.A225552Work.previous_length` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.previous_length {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 2)) :
  ∃ w r b, OMA.S_oeis_a225552.Start n w r b ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j w r b} (k + 1)
```

- `OMA.A225552Work.lengths_no_gaps` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_no_gaps {n k j : ℕ} (hk : k ∈ OMA.A225552Work.lengths n) (hj : 1 ≤ j) (hjk : j ≤ k) :
  j ∈ OMA.A225552Work.lengths n
```

- `OMA.A225552Work.lengths_eq_interval` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
  OMA.A225552Work.lengths n = Set.Icc 1 (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.boardTriples_finite` · line 293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_finite (n : ℕ) : (OMA.A225552Work.boardTriples n).Finite
```

- `OMA.A225552Work.lengths_subset_depth_image` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_subset_depth_image (n : ℕ) :
  OMA.A225552Work.lengths n ⊆ OMA.A225552Work.depth n '' OMA.A225552Work.boardTriples n
```

- `OMA.A225552Work.board_ncard` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.board_ncard (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.ncard = n ^ 2
```

- `OMA.A225552Work.boardTriples_ncard` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_ncard (n : ℕ) : (OMA.A225552Work.boardTriples n).ncard = n ^ 6
```

- `OMA.A225552Work.a_le_board_count` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_board_count {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.a n ≤ n ^ 6
```

- `OMA.A225552Work.ray_right_iff` · line 333 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 + ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 + ↑j, q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_left_iff` · line 354 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 - ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 - ↑j, q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_up_iff` · line 375 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 + ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 + ↑j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.ray_down_iff` · line 396 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 - ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 - ↑j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.reach_coordinates` · line 417 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)) ∨
      (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)) ∨
        (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)) ∨
          s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.clear_horizontal_iff` · line 428 · verified · axioms none

```lean
OMA.A225552Work.clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
  (∀ (x : ℤ), lo < x → x < hi → (x, y) ≠ w) ↔ ¬(lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `OMA.A225552Work.clear_vertical_iff` · line 438 · verified · axioms none

```lean
OMA.A225552Work.clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
  (∀ (y : ℤ), lo < y → y < hi → (x, y) ≠ w) ↔ ¬(lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `OMA.A225552Work.attacked_coordinates` · line 448 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.attacked_coordinates (w q b : ℤ × ℤ) :
  OMA.S_oeis_a225552.Attacked w q b ↔
    q.1 < b.1 ∧ q.2 = b.2 ∧ ¬(q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2) ∨
      b.1 < q.1 ∧ q.2 = b.2 ∧ ¬(b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2) ∨
        q.2 < b.2 ∧ q.1 = b.1 ∧ ¬(q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1) ∨
          b.2 < q.2 ∧ q.1 = b.1 ∧ ¬(b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1)
```

- `OMA.A225552Work.reach_or_iff` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach (fun t => p₁ t ∨ p₂ t) q s ↔
    OMA.S_oeis_a225552.Reach p₁ q s ∧ OMA.S_oeis_a225552.Reach p₂ q s
```

- `OMA.A225552Work.wmove_decomposed` · line 491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
  OMA.S_oeis_a225552.WMove n w q b w' q' ↔
    q' = q ∧
        OMA.S_oeis_a225552.OnBoard n w' ∧
          OMA.S_oeis_a225552.KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬OMA.S_oeis_a225552.KAdj w' b ∨
      w' = w ∧
        OMA.S_oeis_a225552.OnBoard n q' ∧
          q' ≠ w ∧ q' ≠ b ∧ OMA.S_oeis_a225552.Attacked w q q' ∧ OMA.S_oeis_a225552.Attacked b q q'
```

- `OMA.A225552Work.mem_squares` · line 513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mem_squares (n : ℕ) (s : ℤ × ℤ) : s ∈ OMA.A225552Work.squares n ↔ OMA.S_oeis_a225552.OnBoard n s
```

- `OMA.A225552Work.mem_positions` · line 531 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mem_positions (n : ℕ) (p : OMA.A225552Work.Position) :
  p ∈ OMA.A225552Work.positions n ↔
    OMA.S_oeis_a225552.OnBoard n p.1 ∧ OMA.S_oeis_a225552.OnBoard n p.2.1 ∧ OMA.S_oeis_a225552.OnBoard n p.2.2
```

- `OMA.A225552Work.start_mem_positions` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.start_mem_positions {n : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Start n wk q bk) :
  (wk, q, bk) ∈ OMA.A225552Work.positions n
```

- `OMA.A225552Work.wmove_mem_candidates` · line 542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_mem_candidates {n : ℕ} {wk q bk w r : ℤ × ℤ} (h : OMA.S_oeis_a225552.WMove n wk q bk w r) :
  (w, r) ∈ OMA.A225552Work.candidates n wk q
```

- `OMA.A225552Work.nonStalemate_iff` · line 559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.nonStalemate_iff (n : ℕ) (wk q bk : ℤ × ℤ) :
  OMA.A225552Work.nonStalemate n wk q bk ↔
    OMA.S_oeis_a225552.Attacked wk q bk ∨ ∃ b, OMA.S_oeis_a225552.BMove n wk q bk b
```

- `OMA.A225552Work.winCheck_iff` · line 576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.winCheck_iff (n k : ℕ) (p : OMA.A225552Work.Position) :
  OMA.A225552Work.winCheck n k p = true ↔ OMA.S_oeis_a225552.Win n k p.1 p.2.1 p.2.2
```

- `OMA.A225552Work.upper_three` · line 599 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.upper_three (p : OMA.A225552Work.Position) :
  p ∈ OMA.A225552Work.positions 3 → OMA.S_oeis_a225552.Start 3 p.1 p.2.1 p.2.2 → OMA.A225552Work.winCheck 3 3 p = true
```

- `OMA.A225552Work.lower_three` · line 604 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lower_three : OMA.A225552Work.winCheck 3 2 ((0, 0), (1, 0), 0, 2) = false
```

### [`rank.lean`](lean/unverified/rank.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a225552`

- `win_of_rank_certificate` · line 17 · unverified · axioms unavailable

```lean
lemma win_of_rank_certificate (n : ℕ) (rank : Position → ℕ)
    (policy : Position → (ℤ × ℤ) × (ℤ × ℤ))
    (h : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → rankStep n rank policy p) :
    ∀ p, Start n p.1 p.2.1 p.2.2 → Win n (rank p) p.1 p.2.1 p.2.2
```

- `a_le_of_all_start_win` · line 39 · unverified · axioms unavailable

```lean
lemma a_le_of_all_start_win {n k : ℕ}
    (h : ∀ wk q bk, Start n wk q bk → Win n k wk q bk) : a n ≤ k
```

- `a_le_of_rank_certificate` · line 46 · unverified · axioms unavailable

```lean
lemma a_le_of_rank_certificate (n k : ℕ) (rank : Position → ℕ)
    (policy : Position → (ℤ × ℤ) × (ℤ × ℤ))
    (hc : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → rankStep n rank policy p)
    (hb : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → rank p ≤ k) : a n ≤ k
```

- `rank_le_of_win` · line 67 · unverified · axioms unavailable

```lean
lemma rank_le_of_win (n : ℕ) (rank : Position → ℕ)
    (hc : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → lowerRankStep n rank p)
    {k : ℕ} {wk q bk : ℤ × ℤ} (hs : Start n wk q bk) (hw : Win n k wk q bk) :
    rank (wk,q,bk) ≤ k
```

- `a_eq_of_rank_certificates` · line 85 · unverified · axioms unavailable

```lean
lemma a_eq_of_rank_certificates (n t : ℕ) (rank : Position → ℕ)
    (policy : Position → (ℤ × ℤ) × (ℤ × ℤ))
    (hu : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → rankStep n rank policy p)
    (hl : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → lowerRankStep n rank p)
    (hb : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → rank p ≤ t)
    (he : ∃ wk q bk, Start n wk q bk ∧ rank (wk,q,bk) = t) : a n = t
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.A225552Work.onBoard_finite` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.onBoard_finite (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.Finite
```

- `OMA.A225552Work.least_lengths_subsingleton` · line 14 · verified · axioms `propext`

```lean
OMA.A225552Work.least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
  {k | IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k}.Subsingleton
```

- `OMA.A225552Work.lengths_finite` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_finite (n : ℕ) : (OMA.A225552Work.lengths n).Finite
```

- `OMA.A225552Work.lengths_bddAbove` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_bddAbove (n : ℕ) : BddAbove (OMA.A225552Work.lengths n)
```

- `OMA.A225552Work.least_length_le_a` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k) : k ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained {n : ℕ} (h : (OMA.A225552Work.lengths n).Nonempty) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.reach_aligned` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (h : OMA.S_oeis_a225552.Reach blk q s) :
  q.1 = s.1 ∨ q.2 = s.2
```

- `OMA.A225552Work.mate_one_start` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_start {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Start n (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_win` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_win {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Win n 1 (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_least` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_least {n : ℕ} (hn : 3 ≤ n) : IsLeast {j | OMA.S_oeis_a225552.Win n j (1, 2) (2, 1) (0, 0)} 1
```

- `OMA.A225552Work.one_le_a` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained_of_three_le` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.kAdj_symm` · line 113 · verified · axioms `propext`

```lean
OMA.A225552Work.kAdj_symm {u v : ℤ × ℤ} (h : OMA.S_oeis_a225552.KAdj u v) : OMA.S_oeis_a225552.KAdj v u
```

- `OMA.A225552Work.start_after_moves` · line 117 · verified · axioms `propext`

```lean
OMA.A225552Work.start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk wk' q') (hb : OMA.S_oeis_a225552.BMove n wk' q' bk b) (hc : b ≠ q') :
  OMA.S_oeis_a225552.Start n wk' q' b
```

- `OMA.A225552Work.win_succ` · line 136 · verified · axioms `propext`

```lean
OMA.A225552Work.win_succ {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  OMA.S_oeis_a225552.Win n (k + 1) wk q bk
```

- `OMA.A225552Work.win_of_le` · line 146 · verified · axioms `propext`

```lean
OMA.A225552Work.win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ} (hij : i ≤ j) (h : OMA.S_oeis_a225552.Win n i wk q bk) :
  OMA.S_oeis_a225552.Win n j wk q bk
```

- `OMA.A225552Work.least_of_win_not_prev` · line 152 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n (k + 1) wk q bk)
  (hprev : ¬OMA.S_oeis_a225552.Win n k wk q bk) : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 1)
```

- `OMA.A225552Work.previous_length` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.previous_length {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 2)) :
  ∃ w r b, OMA.S_oeis_a225552.Start n w r b ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j w r b} (k + 1)
```

- `OMA.A225552Work.lengths_no_gaps` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_no_gaps {n k j : ℕ} (hk : k ∈ OMA.A225552Work.lengths n) (hj : 1 ≤ j) (hjk : j ≤ k) :
  j ∈ OMA.A225552Work.lengths n
```

- `OMA.A225552Work.lengths_eq_interval` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
  OMA.A225552Work.lengths n = Set.Icc 1 (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.boardTriples_finite` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_finite (n : ℕ) : (OMA.A225552Work.boardTriples n).Finite
```

- `OMA.A225552Work.lengths_subset_depth_image` · line 213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_subset_depth_image (n : ℕ) :
  OMA.A225552Work.lengths n ⊆ OMA.A225552Work.depth n '' OMA.A225552Work.boardTriples n
```

- `OMA.A225552Work.board_ncard` · line 218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.board_ncard (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.ncard = n ^ 2
```

- `OMA.A225552Work.boardTriples_ncard` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_ncard (n : ℕ) : (OMA.A225552Work.boardTriples n).ncard = n ^ 6
```

- `OMA.A225552Work.a_le_board_count` · line 234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_board_count {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.a n ≤ n ^ 6
```

- `OMA.A225552Work.ray_right_iff` · line 250 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 + ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 + ↑j, q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_left_iff` · line 271 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 - ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 - ↑j, q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_up_iff` · line 292 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 + ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 + ↑j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.ray_down_iff` · line 313 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 - ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 - ↑j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.reach_coordinates` · line 334 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)) ∨
      (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)) ∨
        (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)) ∨
          s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.clear_horizontal_iff` · line 345 · verified · axioms none

```lean
OMA.A225552Work.clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
  (∀ (x : ℤ), lo < x → x < hi → (x, y) ≠ w) ↔ ¬(lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `OMA.A225552Work.clear_vertical_iff` · line 355 · verified · axioms none

```lean
OMA.A225552Work.clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
  (∀ (y : ℤ), lo < y → y < hi → (x, y) ≠ w) ↔ ¬(lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `OMA.A225552Work.attacked_coordinates` · line 365 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.attacked_coordinates (w q b : ℤ × ℤ) :
  OMA.S_oeis_a225552.Attacked w q b ↔
    q.1 < b.1 ∧ q.2 = b.2 ∧ ¬(q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2) ∨
      b.1 < q.1 ∧ q.2 = b.2 ∧ ¬(b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2) ∨
        q.2 < b.2 ∧ q.1 = b.1 ∧ ¬(q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1) ∨
          b.2 < q.2 ∧ q.1 = b.1 ∧ ¬(b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1)
```

- `OMA.A225552Work.reach_or_iff` · line 393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach (fun t => p₁ t ∨ p₂ t) q s ↔
    OMA.S_oeis_a225552.Reach p₁ q s ∧ OMA.S_oeis_a225552.Reach p₂ q s
```

- `OMA.A225552Work.wmove_decomposed` · line 408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
  OMA.S_oeis_a225552.WMove n w q b w' q' ↔
    q' = q ∧
        OMA.S_oeis_a225552.OnBoard n w' ∧
          OMA.S_oeis_a225552.KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬OMA.S_oeis_a225552.KAdj w' b ∨
      w' = w ∧
        OMA.S_oeis_a225552.OnBoard n q' ∧
          q' ≠ w ∧ q' ≠ b ∧ OMA.S_oeis_a225552.Attacked w q q' ∧ OMA.S_oeis_a225552.Attacked b q q'
```

- `OMA.A225552Work.mem_squares` · line 430 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mem_squares (n : ℕ) (s : ℤ × ℤ) : s ∈ OMA.A225552Work.squares n ↔ OMA.S_oeis_a225552.OnBoard n s
```

- `OMA.A225552Work.mem_positions` · line 448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mem_positions (n : ℕ) (p : OMA.A225552Work.Position) :
  p ∈ OMA.A225552Work.positions n ↔
    OMA.S_oeis_a225552.OnBoard n p.1 ∧ OMA.S_oeis_a225552.OnBoard n p.2.1 ∧ OMA.S_oeis_a225552.OnBoard n p.2.2
```

- `OMA.A225552Work.start_mem_positions` · line 452 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.start_mem_positions {n : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Start n wk q bk) :
  (wk, q, bk) ∈ OMA.A225552Work.positions n
```

- `OMA.A225552Work.wmove_mem_candidates` · line 459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_mem_candidates {n : ℕ} {wk q bk w r : ℤ × ℤ} (h : OMA.S_oeis_a225552.WMove n wk q bk w r) :
  (w, r) ∈ OMA.A225552Work.candidates n wk q
```

- `OMA.A225552Work.nonStalemate_iff` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.nonStalemate_iff (n : ℕ) (wk q bk : ℤ × ℤ) :
  OMA.A225552Work.nonStalemate n wk q bk ↔
    OMA.S_oeis_a225552.Attacked wk q bk ∨ ∃ b, OMA.S_oeis_a225552.BMove n wk q bk b
```

- `OMA.A225552Work.winCheck_iff` · line 493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.winCheck_iff (n k : ℕ) (p : OMA.A225552Work.Position) :
  OMA.A225552Work.winCheck n k p = true ↔ OMA.S_oeis_a225552.Win n k p.1 p.2.1 p.2.2
```

- `OMA.A225552Work.win_of_rank_certificate` · line 527 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_of_rank_certificate (n : ℕ) (rank : OMA.A225552Work.Position → ℕ)
  (policy : OMA.A225552Work.Position → (ℤ × ℤ) × ℤ × ℤ)
  (h :
    ∀ p ∈ OMA.A225552Work.positions n,
      OMA.S_oeis_a225552.Start n p.1 p.2.1 p.2.2 → OMA.A225552Work.rankStep n rank policy p)
  (p : OMA.A225552Work.Position) :
  OMA.S_oeis_a225552.Start n p.1 p.2.1 p.2.2 → OMA.S_oeis_a225552.Win n (rank p) p.1 p.2.1 p.2.2
```

- `OMA.A225552Work.a_le_of_all_start_win` · line 549 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_of_all_start_win {n k : ℕ}
  (h : ∀ (wk q bk : ℤ × ℤ), OMA.S_oeis_a225552.Start n wk q bk → OMA.S_oeis_a225552.Win n k wk q bk) :
  OMA.S_oeis_a225552.a n ≤ k
```

- `OMA.A225552Work.a_le_of_rank_certificate` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_of_rank_certificate (n k : ℕ) (rank : OMA.A225552Work.Position → ℕ)
  (policy : OMA.A225552Work.Position → (ℤ × ℤ) × ℤ × ℤ)
  (hc :
    ∀ p ∈ OMA.A225552Work.positions n,
      OMA.S_oeis_a225552.Start n p.1 p.2.1 p.2.2 → OMA.A225552Work.rankStep n rank policy p)
  (hb : ∀ p ∈ OMA.A225552Work.positions n, OMA.S_oeis_a225552.Start n p.1 p.2.1 p.2.2 → rank p ≤ k) :
  OMA.S_oeis_a225552.a n ≤ k
```

- `OMA.A225552Work.rank_le_of_win` · line 577 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.rank_le_of_win (n : ℕ) (rank : OMA.A225552Work.Position → ℕ)
  (hc :
    ∀ p ∈ OMA.A225552Work.positions n,
      OMA.S_oeis_a225552.Start n p.1 p.2.1 p.2.2 → OMA.A225552Work.lowerRankStep n rank p)
  {k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk) (hw : OMA.S_oeis_a225552.Win n k wk q bk) :
  rank (wk, q, bk) ≤ k
```

- `OMA.A225552Work.a_eq_of_rank_certificates` · line 595 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_eq_of_rank_certificates (n t : ℕ) (rank : OMA.A225552Work.Position → ℕ)
  (policy : OMA.A225552Work.Position → (ℤ × ℤ) × ℤ × ℤ)
  (hu :
    ∀ p ∈ OMA.A225552Work.positions n,
      OMA.S_oeis_a225552.Start n p.1 p.2.1 p.2.2 → OMA.A225552Work.rankStep n rank policy p)
  (hl :
    ∀ p ∈ OMA.A225552Work.positions n,
      OMA.S_oeis_a225552.Start n p.1 p.2.1 p.2.2 → OMA.A225552Work.lowerRankStep n rank p)
  (hb : ∀ p ∈ OMA.A225552Work.positions n, OMA.S_oeis_a225552.Start n p.1 p.2.1 p.2.2 → rank p ≤ t)
  (he : ∃ wk q bk, OMA.S_oeis_a225552.Start n wk q bk ∧ rank (wk, q, bk) = t) : OMA.S_oeis_a225552.a n = t
```

- `OMA.A225552Work.mate_requires_close` · line 614 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_requires_close {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n) (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (ha : OMA.S_oeis_a225552.Attacked w q bk) (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w q bk b) :
  |w.1 - bk.1| ≤ 2 ∧ |w.2 - bk.2| ≤ 2
```

- `OMA.A225552Work.wmove_king_distance` · line 664 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_king_distance {n : ℕ} {wk q bk w r : ℤ × ℤ} (h : OMA.S_oeis_a225552.WMove n wk q bk w r) :
  |wk.1 - w.1| ≤ 1 ∧ |wk.2 - w.2| ≤ 1
```

- `OMA.A225552Work.win_requires_king_distance` · line 671 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_requires_king_distance {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
  (hboard : OMA.S_oeis_a225552.OnBoard n bk) (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  |wk.1 - bk.1| ≤ 2 * ↑k + 1 ∧ |wk.2 - bk.2| ≤ 2 * ↑k + 1
```

- `OMA.A225552Work.SquareInvolution.inv` · line 696 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.inv {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (self : OMA.A225552Work.SquareInvolution n f) :
  Function.Involutive f
```

- `OMA.A225552Work.SquareInvolution.board` · line 697 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.board {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (self : OMA.A225552Work.SquareInvolution n f)
  (s : ℤ × ℤ) : OMA.S_oeis_a225552.OnBoard n (f s) ↔ OMA.S_oeis_a225552.OnBoard n s
```

- `OMA.A225552Work.SquareInvolution.adj` · line 698 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.adj {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (self : OMA.A225552Work.SquareInvolution n f)
  (s t : ℤ × ℤ) : OMA.S_oeis_a225552.KAdj (f s) (f t) ↔ OMA.S_oeis_a225552.KAdj s t
```

- `OMA.A225552Work.SquareInvolution.attack` · line 699 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.attack {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (self : OMA.A225552Work.SquareInvolution n f)
  (w q b : ℤ × ℤ) : OMA.S_oeis_a225552.Attacked (f w) (f q) (f b) ↔ OMA.S_oeis_a225552.Attacked w q b
```

- `OMA.A225552Work.SquareInvolution.apply_twice` · line 706 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.apply_twice {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f)
  (s : ℤ × ℤ) : f (f s) = s
```

- `OMA.A225552Work.SquareInvolution.wmove` · line 708 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.SquareInvolution.wmove {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f)
  (wk q bk w r : ℤ × ℤ) :
  OMA.S_oeis_a225552.WMove n (f wk) (f q) (f bk) (f w) (f r) ↔ OMA.S_oeis_a225552.WMove n wk q bk w r
```

- `OMA.A225552Work.SquareInvolution.bmove` · line 712 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.bmove {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f)
  (w q bk b : ℤ × ℤ) : OMA.S_oeis_a225552.BMove n (f w) (f q) (f bk) (f b) ↔ OMA.S_oeis_a225552.BMove n w q bk b
```

- `OMA.A225552Work.SquareInvolution.start` · line 716 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.start {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f)
  (w q b : ℤ × ℤ) : OMA.S_oeis_a225552.Start n (f w) (f q) (f b) ↔ OMA.S_oeis_a225552.Start n w q b
```

- `OMA.A225552Work.SquareInvolution.win_forward` · line 720 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.SquareInvolution.win_forward {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f)
  {k : ℕ} {wk q bk : ℤ × ℤ} (hw : OMA.S_oeis_a225552.Win n k wk q bk) : OMA.S_oeis_a225552.Win n k (f wk) (f q) (f bk)
```

- `OMA.A225552Work.SquareInvolution.win` · line 741 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.SquareInvolution.win {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f) (k : ℕ)
  (wk q bk : ℤ × ℤ) : OMA.S_oeis_a225552.Win n k (f wk) (f q) (f bk) ↔ OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.swapInvolution` · line 750 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.swapInvolution (n : ℕ) : OMA.A225552Work.SquareInvolution n Prod.swap
```

- `OMA.A225552Work.reflectXInvolution` · line 762 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reflectXInvolution (n : ℕ) : OMA.A225552Work.SquareInvolution n (OMA.A225552Work.reflectX n)
```

- `OMA.A225552Work.win_swap` · line 777 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_swap (n k : ℕ) (wk q bk : ℤ × ℤ) :
  OMA.S_oeis_a225552.Win n k wk.swap q.swap bk.swap ↔ OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.win_reflectX` · line 781 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_reflectX (n k : ℕ) (wk q bk : ℤ × ℤ) :
  OMA.S_oeis_a225552.Win n k (OMA.A225552Work.reflectX n wk) (OMA.A225552Work.reflectX n q)
      (OMA.A225552Work.reflectX n bk) ↔
    OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.targetValue_step` · line 792 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.targetValue_step (n : ℕ) : OMA.A225552Work.targetValue (n + 6) = OMA.A225552Work.targetValue n + 14
```

- `OMA.A225552Work.formula_of_six_step` · line 797 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.formula_of_six_step
  (hbase : ∀ (n : ℕ), 25 ≤ n → n ≤ 30 → ↑(OMA.S_oeis_a225552.a n) = OMA.A225552Work.targetValue n)
  (hstep : ∀ (n : ℕ), 25 ≤ n → OMA.S_oeis_a225552.a (n + 6) = OMA.S_oeis_a225552.a n + 14) (n : ℕ) :
  24 < n → ↑(OMA.S_oeis_a225552.a n) = OMA.A225552Work.targetValue n
```

- `OMA.A225552Work.cert3_0_0` · line 845 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_0_0 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 0) (0, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 0), (0, 0), b) ∧
        OMA.A225552Work.rank3 ((0, 0), (0, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_0_1` · line 852 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_0_1 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 0) (1, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 0), (1, 0), b) ∧
        OMA.A225552Work.rank3 ((0, 0), (1, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_0_2` · line 859 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_0_2 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 0) (2, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 0), (2, 0), b) ∧
        OMA.A225552Work.rank3 ((0, 0), (2, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_0_3` · line 866 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_0_3 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 0) (0, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 0), (0, 1), b) ∧
        OMA.A225552Work.rank3 ((0, 0), (0, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_0_4` · line 873 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_0_4 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 0) (1, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 0), (1, 1), b) ∧
        OMA.A225552Work.rank3 ((0, 0), (1, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_0_5` · line 880 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_0_5 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 0) (2, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 0), (2, 1), b) ∧
        OMA.A225552Work.rank3 ((0, 0), (2, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_0_6` · line 887 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_0_6 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 0) (0, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 0), (0, 2), b) ∧
        OMA.A225552Work.rank3 ((0, 0), (0, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_0_7` · line 894 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_0_7 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 0) (1, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 0), (1, 2), b) ∧
        OMA.A225552Work.rank3 ((0, 0), (1, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_0_8` · line 901 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_0_8 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 0) (2, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 0), (2, 2), b) ∧
        OMA.A225552Work.rank3 ((0, 0), (2, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_1_0` · line 908 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_1_0 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 0) (0, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 0), (0, 0), b) ∧
        OMA.A225552Work.rank3 ((1, 0), (0, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_1_1` · line 915 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_1_1 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 0) (1, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 0), (1, 0), b) ∧
        OMA.A225552Work.rank3 ((1, 0), (1, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_1_2` · line 922 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_1_2 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 0) (2, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 0), (2, 0), b) ∧
        OMA.A225552Work.rank3 ((1, 0), (2, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_1_3` · line 929 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_1_3 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 0) (0, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 0), (0, 1), b) ∧
        OMA.A225552Work.rank3 ((1, 0), (0, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_1_4` · line 936 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_1_4 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 0) (1, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 0), (1, 1), b) ∧
        OMA.A225552Work.rank3 ((1, 0), (1, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_1_5` · line 943 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_1_5 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 0) (2, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 0), (2, 1), b) ∧
        OMA.A225552Work.rank3 ((1, 0), (2, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_1_6` · line 950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_1_6 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 0) (0, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 0), (0, 2), b) ∧
        OMA.A225552Work.rank3 ((1, 0), (0, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_1_7` · line 957 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_1_7 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 0) (1, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 0), (1, 2), b) ∧
        OMA.A225552Work.rank3 ((1, 0), (1, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_1_8` · line 964 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_1_8 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 0) (2, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 0), (2, 2), b) ∧
        OMA.A225552Work.rank3 ((1, 0), (2, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_2_0` · line 971 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_2_0 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 0) (0, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 0), (0, 0), b) ∧
        OMA.A225552Work.rank3 ((2, 0), (0, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_2_1` · line 978 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_2_1 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 0) (1, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 0), (1, 0), b) ∧
        OMA.A225552Work.rank3 ((2, 0), (1, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_2_2` · line 985 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_2_2 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 0) (2, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 0), (2, 0), b) ∧
        OMA.A225552Work.rank3 ((2, 0), (2, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_2_3` · line 992 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_2_3 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 0) (0, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 0), (0, 1), b) ∧
        OMA.A225552Work.rank3 ((2, 0), (0, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_2_4` · line 999 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_2_4 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 0) (1, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 0), (1, 1), b) ∧
        OMA.A225552Work.rank3 ((2, 0), (1, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_2_5` · line 1006 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_2_5 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 0) (2, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 0), (2, 1), b) ∧
        OMA.A225552Work.rank3 ((2, 0), (2, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_2_6` · line 1013 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_2_6 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 0) (0, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 0), (0, 2), b) ∧
        OMA.A225552Work.rank3 ((2, 0), (0, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_2_7` · line 1020 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_2_7 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 0) (1, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 0), (1, 2), b) ∧
        OMA.A225552Work.rank3 ((2, 0), (1, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_2_8` · line 1027 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_2_8 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 0) (2, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 0), (2, 2), b) ∧
        OMA.A225552Work.rank3 ((2, 0), (2, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_3_0` · line 1034 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_3_0 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 1) (0, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 1), (0, 0), b) ∧
        OMA.A225552Work.rank3 ((0, 1), (0, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_3_1` · line 1041 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_3_1 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 1) (1, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 1), (1, 0), b) ∧
        OMA.A225552Work.rank3 ((0, 1), (1, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_3_2` · line 1048 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_3_2 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 1) (2, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 1), (2, 0), b) ∧
        OMA.A225552Work.rank3 ((0, 1), (2, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_3_3` · line 1055 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_3_3 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 1) (0, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 1), (0, 1), b) ∧
        OMA.A225552Work.rank3 ((0, 1), (0, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_3_4` · line 1062 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_3_4 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 1) (1, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 1), (1, 1), b) ∧
        OMA.A225552Work.rank3 ((0, 1), (1, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_3_5` · line 1069 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_3_5 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 1) (2, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 1), (2, 1), b) ∧
        OMA.A225552Work.rank3 ((0, 1), (2, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_3_6` · line 1076 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_3_6 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 1) (0, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 1), (0, 2), b) ∧
        OMA.A225552Work.rank3 ((0, 1), (0, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_3_7` · line 1083 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_3_7 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 1) (1, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 1), (1, 2), b) ∧
        OMA.A225552Work.rank3 ((0, 1), (1, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_3_8` · line 1090 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_3_8 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 1) (2, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 1), (2, 2), b) ∧
        OMA.A225552Work.rank3 ((0, 1), (2, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_4_0` · line 1097 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_4_0 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 1) (0, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 1), (0, 0), b) ∧
        OMA.A225552Work.rank3 ((1, 1), (0, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_4_1` · line 1104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_4_1 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 1) (1, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 1), (1, 0), b) ∧
        OMA.A225552Work.rank3 ((1, 1), (1, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_4_2` · line 1111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_4_2 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 1) (2, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 1), (2, 0), b) ∧
        OMA.A225552Work.rank3 ((1, 1), (2, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_4_3` · line 1118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_4_3 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 1) (0, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 1), (0, 1), b) ∧
        OMA.A225552Work.rank3 ((1, 1), (0, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_4_4` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_4_4 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 1) (1, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 1), (1, 1), b) ∧
        OMA.A225552Work.rank3 ((1, 1), (1, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_4_5` · line 1132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_4_5 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 1) (2, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 1), (2, 1), b) ∧
        OMA.A225552Work.rank3 ((1, 1), (2, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_4_6` · line 1139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_4_6 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 1) (0, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 1), (0, 2), b) ∧
        OMA.A225552Work.rank3 ((1, 1), (0, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_4_7` · line 1146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_4_7 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 1) (1, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 1), (1, 2), b) ∧
        OMA.A225552Work.rank3 ((1, 1), (1, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_4_8` · line 1153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_4_8 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 1) (2, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 1), (2, 2), b) ∧
        OMA.A225552Work.rank3 ((1, 1), (2, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_5_0` · line 1160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_5_0 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 1) (0, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 1), (0, 0), b) ∧
        OMA.A225552Work.rank3 ((2, 1), (0, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_5_1` · line 1167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_5_1 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 1) (1, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 1), (1, 0), b) ∧
        OMA.A225552Work.rank3 ((2, 1), (1, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_5_2` · line 1174 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_5_2 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 1) (2, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 1), (2, 0), b) ∧
        OMA.A225552Work.rank3 ((2, 1), (2, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_5_3` · line 1181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_5_3 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 1) (0, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 1), (0, 1), b) ∧
        OMA.A225552Work.rank3 ((2, 1), (0, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_5_4` · line 1188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_5_4 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 1) (1, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 1), (1, 1), b) ∧
        OMA.A225552Work.rank3 ((2, 1), (1, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_5_5` · line 1195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_5_5 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 1) (2, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 1), (2, 1), b) ∧
        OMA.A225552Work.rank3 ((2, 1), (2, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_5_6` · line 1202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_5_6 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 1) (0, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 1), (0, 2), b) ∧
        OMA.A225552Work.rank3 ((2, 1), (0, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_5_7` · line 1209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_5_7 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 1) (1, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 1), (1, 2), b) ∧
        OMA.A225552Work.rank3 ((2, 1), (1, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_5_8` · line 1216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_5_8 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 1) (2, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 1), (2, 2), b) ∧
        OMA.A225552Work.rank3 ((2, 1), (2, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_6_0` · line 1223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_6_0 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 2) (0, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 2), (0, 0), b) ∧
        OMA.A225552Work.rank3 ((0, 2), (0, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_6_1` · line 1230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_6_1 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 2) (1, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 2), (1, 0), b) ∧
        OMA.A225552Work.rank3 ((0, 2), (1, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_6_2` · line 1237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_6_2 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 2) (2, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 2), (2, 0), b) ∧
        OMA.A225552Work.rank3 ((0, 2), (2, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_6_3` · line 1244 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_6_3 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 2) (0, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 2), (0, 1), b) ∧
        OMA.A225552Work.rank3 ((0, 2), (0, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_6_4` · line 1251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_6_4 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 2) (1, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 2), (1, 1), b) ∧
        OMA.A225552Work.rank3 ((0, 2), (1, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_6_5` · line 1258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_6_5 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 2) (2, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 2), (2, 1), b) ∧
        OMA.A225552Work.rank3 ((0, 2), (2, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_6_6` · line 1265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_6_6 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 2) (0, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 2), (0, 2), b) ∧
        OMA.A225552Work.rank3 ((0, 2), (0, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_6_7` · line 1272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_6_7 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 2) (1, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 2), (1, 2), b) ∧
        OMA.A225552Work.rank3 ((0, 2), (1, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_6_8` · line 1279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_6_8 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (0, 2) (2, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((0, 2), (2, 2), b) ∧
        OMA.A225552Work.rank3 ((0, 2), (2, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_7_0` · line 1286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_7_0 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 2) (0, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 2), (0, 0), b) ∧
        OMA.A225552Work.rank3 ((1, 2), (0, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_7_1` · line 1293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_7_1 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 2) (1, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 2), (1, 0), b) ∧
        OMA.A225552Work.rank3 ((1, 2), (1, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_7_2` · line 1300 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_7_2 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 2) (2, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 2), (2, 0), b) ∧
        OMA.A225552Work.rank3 ((1, 2), (2, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_7_3` · line 1307 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_7_3 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 2) (0, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 2), (0, 1), b) ∧
        OMA.A225552Work.rank3 ((1, 2), (0, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_7_4` · line 1314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_7_4 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 2) (1, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 2), (1, 1), b) ∧
        OMA.A225552Work.rank3 ((1, 2), (1, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_7_5` · line 1321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_7_5 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 2) (2, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 2), (2, 1), b) ∧
        OMA.A225552Work.rank3 ((1, 2), (2, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_7_6` · line 1328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_7_6 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 2) (0, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 2), (0, 2), b) ∧
        OMA.A225552Work.rank3 ((1, 2), (0, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_7_7` · line 1335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_7_7 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 2) (1, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 2), (1, 2), b) ∧
        OMA.A225552Work.rank3 ((1, 2), (1, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_7_8` · line 1342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_7_8 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (1, 2) (2, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((1, 2), (2, 2), b) ∧
        OMA.A225552Work.rank3 ((1, 2), (2, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_8_0` · line 1349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_8_0 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 2) (0, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 2), (0, 0), b) ∧
        OMA.A225552Work.rank3 ((2, 2), (0, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_8_1` · line 1356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_8_1 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 2) (1, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 2), (1, 0), b) ∧
        OMA.A225552Work.rank3 ((2, 2), (1, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_8_2` · line 1363 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_8_2 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 2) (2, 0) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 2), (2, 0), b) ∧
        OMA.A225552Work.rank3 ((2, 2), (2, 0), b) ≤ 3
```

- `OMA.A225552Work.cert3_8_3` · line 1370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_8_3 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 2) (0, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 2), (0, 1), b) ∧
        OMA.A225552Work.rank3 ((2, 2), (0, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_8_4` · line 1377 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_8_4 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 2) (1, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 2), (1, 1), b) ∧
        OMA.A225552Work.rank3 ((2, 2), (1, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_8_5` · line 1384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_8_5 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 2) (2, 1) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 2), (2, 1), b) ∧
        OMA.A225552Work.rank3 ((2, 2), (2, 1), b) ≤ 3
```

- `OMA.A225552Work.cert3_8_6` · line 1391 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_8_6 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 2) (0, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 2), (0, 2), b) ∧
        OMA.A225552Work.rank3 ((2, 2), (0, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_8_7` · line 1398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_8_7 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 2) (1, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 2), (1, 2), b) ∧
        OMA.A225552Work.rank3 ((2, 2), (1, 2), b) ≤ 3
```

- `OMA.A225552Work.cert3_8_8` · line 1405 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.cert3_8_8 (b : ℤ × ℤ) :
  b ∈ OMA.A225552Work.squares 3 →
    OMA.S_oeis_a225552.Start 3 (2, 2) (2, 2) b →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 ((2, 2), (2, 2), b) ∧
        OMA.A225552Work.rank3 ((2, 2), (2, 2), b) ≤ 3
```

- `OMA.A225552Work.rank3_certificate` · line 1411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.rank3_certificate (p : OMA.A225552Work.Position) :
  p ∈ OMA.A225552Work.positions 3 →
    OMA.S_oeis_a225552.Start 3 p.1 p.2.1 p.2.2 →
      OMA.A225552Work.rankStep 3 OMA.A225552Work.rank3 OMA.A225552Work.policy3 p ∧ OMA.A225552Work.rank3 p ≤ 3
```

- `OMA.A225552Work.a_three_le` · line 1503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_three_le : OMA.S_oeis_a225552.a 3 ≤ 3
```

- `OMA.A225552Work.lower_three_check` · line 1510 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lower_three_check : OMA.A225552Work.winCheck 3 2 ((0, 0), (1, 0), 0, 2) = false
```

- `OMA.A225552Work.lower_three_start` · line 1512 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.lower_three_start : OMA.S_oeis_a225552.Start 3 (0, 0) (1, 0) (0, 2)
```

- `OMA.A225552Work.lower_three_not_win` · line 1514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lower_three_not_win : ¬OMA.S_oeis_a225552.Win 3 2 (0, 0) (1, 0) (0, 2)
```

- `OMA.A225552Work.a_three` · line 1523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_three : OMA.S_oeis_a225552.a 3 = 3
```

- `OMA.A225552Work.mate_requires_edge` · line 1538 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_requires_edge {n : ℕ} {w q bk : ℤ × ℤ} (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (hsep : ¬(|w.1 - bk.1| ≤ 1 ∧ |w.2 - bk.2| ≤ 1)) (ha : OMA.S_oeis_a225552.Attacked w q bk)
  (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w q bk b) : bk.1 = 0 ∨ bk.1 = ↑n - 1 ∨ bk.2 = 0 ∨ bk.2 = ↑n - 1
```

- `OMA.A225552Work.wmove_kings_separated` · line 1579 · verified · axioms `propext`

```lean
OMA.A225552Work.wmove_kings_separated {n : ℕ} {wk q bk w r : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk w r) : ¬(|w.1 - bk.1| ≤ 1 ∧ |w.2 - bk.2| ≤ 1)
```

- `OMA.A225552Work.interior_not_win` · line 1587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.interior_not_win {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hinterior : ↑k ≤ bk.1 ∧ bk.1 < ↑n - ↑k ∧ ↑k ≤ bk.2 ∧ bk.2 < ↑n - ↑k) : ¬OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.strip_black` · line 1614 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_black {n : ℕ} {y z x t : ℤ} {b : ℤ × ℤ} (hx : 0 ≤ x ∧ x ≤ 1) (ht : t ≤ y - 2) (hz : y - 1 ≤ z)
  (h : OMA.S_oeis_a225552.BMove n (1, y) (2, z) (x, t) b) : 0 ≤ b.1 ∧ b.1 ≤ 1 ∧ b.2 ≤ y - 2 ∧ b ≠ (2, z)
```

- `OMA.A225552Work.strip_checked_black` · line 1623 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_checked_black {n : ℕ} {y : ℤ} {b : ℤ × ℤ}
  (h : OMA.S_oeis_a225552.BMove n (1, y) (2, y - 2) (0, y - 2) b) : 0 ≤ b.1 ∧ b.1 ≤ 1 ∧ b.2 ≤ y - 3 ∧ b ≠ (2, y - 2)
```

- `OMA.A225552Work.strip_king_move` · line 1631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_king_move {n : ℕ} {y z x t : ℤ} (hn : 3 ≤ n) (hy : 3 ≤ y ∧ y < ↑n) (hx : 0 ≤ x ∧ x ≤ 1)
  (ht : t ≤ y - 3) : OMA.S_oeis_a225552.WMove n (1, y) (2, z) (x, t) (1, y - 1) (2, z)
```

- `OMA.A225552Work.strip_rook_move` · line 1639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_rook_move {n : ℕ} {y z z' x t : ℤ} (hx : 0 ≤ x ∧ x ≤ 1) (hz' : 0 ≤ z' ∧ z' < ↑n) (hn : 3 ≤ n)
  (hne : z' ≠ z) : OMA.S_oeis_a225552.WMove n (1, y) (2, z) (x, t) (1, y) (2, z')
```

- `OMA.A225552Work.strip_has_reply` · line 1648 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_has_reply {n : ℕ} {y z x t : ℤ} (hn : 3 ≤ n) (hy : 2 ≤ y) (hx : 0 ≤ x ∧ x ≤ 1)
  (ht : 0 ≤ t ∧ t ≤ y - 2 ∧ t < ↑n) (hz : y - 1 ≤ z) : ∃ b, OMA.S_oeis_a225552.BMove n (1, y) (2, z) (x, t) b
```

- `OMA.A225552Work.strip_win` · line 1658 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_win (n Y : ℕ) (hn : 3 ≤ n) (hy : 2 ≤ Y ∧ Y < n) (z x t : ℤ) (hz : ↑Y - 1 ≤ z ∧ z < ↑n)
  (hx : 0 ≤ x ∧ x ≤ 1) (ht : 0 ≤ t ∧ t ≤ ↑Y - 2) : OMA.S_oeis_a225552.Win n (3 * Y - 4) (1, ↑Y) (2, z) (x, t)
```

- `OMA.A225552Work.bottom_reply` · line 1729 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.bottom_reply {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n) (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (hb : bk.2 = 0 ∨ bk.2 = 1) (hw : 3 ≤ w.2) : ∃ b, OMA.S_oeis_a225552.BMove n w q bk b ∧ (b.2 = 0 ∨ b.2 = 1)
```

- `OMA.A225552Work.bottom_not_win` · line 1748 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.bottom_not_win {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n) (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (hb : bk.2 = 0 ∨ bk.2 = 1) (hfar : ↑k + 3 ≤ wk.2) : ¬OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.linear_lower_bound` · line 1766 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.linear_lower_bound {n : ℕ} (hn : 3 ≤ n) : n - 3 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.horizontal_mate_near` · line 1795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.horizontal_mate_near {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n) (hb : OMA.S_oeis_a225552.OnBoard n bk)
  (hx : q.1 ≠ bk.1) (hy : q.2 = bk.2) (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w q bk b) : |w.1 - bk.1| ≤ 1
```

- `OMA.A225552Work.vertical_mate_near` · line 1810 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.vertical_mate_near {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n) (hb : OMA.S_oeis_a225552.OnBoard n bk)
  (hx : q.1 = bk.1) (hy : q.2 ≠ bk.2) (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w q bk b) : |w.2 - bk.2| ≤ 1
```

- `OMA.A225552Work.mate_keeps_king` · line 1825 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_keeps_king {n : ℕ} {wk q bk w r : ℤ × ℤ} (hn : 2 ≤ n) (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hm : OMA.S_oeis_a225552.WMove n wk q bk w r) (ha : OMA.S_oeis_a225552.Attacked w r bk)
  (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w r bk b) : w = wk
```

- `OMA.A225552Work.bottom_not_win_sharp` · line 1850 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.bottom_not_win_sharp {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n) (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hb : bk.2 = 0 ∨ bk.2 = 1) (hfar : ↑k + 2 ≤ wk.2) : ¬OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.linear_lower_bound_sharp` · line 1880 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.linear_lower_bound_sharp {n : ℕ} (hn : 3 ≤ n) : n - 2 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.row_strip_reply` · line 1910 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.row_strip_reply {n : ℕ} {w q bk : ℤ × ℤ} {lo : ℤ} (hn : 2 ≤ n) (hrows : 0 ≤ lo ∧ lo + 1 < ↑n)
  (hboard : OMA.S_oeis_a225552.OnBoard n bk) (hb : bk.2 = lo ∨ bk.2 = lo + 1) (hw : lo + 3 ≤ w.2) :
  ∃ b, OMA.S_oeis_a225552.BMove n w q bk b ∧ (b.2 = lo ∨ b.2 = lo + 1)
```

- `OMA.A225552Work.row_strip_not_win` · line 1930 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.row_strip_not_win {n k : ℕ} {wk q bk : ℤ × ℤ} {lo : ℤ} (hn : 2 ≤ n) (hrows : 0 ≤ lo ∧ lo + 1 < ↑n)
  (hs : OMA.S_oeis_a225552.Start n wk q bk) (hb : bk.2 = lo ∨ bk.2 = lo + 1) (hfar : lo + ↑k + 2 ≤ wk.2) :
  ¬OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.win_king_y_bound` · line 1961 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_king_y_bound {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n) (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.Win n k wk q bk) : wk.2 - bk.2 ≤ ↑k + 1
```

- `OMA.A225552Work.reflectYInvolution` · line 1976 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reflectYInvolution (n : ℕ) : OMA.A225552Work.SquareInvolution n (OMA.A225552Work.reflectY n)
```

- `OMA.A225552Work.win_requires_king_distance_sharp` · line 1982 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_requires_king_distance_sharp {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
  (hs : OMA.S_oeis_a225552.Start n wk q bk) (hw : OMA.S_oeis_a225552.Win n k wk q bk) :
  |wk.1 - bk.1| ≤ ↑k + 1 ∧ |wk.2 - bk.2| ≤ ↑k + 1
```

- `OMA.A225552Work.tile_reply` · line 2005 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.tile_reply {n : ℕ} {w q bk : ℤ × ℤ} {x y : ℤ} (htile : 0 ≤ x ∧ x + 1 < ↑n ∧ 0 ≤ y ∧ y + 1 < ↑n)
  (hb : (bk.1 = x ∨ bk.1 = x + 1) ∧ (bk.2 = y ∨ bk.2 = y + 1)) (hw : y + 3 ≤ w.2) :
  ∃ b, OMA.S_oeis_a225552.BMove n w q bk b ∧ (b.1 = x ∨ b.1 = x + 1) ∧ (b.2 = y ∨ b.2 = y + 1)
```

- `OMA.A225552Work.tile_not_win` · line 2046 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.tile_not_win {n k m : ℕ} {wk q bk : ℤ × ℤ} {x y : ℤ}
  (htile : ↑m ≤ x ∧ x + 1 < ↑n - ↑m ∧ ↑m ≤ y ∧ y + 1 < ↑n - ↑m) (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hb : (bk.1 = x ∨ bk.1 = x + 1) ∧ (bk.2 = y ∨ bk.2 = y + 1)) (hfar : y + ↑k - ↑m + 3 ≤ wk.2) :
  ¬OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.win_king_y_margin` · line 2067 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_king_y_margin {n k m : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.Win n k wk q bk)
  (hmargin : ↑m + 1 ≤ bk.1 ∧ bk.1 < ↑n - ↑m ∧ ↑m + 1 ≤ bk.2 ∧ bk.2 < ↑n - ↑m) : wk.2 - bk.2 + ↑m ≤ ↑k + 1
```

- `OMA.A225552Work.win_requires_king_distance_margin` · line 2076 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_requires_king_distance_margin {n k m : ℕ} {wk q bk : ℤ × ℤ}
  (hs : OMA.S_oeis_a225552.Start n wk q bk) (hw : OMA.S_oeis_a225552.Win n k wk q bk)
  (hmargin : ↑m + 1 ≤ bk.1 ∧ bk.1 < ↑n - ↑m - 1 ∧ ↑m + 1 ≤ bk.2 ∧ bk.2 < ↑n - ↑m - 1) :
  |wk.1 - bk.1| + ↑m ≤ ↑k + 1 ∧ |wk.2 - bk.2| + ↑m ≤ ↑k + 1
```

- `OMA.A225552Work.central_witness_start` · line 2107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.central_witness_start {n : ℕ} (hn : 5 ≤ n) :
  OMA.S_oeis_a225552.Start n (OMA.A225552Work.centralWitness n).1 (OMA.A225552Work.centralWitness n).2.1
    (OMA.A225552Work.centralWitness n).2.2
```

- `OMA.A225552Work.central_witness_lower_bound` · line 2113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.central_witness_lower_bound {n k : ℕ} (hn : 5 ≤ n)
  (hw :
    OMA.S_oeis_a225552.Win n (k + 1) (OMA.A225552Work.centralWitness n).1 (OMA.A225552Work.centralWitness n).2.1
      (OMA.A225552Work.centralWitness n).2.2)
  (hprev :
    ¬OMA.S_oeis_a225552.Win n k (OMA.A225552Work.centralWitness n).1 (OMA.A225552Work.centralWitness n).2.1
        (OMA.A225552Work.centralWitness n).2.2) :
  k + 1 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.targetValue_twelve_step` · line 2124 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.targetValue_twelve_step (n : ℕ) :
  OMA.A225552Work.targetValue (n + 12) = OMA.A225552Work.targetValue n + 28
```

- `OMA.A225552Work.formula_of_twelve_step` · line 2129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.formula_of_twelve_step
  (hbase : ∀ (n : ℕ), 25 ≤ n → n ≤ 36 → ↑(OMA.S_oeis_a225552.a n) = OMA.A225552Work.targetValue n)
  (hstep : ∀ (n : ℕ), 25 ≤ n → OMA.S_oeis_a225552.a (n + 12) = OMA.S_oeis_a225552.a n + 28) (n : ℕ) :
  24 < n → ↑(OMA.S_oeis_a225552.a n) = OMA.A225552Work.targetValue n
```

- `OMA.A225552Work.a_le_of_depth_compression` · line 2150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_of_depth_compression {n m c : ℕ} (hn : 3 ≤ n)
  (hc :
    ∀ (wk q bk : ℤ × ℤ) (k : ℕ),
      OMA.S_oeis_a225552.Start n wk q bk →
        IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k →
          ∃ w r b j, OMA.S_oeis_a225552.Start m w r b ∧ IsLeast {i | OMA.S_oeis_a225552.Win m i w r b} j ∧ k ≤ j + c) :
  OMA.S_oeis_a225552.a n ≤ OMA.S_oeis_a225552.a m + c
```

### [`scratch-lower.lean`](lean/scratch-lower.lean)

**verified.**

- `OMA.A225552Work.onBoard_finite` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.onBoard_finite (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.Finite
```

- `OMA.A225552Work.least_lengths_subsingleton` · line 97 · verified · axioms `propext`

```lean
OMA.A225552Work.least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
  {k | IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k}.Subsingleton
```

- `OMA.A225552Work.lengths_finite` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_finite (n : ℕ) : (OMA.A225552Work.lengths n).Finite
```

- `OMA.A225552Work.lengths_bddAbove` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_bddAbove (n : ℕ) : BddAbove (OMA.A225552Work.lengths n)
```

- `OMA.A225552Work.least_length_le_a` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k) : k ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained {n : ℕ} (h : (OMA.A225552Work.lengths n).Nonempty) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.reach_aligned` · line 125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (h : OMA.S_oeis_a225552.Reach blk q s) :
  q.1 = s.1 ∨ q.2 = s.2
```

- `OMA.A225552Work.mate_one_start` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_start {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Start n (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_win` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_win {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Win n 1 (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_least` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_least {n : ℕ} (hn : 3 ≤ n) : IsLeast {j | OMA.S_oeis_a225552.Win n j (1, 2) (2, 1) (0, 0)} 1
```

- `OMA.A225552Work.one_le_a` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained_of_three_le` · line 190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.kAdj_symm` · line 196 · verified · axioms `propext`

```lean
OMA.A225552Work.kAdj_symm {u v : ℤ × ℤ} (h : OMA.S_oeis_a225552.KAdj u v) : OMA.S_oeis_a225552.KAdj v u
```

- `OMA.A225552Work.start_after_moves` · line 200 · verified · axioms `propext`

```lean
OMA.A225552Work.start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk wk' q') (hb : OMA.S_oeis_a225552.BMove n wk' q' bk b) (hc : b ≠ q') :
  OMA.S_oeis_a225552.Start n wk' q' b
```

- `OMA.A225552Work.win_succ` · line 219 · verified · axioms `propext`

```lean
OMA.A225552Work.win_succ {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  OMA.S_oeis_a225552.Win n (k + 1) wk q bk
```

- `OMA.A225552Work.win_of_le` · line 229 · verified · axioms `propext`

```lean
OMA.A225552Work.win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ} (hij : i ≤ j) (h : OMA.S_oeis_a225552.Win n i wk q bk) :
  OMA.S_oeis_a225552.Win n j wk q bk
```

- `OMA.A225552Work.least_of_win_not_prev` · line 235 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n (k + 1) wk q bk)
  (hprev : ¬OMA.S_oeis_a225552.Win n k wk q bk) : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 1)
```

- `OMA.A225552Work.previous_length` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.previous_length {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 2)) :
  ∃ w r b, OMA.S_oeis_a225552.Start n w r b ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j w r b} (k + 1)
```

- `OMA.A225552Work.lengths_no_gaps` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_no_gaps {n k j : ℕ} (hk : k ∈ OMA.A225552Work.lengths n) (hj : 1 ≤ j) (hjk : j ≤ k) :
  j ∈ OMA.A225552Work.lengths n
```

- `OMA.A225552Work.lengths_eq_interval` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
  OMA.A225552Work.lengths n = Set.Icc 1 (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.boardTriples_finite` · line 293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_finite (n : ℕ) : (OMA.A225552Work.boardTriples n).Finite
```

- `OMA.A225552Work.lengths_subset_depth_image` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_subset_depth_image (n : ℕ) :
  OMA.A225552Work.lengths n ⊆ OMA.A225552Work.depth n '' OMA.A225552Work.boardTriples n
```

- `OMA.A225552Work.board_ncard` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.board_ncard (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.ncard = n ^ 2
```

- `OMA.A225552Work.boardTriples_ncard` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_ncard (n : ℕ) : (OMA.A225552Work.boardTriples n).ncard = n ^ 6
```

- `OMA.A225552Work.a_le_board_count` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_board_count {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.a n ≤ n ^ 6
```

- `OMA.A225552Work.ray_right_iff` · line 333 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 + ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 + ↑j, q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_left_iff` · line 354 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 - ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 - ↑j, q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_up_iff` · line 375 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 + ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 + ↑j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.ray_down_iff` · line 396 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 - ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 - ↑j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.reach_coordinates` · line 417 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)) ∨
      (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)) ∨
        (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)) ∨
          s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.clear_horizontal_iff` · line 428 · verified · axioms none

```lean
OMA.A225552Work.clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
  (∀ (x : ℤ), lo < x → x < hi → (x, y) ≠ w) ↔ ¬(lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `OMA.A225552Work.clear_vertical_iff` · line 438 · verified · axioms none

```lean
OMA.A225552Work.clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
  (∀ (y : ℤ), lo < y → y < hi → (x, y) ≠ w) ↔ ¬(lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `OMA.A225552Work.attacked_coordinates` · line 448 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.attacked_coordinates (w q b : ℤ × ℤ) :
  OMA.S_oeis_a225552.Attacked w q b ↔
    q.1 < b.1 ∧ q.2 = b.2 ∧ ¬(q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2) ∨
      b.1 < q.1 ∧ q.2 = b.2 ∧ ¬(b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2) ∨
        q.2 < b.2 ∧ q.1 = b.1 ∧ ¬(q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1) ∨
          b.2 < q.2 ∧ q.1 = b.1 ∧ ¬(b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1)
```

- `OMA.A225552Work.reach_or_iff` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach (fun t => p₁ t ∨ p₂ t) q s ↔
    OMA.S_oeis_a225552.Reach p₁ q s ∧ OMA.S_oeis_a225552.Reach p₂ q s
```

- `OMA.A225552Work.wmove_decomposed` · line 491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
  OMA.S_oeis_a225552.WMove n w q b w' q' ↔
    q' = q ∧
        OMA.S_oeis_a225552.OnBoard n w' ∧
          OMA.S_oeis_a225552.KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬OMA.S_oeis_a225552.KAdj w' b ∨
      w' = w ∧
        OMA.S_oeis_a225552.OnBoard n q' ∧
          q' ≠ w ∧ q' ≠ b ∧ OMA.S_oeis_a225552.Attacked w q q' ∧ OMA.S_oeis_a225552.Attacked b q q'
```

- `OMA.A225552Work.mate_requires_close` · line 507 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_requires_close {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n) (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (ha : OMA.S_oeis_a225552.Attacked w q bk) (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w q bk b) :
  |w.1 - bk.1| ≤ 2 ∧ |w.2 - bk.2| ≤ 2
```

- `OMA.A225552Work.wmove_king_distance` · line 557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_king_distance {n : ℕ} {wk q bk w r : ℤ × ℤ} (h : OMA.S_oeis_a225552.WMove n wk q bk w r) :
  |wk.1 - w.1| ≤ 1 ∧ |wk.2 - w.2| ≤ 1
```

- `OMA.A225552Work.win_requires_king_distance` · line 564 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_requires_king_distance {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
  (hboard : OMA.S_oeis_a225552.OnBoard n bk) (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  |wk.1 - bk.1| ≤ 2 * ↑k + 1 ∧ |wk.2 - bk.2| ≤ 2 * ↑k + 1
```

### [`scratch-period.lean`](lean/scratch-period.lean)

**verified.**

- `OMA.A225552Work.targetValue_step` · line 92 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.targetValue_step (n : ℕ) : OMA.A225552Work.targetValue (n + 6) = OMA.A225552Work.targetValue n + 14
```

- `OMA.A225552Work.formula_of_six_step` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.formula_of_six_step
  (hbase : ∀ (n : ℕ), 25 ≤ n → n ≤ 30 → ↑(OMA.S_oeis_a225552.a n) = OMA.A225552Work.targetValue n)
  (hstep : ∀ (n : ℕ), 25 ≤ n → OMA.S_oeis_a225552.a (n + 6) = OMA.S_oeis_a225552.a n + 14) (n : ℕ) :
  24 < n → ↑(OMA.S_oeis_a225552.a n) = OMA.A225552Work.targetValue n
```

### [`scratch-rank.lean`](lean/scratch-rank.lean)

**verified.**

- `OMA.A225552Work.onBoard_finite` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.onBoard_finite (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.Finite
```

- `OMA.A225552Work.least_lengths_subsingleton` · line 97 · verified · axioms `propext`

```lean
OMA.A225552Work.least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
  {k | IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k}.Subsingleton
```

- `OMA.A225552Work.lengths_finite` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_finite (n : ℕ) : (OMA.A225552Work.lengths n).Finite
```

- `OMA.A225552Work.lengths_bddAbove` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_bddAbove (n : ℕ) : BddAbove (OMA.A225552Work.lengths n)
```

- `OMA.A225552Work.least_length_le_a` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k) : k ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained {n : ℕ} (h : (OMA.A225552Work.lengths n).Nonempty) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.reach_aligned` · line 125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (h : OMA.S_oeis_a225552.Reach blk q s) :
  q.1 = s.1 ∨ q.2 = s.2
```

- `OMA.A225552Work.mate_one_start` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_start {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Start n (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_win` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_win {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Win n 1 (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_least` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_least {n : ℕ} (hn : 3 ≤ n) : IsLeast {j | OMA.S_oeis_a225552.Win n j (1, 2) (2, 1) (0, 0)} 1
```

- `OMA.A225552Work.one_le_a` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained_of_three_le` · line 190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.kAdj_symm` · line 196 · verified · axioms `propext`

```lean
OMA.A225552Work.kAdj_symm {u v : ℤ × ℤ} (h : OMA.S_oeis_a225552.KAdj u v) : OMA.S_oeis_a225552.KAdj v u
```

- `OMA.A225552Work.start_after_moves` · line 200 · verified · axioms `propext`

```lean
OMA.A225552Work.start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk wk' q') (hb : OMA.S_oeis_a225552.BMove n wk' q' bk b) (hc : b ≠ q') :
  OMA.S_oeis_a225552.Start n wk' q' b
```

- `OMA.A225552Work.win_succ` · line 219 · verified · axioms `propext`

```lean
OMA.A225552Work.win_succ {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  OMA.S_oeis_a225552.Win n (k + 1) wk q bk
```

- `OMA.A225552Work.win_of_le` · line 229 · verified · axioms `propext`

```lean
OMA.A225552Work.win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ} (hij : i ≤ j) (h : OMA.S_oeis_a225552.Win n i wk q bk) :
  OMA.S_oeis_a225552.Win n j wk q bk
```

- `OMA.A225552Work.least_of_win_not_prev` · line 235 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n (k + 1) wk q bk)
  (hprev : ¬OMA.S_oeis_a225552.Win n k wk q bk) : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 1)
```

- `OMA.A225552Work.previous_length` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.previous_length {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 2)) :
  ∃ w r b, OMA.S_oeis_a225552.Start n w r b ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j w r b} (k + 1)
```

- `OMA.A225552Work.lengths_no_gaps` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_no_gaps {n k j : ℕ} (hk : k ∈ OMA.A225552Work.lengths n) (hj : 1 ≤ j) (hjk : j ≤ k) :
  j ∈ OMA.A225552Work.lengths n
```

- `OMA.A225552Work.lengths_eq_interval` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
  OMA.A225552Work.lengths n = Set.Icc 1 (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.boardTriples_finite` · line 293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_finite (n : ℕ) : (OMA.A225552Work.boardTriples n).Finite
```

- `OMA.A225552Work.lengths_subset_depth_image` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_subset_depth_image (n : ℕ) :
  OMA.A225552Work.lengths n ⊆ OMA.A225552Work.depth n '' OMA.A225552Work.boardTriples n
```

- `OMA.A225552Work.board_ncard` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.board_ncard (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.ncard = n ^ 2
```

- `OMA.A225552Work.boardTriples_ncard` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_ncard (n : ℕ) : (OMA.A225552Work.boardTriples n).ncard = n ^ 6
```

- `OMA.A225552Work.a_le_board_count` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_board_count {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.a n ≤ n ^ 6
```

- `OMA.A225552Work.ray_right_iff` · line 333 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 + ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 + ↑j, q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_left_iff` · line 354 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 - ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 - ↑j, q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_up_iff` · line 375 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 + ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 + ↑j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.ray_down_iff` · line 396 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 - ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 - ↑j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.reach_coordinates` · line 417 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)) ∨
      (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)) ∨
        (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)) ∨
          s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.clear_horizontal_iff` · line 428 · verified · axioms none

```lean
OMA.A225552Work.clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
  (∀ (x : ℤ), lo < x → x < hi → (x, y) ≠ w) ↔ ¬(lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `OMA.A225552Work.clear_vertical_iff` · line 438 · verified · axioms none

```lean
OMA.A225552Work.clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
  (∀ (y : ℤ), lo < y → y < hi → (x, y) ≠ w) ↔ ¬(lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `OMA.A225552Work.attacked_coordinates` · line 448 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.attacked_coordinates (w q b : ℤ × ℤ) :
  OMA.S_oeis_a225552.Attacked w q b ↔
    q.1 < b.1 ∧ q.2 = b.2 ∧ ¬(q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2) ∨
      b.1 < q.1 ∧ q.2 = b.2 ∧ ¬(b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2) ∨
        q.2 < b.2 ∧ q.1 = b.1 ∧ ¬(q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1) ∨
          b.2 < q.2 ∧ q.1 = b.1 ∧ ¬(b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1)
```

- `OMA.A225552Work.reach_or_iff` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach (fun t => p₁ t ∨ p₂ t) q s ↔
    OMA.S_oeis_a225552.Reach p₁ q s ∧ OMA.S_oeis_a225552.Reach p₂ q s
```

- `OMA.A225552Work.wmove_decomposed` · line 491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
  OMA.S_oeis_a225552.WMove n w q b w' q' ↔
    q' = q ∧
        OMA.S_oeis_a225552.OnBoard n w' ∧
          OMA.S_oeis_a225552.KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬OMA.S_oeis_a225552.KAdj w' b ∨
      w' = w ∧
        OMA.S_oeis_a225552.OnBoard n q' ∧
          q' ≠ w ∧ q' ≠ b ∧ OMA.S_oeis_a225552.Attacked w q q' ∧ OMA.S_oeis_a225552.Attacked b q q'
```

- `OMA.A225552Work.mem_squares` · line 513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mem_squares (n : ℕ) (s : ℤ × ℤ) : s ∈ OMA.A225552Work.squares n ↔ OMA.S_oeis_a225552.OnBoard n s
```

- `OMA.A225552Work.mem_positions` · line 531 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mem_positions (n : ℕ) (p : OMA.A225552Work.Position) :
  p ∈ OMA.A225552Work.positions n ↔
    OMA.S_oeis_a225552.OnBoard n p.1 ∧ OMA.S_oeis_a225552.OnBoard n p.2.1 ∧ OMA.S_oeis_a225552.OnBoard n p.2.2
```

- `OMA.A225552Work.start_mem_positions` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.start_mem_positions {n : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Start n wk q bk) :
  (wk, q, bk) ∈ OMA.A225552Work.positions n
```

- `OMA.A225552Work.wmove_mem_candidates` · line 542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_mem_candidates {n : ℕ} {wk q bk w r : ℤ × ℤ} (h : OMA.S_oeis_a225552.WMove n wk q bk w r) :
  (w, r) ∈ OMA.A225552Work.candidates n wk q
```

- `OMA.A225552Work.nonStalemate_iff` · line 559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.nonStalemate_iff (n : ℕ) (wk q bk : ℤ × ℤ) :
  OMA.A225552Work.nonStalemate n wk q bk ↔
    OMA.S_oeis_a225552.Attacked wk q bk ∨ ∃ b, OMA.S_oeis_a225552.BMove n wk q bk b
```

- `OMA.A225552Work.winCheck_iff` · line 576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.winCheck_iff (n k : ℕ) (p : OMA.A225552Work.Position) :
  OMA.A225552Work.winCheck n k p = true ↔ OMA.S_oeis_a225552.Win n k p.1 p.2.1 p.2.2
```

- `OMA.A225552Work.win_of_rank_certificate` · line 610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_of_rank_certificate (n : ℕ) (rank : OMA.A225552Work.Position → ℕ)
  (policy : OMA.A225552Work.Position → (ℤ × ℤ) × ℤ × ℤ)
  (h :
    ∀ p ∈ OMA.A225552Work.positions n,
      OMA.S_oeis_a225552.Start n p.1 p.2.1 p.2.2 → OMA.A225552Work.rankStep n rank policy p)
  (p : OMA.A225552Work.Position) :
  OMA.S_oeis_a225552.Start n p.1 p.2.1 p.2.2 → OMA.S_oeis_a225552.Win n (rank p) p.1 p.2.1 p.2.2
```

- `OMA.A225552Work.a_le_of_all_start_win` · line 632 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_of_all_start_win {n k : ℕ}
  (h : ∀ (wk q bk : ℤ × ℤ), OMA.S_oeis_a225552.Start n wk q bk → OMA.S_oeis_a225552.Win n k wk q bk) :
  OMA.S_oeis_a225552.a n ≤ k
```

- `OMA.A225552Work.a_le_of_rank_certificate` · line 639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_of_rank_certificate (n k : ℕ) (rank : OMA.A225552Work.Position → ℕ)
  (policy : OMA.A225552Work.Position → (ℤ × ℤ) × ℤ × ℤ)
  (hc :
    ∀ p ∈ OMA.A225552Work.positions n,
      OMA.S_oeis_a225552.Start n p.1 p.2.1 p.2.2 → OMA.A225552Work.rankStep n rank policy p)
  (hb : ∀ p ∈ OMA.A225552Work.positions n, OMA.S_oeis_a225552.Start n p.1 p.2.1 p.2.2 → rank p ≤ k) :
  OMA.S_oeis_a225552.a n ≤ k
```

- `OMA.A225552Work.rank_le_of_win` · line 660 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.rank_le_of_win (n : ℕ) (rank : OMA.A225552Work.Position → ℕ)
  (hc :
    ∀ p ∈ OMA.A225552Work.positions n,
      OMA.S_oeis_a225552.Start n p.1 p.2.1 p.2.2 → OMA.A225552Work.lowerRankStep n rank p)
  {k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk) (hw : OMA.S_oeis_a225552.Win n k wk q bk) :
  rank (wk, q, bk) ≤ k
```

- `OMA.A225552Work.a_eq_of_rank_certificates` · line 678 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_eq_of_rank_certificates (n t : ℕ) (rank : OMA.A225552Work.Position → ℕ)
  (policy : OMA.A225552Work.Position → (ℤ × ℤ) × ℤ × ℤ)
  (hu :
    ∀ p ∈ OMA.A225552Work.positions n,
      OMA.S_oeis_a225552.Start n p.1 p.2.1 p.2.2 → OMA.A225552Work.rankStep n rank policy p)
  (hl :
    ∀ p ∈ OMA.A225552Work.positions n,
      OMA.S_oeis_a225552.Start n p.1 p.2.1 p.2.2 → OMA.A225552Work.lowerRankStep n rank p)
  (hb : ∀ p ∈ OMA.A225552Work.positions n, OMA.S_oeis_a225552.Start n p.1 p.2.1 p.2.2 → rank p ≤ t)
  (he : ∃ wk q bk, OMA.S_oeis_a225552.Start n wk q bk ∧ rank (wk, q, bk) = t) : OMA.S_oeis_a225552.a n = t
```

### [`scratch-symmetry.lean`](lean/scratch-symmetry.lean)

**verified.**

- `OMA.A225552Work.onBoard_finite` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.onBoard_finite (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.Finite
```

- `OMA.A225552Work.least_lengths_subsingleton` · line 97 · verified · axioms `propext`

```lean
OMA.A225552Work.least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
  {k | IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k}.Subsingleton
```

- `OMA.A225552Work.lengths_finite` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_finite (n : ℕ) : (OMA.A225552Work.lengths n).Finite
```

- `OMA.A225552Work.lengths_bddAbove` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_bddAbove (n : ℕ) : BddAbove (OMA.A225552Work.lengths n)
```

- `OMA.A225552Work.least_length_le_a` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k) : k ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained {n : ℕ} (h : (OMA.A225552Work.lengths n).Nonempty) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.reach_aligned` · line 125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (h : OMA.S_oeis_a225552.Reach blk q s) :
  q.1 = s.1 ∨ q.2 = s.2
```

- `OMA.A225552Work.mate_one_start` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_start {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Start n (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_win` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_win {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Win n 1 (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_least` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_least {n : ℕ} (hn : 3 ≤ n) : IsLeast {j | OMA.S_oeis_a225552.Win n j (1, 2) (2, 1) (0, 0)} 1
```

- `OMA.A225552Work.one_le_a` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained_of_three_le` · line 190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.kAdj_symm` · line 196 · verified · axioms `propext`

```lean
OMA.A225552Work.kAdj_symm {u v : ℤ × ℤ} (h : OMA.S_oeis_a225552.KAdj u v) : OMA.S_oeis_a225552.KAdj v u
```

- `OMA.A225552Work.start_after_moves` · line 200 · verified · axioms `propext`

```lean
OMA.A225552Work.start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk wk' q') (hb : OMA.S_oeis_a225552.BMove n wk' q' bk b) (hc : b ≠ q') :
  OMA.S_oeis_a225552.Start n wk' q' b
```

- `OMA.A225552Work.win_succ` · line 219 · verified · axioms `propext`

```lean
OMA.A225552Work.win_succ {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  OMA.S_oeis_a225552.Win n (k + 1) wk q bk
```

- `OMA.A225552Work.win_of_le` · line 229 · verified · axioms `propext`

```lean
OMA.A225552Work.win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ} (hij : i ≤ j) (h : OMA.S_oeis_a225552.Win n i wk q bk) :
  OMA.S_oeis_a225552.Win n j wk q bk
```

- `OMA.A225552Work.least_of_win_not_prev` · line 235 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n (k + 1) wk q bk)
  (hprev : ¬OMA.S_oeis_a225552.Win n k wk q bk) : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 1)
```

- `OMA.A225552Work.previous_length` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.previous_length {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 2)) :
  ∃ w r b, OMA.S_oeis_a225552.Start n w r b ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j w r b} (k + 1)
```

- `OMA.A225552Work.lengths_no_gaps` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_no_gaps {n k j : ℕ} (hk : k ∈ OMA.A225552Work.lengths n) (hj : 1 ≤ j) (hjk : j ≤ k) :
  j ∈ OMA.A225552Work.lengths n
```

- `OMA.A225552Work.lengths_eq_interval` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
  OMA.A225552Work.lengths n = Set.Icc 1 (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.boardTriples_finite` · line 293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_finite (n : ℕ) : (OMA.A225552Work.boardTriples n).Finite
```

- `OMA.A225552Work.lengths_subset_depth_image` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_subset_depth_image (n : ℕ) :
  OMA.A225552Work.lengths n ⊆ OMA.A225552Work.depth n '' OMA.A225552Work.boardTriples n
```

- `OMA.A225552Work.board_ncard` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.board_ncard (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.ncard = n ^ 2
```

- `OMA.A225552Work.boardTriples_ncard` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_ncard (n : ℕ) : (OMA.A225552Work.boardTriples n).ncard = n ^ 6
```

- `OMA.A225552Work.a_le_board_count` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_board_count {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.a n ≤ n ^ 6
```

- `OMA.A225552Work.ray_right_iff` · line 333 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 + ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 + ↑j, q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_left_iff` · line 354 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 - ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 - ↑j, q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_up_iff` · line 375 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 + ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 + ↑j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.ray_down_iff` · line 396 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 - ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 - ↑j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.reach_coordinates` · line 417 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)) ∨
      (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)) ∨
        (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)) ∨
          s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.clear_horizontal_iff` · line 428 · verified · axioms none

```lean
OMA.A225552Work.clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
  (∀ (x : ℤ), lo < x → x < hi → (x, y) ≠ w) ↔ ¬(lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `OMA.A225552Work.clear_vertical_iff` · line 438 · verified · axioms none

```lean
OMA.A225552Work.clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
  (∀ (y : ℤ), lo < y → y < hi → (x, y) ≠ w) ↔ ¬(lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `OMA.A225552Work.attacked_coordinates` · line 448 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.attacked_coordinates (w q b : ℤ × ℤ) :
  OMA.S_oeis_a225552.Attacked w q b ↔
    q.1 < b.1 ∧ q.2 = b.2 ∧ ¬(q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2) ∨
      b.1 < q.1 ∧ q.2 = b.2 ∧ ¬(b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2) ∨
        q.2 < b.2 ∧ q.1 = b.1 ∧ ¬(q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1) ∨
          b.2 < q.2 ∧ q.1 = b.1 ∧ ¬(b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1)
```

- `OMA.A225552Work.reach_or_iff` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach (fun t => p₁ t ∨ p₂ t) q s ↔
    OMA.S_oeis_a225552.Reach p₁ q s ∧ OMA.S_oeis_a225552.Reach p₂ q s
```

- `OMA.A225552Work.wmove_decomposed` · line 491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
  OMA.S_oeis_a225552.WMove n w q b w' q' ↔
    q' = q ∧
        OMA.S_oeis_a225552.OnBoard n w' ∧
          OMA.S_oeis_a225552.KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬OMA.S_oeis_a225552.KAdj w' b ∨
      w' = w ∧
        OMA.S_oeis_a225552.OnBoard n q' ∧
          q' ≠ w ∧ q' ≠ b ∧ OMA.S_oeis_a225552.Attacked w q q' ∧ OMA.S_oeis_a225552.Attacked b q q'
```

- `OMA.A225552Work.SquareInvolution.inv` · line 508 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.inv {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (self : OMA.A225552Work.SquareInvolution n f) :
  Function.Involutive f
```

- `OMA.A225552Work.SquareInvolution.board` · line 509 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.board {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (self : OMA.A225552Work.SquareInvolution n f)
  (s : ℤ × ℤ) : OMA.S_oeis_a225552.OnBoard n (f s) ↔ OMA.S_oeis_a225552.OnBoard n s
```

- `OMA.A225552Work.SquareInvolution.adj` · line 510 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.adj {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (self : OMA.A225552Work.SquareInvolution n f)
  (s t : ℤ × ℤ) : OMA.S_oeis_a225552.KAdj (f s) (f t) ↔ OMA.S_oeis_a225552.KAdj s t
```

- `OMA.A225552Work.SquareInvolution.attack` · line 511 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.attack {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (self : OMA.A225552Work.SquareInvolution n f)
  (w q b : ℤ × ℤ) : OMA.S_oeis_a225552.Attacked (f w) (f q) (f b) ↔ OMA.S_oeis_a225552.Attacked w q b
```

- `OMA.A225552Work.SquareInvolution.apply_twice` · line 518 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.apply_twice {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f)
  (s : ℤ × ℤ) : f (f s) = s
```

- `OMA.A225552Work.SquareInvolution.wmove` · line 520 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.SquareInvolution.wmove {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f)
  (wk q bk w r : ℤ × ℤ) :
  OMA.S_oeis_a225552.WMove n (f wk) (f q) (f bk) (f w) (f r) ↔ OMA.S_oeis_a225552.WMove n wk q bk w r
```

- `OMA.A225552Work.SquareInvolution.bmove` · line 524 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.bmove {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f)
  (w q bk b : ℤ × ℤ) : OMA.S_oeis_a225552.BMove n (f w) (f q) (f bk) (f b) ↔ OMA.S_oeis_a225552.BMove n w q bk b
```

- `OMA.A225552Work.SquareInvolution.start` · line 528 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.start {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f)
  (w q b : ℤ × ℤ) : OMA.S_oeis_a225552.Start n (f w) (f q) (f b) ↔ OMA.S_oeis_a225552.Start n w q b
```

- `OMA.A225552Work.SquareInvolution.win_forward` · line 532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.SquareInvolution.win_forward {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f)
  {k : ℕ} {wk q bk : ℤ × ℤ} (hw : OMA.S_oeis_a225552.Win n k wk q bk) : OMA.S_oeis_a225552.Win n k (f wk) (f q) (f bk)
```

- `OMA.A225552Work.SquareInvolution.win` · line 553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.SquareInvolution.win {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f) (k : ℕ)
  (wk q bk : ℤ × ℤ) : OMA.S_oeis_a225552.Win n k (f wk) (f q) (f bk) ↔ OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.swapInvolution` · line 562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.swapInvolution (n : ℕ) : OMA.A225552Work.SquareInvolution n Prod.swap
```

- `OMA.A225552Work.reflectXInvolution` · line 574 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reflectXInvolution (n : ℕ) : OMA.A225552Work.SquareInvolution n (OMA.A225552Work.reflectX n)
```

- `OMA.A225552Work.win_swap` · line 589 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_swap (n k : ℕ) (wk q bk : ℤ × ℤ) :
  OMA.S_oeis_a225552.Win n k wk.swap q.swap bk.swap ↔ OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.win_reflectX` · line 593 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_reflectX (n k : ℕ) (wk q bk : ℤ × ℤ) :
  OMA.S_oeis_a225552.Win n k (OMA.A225552Work.reflectX n wk) (OMA.A225552Work.reflectX n q)
      (OMA.A225552Work.reflectX n bk) ↔
    OMA.S_oeis_a225552.Win n k wk q bk
```

### [`scratch.lean`](lean/scratch.lean)

**verified.**

- `OMA.A225552Work.onBoard_finite` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.onBoard_finite (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.Finite
```

- `OMA.A225552Work.least_lengths_subsingleton` · line 97 · verified · axioms `propext`

```lean
OMA.A225552Work.least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
  {k | IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k}.Subsingleton
```

- `OMA.A225552Work.lengths_finite` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_finite (n : ℕ) : (OMA.A225552Work.lengths n).Finite
```

- `OMA.A225552Work.lengths_bddAbove` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_bddAbove (n : ℕ) : BddAbove (OMA.A225552Work.lengths n)
```

- `OMA.A225552Work.least_length_le_a` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k) : k ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained {n : ℕ} (h : (OMA.A225552Work.lengths n).Nonempty) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.reach_aligned` · line 125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (h : OMA.S_oeis_a225552.Reach blk q s) :
  q.1 = s.1 ∨ q.2 = s.2
```

- `OMA.A225552Work.mate_one_start` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_start {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Start n (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_win` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_win {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Win n 1 (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_least` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_least {n : ℕ} (hn : 3 ≤ n) : IsLeast {j | OMA.S_oeis_a225552.Win n j (1, 2) (2, 1) (0, 0)} 1
```

- `OMA.A225552Work.one_le_a` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained_of_three_le` · line 190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.kAdj_symm` · line 196 · verified · axioms `propext`

```lean
OMA.A225552Work.kAdj_symm {u v : ℤ × ℤ} (h : OMA.S_oeis_a225552.KAdj u v) : OMA.S_oeis_a225552.KAdj v u
```

- `OMA.A225552Work.start_after_moves` · line 200 · verified · axioms `propext`

```lean
OMA.A225552Work.start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk wk' q') (hb : OMA.S_oeis_a225552.BMove n wk' q' bk b) (hc : b ≠ q') :
  OMA.S_oeis_a225552.Start n wk' q' b
```

- `OMA.A225552Work.win_succ` · line 219 · verified · axioms `propext`

```lean
OMA.A225552Work.win_succ {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  OMA.S_oeis_a225552.Win n (k + 1) wk q bk
```

- `OMA.A225552Work.win_of_le` · line 229 · verified · axioms `propext`

```lean
OMA.A225552Work.win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ} (hij : i ≤ j) (h : OMA.S_oeis_a225552.Win n i wk q bk) :
  OMA.S_oeis_a225552.Win n j wk q bk
```

- `OMA.A225552Work.least_of_win_not_prev` · line 235 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n (k + 1) wk q bk)
  (hprev : ¬OMA.S_oeis_a225552.Win n k wk q bk) : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 1)
```

- `OMA.A225552Work.previous_length` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.previous_length {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 2)) :
  ∃ w r b, OMA.S_oeis_a225552.Start n w r b ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j w r b} (k + 1)
```

- `OMA.A225552Work.lengths_no_gaps` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_no_gaps {n k j : ℕ} (hk : k ∈ OMA.A225552Work.lengths n) (hj : 1 ≤ j) (hjk : j ≤ k) :
  j ∈ OMA.A225552Work.lengths n
```

- `OMA.A225552Work.lengths_eq_interval` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
  OMA.A225552Work.lengths n = Set.Icc 1 (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.boardTriples_finite` · line 293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_finite (n : ℕ) : (OMA.A225552Work.boardTriples n).Finite
```

- `OMA.A225552Work.lengths_subset_depth_image` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_subset_depth_image (n : ℕ) :
  OMA.A225552Work.lengths n ⊆ OMA.A225552Work.depth n '' OMA.A225552Work.boardTriples n
```

- `OMA.A225552Work.board_ncard` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.board_ncard (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.ncard = n ^ 2
```

- `OMA.A225552Work.boardTriples_ncard` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_ncard (n : ℕ) : (OMA.A225552Work.boardTriples n).ncard = n ^ 6
```

- `OMA.A225552Work.a_le_board_count` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_board_count {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.a n ≤ n ^ 6
```

- `OMA.A225552Work.ray_right_iff` · line 333 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 + ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 + ↑j, q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_left_iff` · line 354 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 - ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 - ↑j, q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_up_iff` · line 375 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 + ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 + ↑j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.ray_down_iff` · line 396 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 - ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 - ↑j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.reach_coordinates` · line 417 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)) ∨
      (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)) ∨
        (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)) ∨
          s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.clear_horizontal_iff` · line 428 · verified · axioms none

```lean
OMA.A225552Work.clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
  (∀ (x : ℤ), lo < x → x < hi → (x, y) ≠ w) ↔ ¬(lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `OMA.A225552Work.clear_vertical_iff` · line 438 · verified · axioms none

```lean
OMA.A225552Work.clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
  (∀ (y : ℤ), lo < y → y < hi → (x, y) ≠ w) ↔ ¬(lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `OMA.A225552Work.attacked_coordinates` · line 448 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.attacked_coordinates (w q b : ℤ × ℤ) :
  OMA.S_oeis_a225552.Attacked w q b ↔
    q.1 < b.1 ∧ q.2 = b.2 ∧ ¬(q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2) ∨
      b.1 < q.1 ∧ q.2 = b.2 ∧ ¬(b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2) ∨
        q.2 < b.2 ∧ q.1 = b.1 ∧ ¬(q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1) ∨
          b.2 < q.2 ∧ q.1 = b.1 ∧ ¬(b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1)
```

- `OMA.A225552Work.reach_or_iff` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach (fun t => p₁ t ∨ p₂ t) q s ↔
    OMA.S_oeis_a225552.Reach p₁ q s ∧ OMA.S_oeis_a225552.Reach p₂ q s
```

- `OMA.A225552Work.wmove_decomposed` · line 491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
  OMA.S_oeis_a225552.WMove n w q b w' q' ↔
    q' = q ∧
        OMA.S_oeis_a225552.OnBoard n w' ∧
          OMA.S_oeis_a225552.KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬OMA.S_oeis_a225552.KAdj w' b ∨
      w' = w ∧
        OMA.S_oeis_a225552.OnBoard n q' ∧
          q' ≠ w ∧ q' ≠ b ∧ OMA.S_oeis_a225552.Attacked w q q' ∧ OMA.S_oeis_a225552.Attacked b q q'
```

- `OMA.A225552Work.mem_squares` · line 513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mem_squares (n : ℕ) (s : ℤ × ℤ) : s ∈ OMA.A225552Work.squares n ↔ OMA.S_oeis_a225552.OnBoard n s
```

- `OMA.A225552Work.mem_positions` · line 531 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mem_positions (n : ℕ) (p : OMA.A225552Work.Position) :
  p ∈ OMA.A225552Work.positions n ↔
    OMA.S_oeis_a225552.OnBoard n p.1 ∧ OMA.S_oeis_a225552.OnBoard n p.2.1 ∧ OMA.S_oeis_a225552.OnBoard n p.2.2
```

- `OMA.A225552Work.start_mem_positions` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.start_mem_positions {n : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Start n wk q bk) :
  (wk, q, bk) ∈ OMA.A225552Work.positions n
```

- `OMA.A225552Work.wmove_mem_candidates` · line 542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_mem_candidates {n : ℕ} {wk q bk w r : ℤ × ℤ} (h : OMA.S_oeis_a225552.WMove n wk q bk w r) :
  (w, r) ∈ OMA.A225552Work.candidates n wk q
```

- `OMA.A225552Work.nonStalemate_iff` · line 559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.nonStalemate_iff (n : ℕ) (wk q bk : ℤ × ℤ) :
  OMA.A225552Work.nonStalemate n wk q bk ↔
    OMA.S_oeis_a225552.Attacked wk q bk ∨ ∃ b, OMA.S_oeis_a225552.BMove n wk q bk b
```

- `OMA.A225552Work.winCheck_iff` · line 576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.winCheck_iff (n k : ℕ) (p : OMA.A225552Work.Position) :
  OMA.A225552Work.winCheck n k p = true ↔ OMA.S_oeis_a225552.Win n k p.1 p.2.1 p.2.2
```

### [`small.lean`](lean/unverified/small.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   OfNat ℕ 0
> numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
>   ℕ
> due to the absence of the instance above
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

- `cert3_0_0` · line 27 · unverified · axioms unavailable

```lean
lemma cert3_0_0 : ∀ b ∈ squares 3,
    Start 3 (0,0) (0,0) b →
    rankStep 3 rank3 policy3 ((0,0),(0,0),b) ∧
      rank3 ((0,0),(0,0),b) ≤ 3
```

- `cert3_0_1` · line 34 · unverified · axioms unavailable

```lean
lemma cert3_0_1 : ∀ b ∈ squares 3,
    Start 3 (0,0) (1,0) b →
    rankStep 3 rank3 policy3 ((0,0),(1,0),b) ∧
      rank3 ((0,0),(1,0),b) ≤ 3
```

- `cert3_0_2` · line 41 · unverified · axioms unavailable

```lean
lemma cert3_0_2 : ∀ b ∈ squares 3,
    Start 3 (0,0) (2,0) b →
    rankStep 3 rank3 policy3 ((0,0),(2,0),b) ∧
      rank3 ((0,0),(2,0),b) ≤ 3
```

- `cert3_0_3` · line 48 · unverified · axioms unavailable

```lean
lemma cert3_0_3 : ∀ b ∈ squares 3,
    Start 3 (0,0) (0,1) b →
    rankStep 3 rank3 policy3 ((0,0),(0,1),b) ∧
      rank3 ((0,0),(0,1),b) ≤ 3
```

- `cert3_0_4` · line 55 · unverified · axioms unavailable

```lean
lemma cert3_0_4 : ∀ b ∈ squares 3,
    Start 3 (0,0) (1,1) b →
    rankStep 3 rank3 policy3 ((0,0),(1,1),b) ∧
      rank3 ((0,0),(1,1),b) ≤ 3
```

- `cert3_0_5` · line 62 · unverified · axioms unavailable

```lean
lemma cert3_0_5 : ∀ b ∈ squares 3,
    Start 3 (0,0) (2,1) b →
    rankStep 3 rank3 policy3 ((0,0),(2,1),b) ∧
      rank3 ((0,0),(2,1),b) ≤ 3
```

- `cert3_0_6` · line 69 · unverified · axioms unavailable

```lean
lemma cert3_0_6 : ∀ b ∈ squares 3,
    Start 3 (0,0) (0,2) b →
    rankStep 3 rank3 policy3 ((0,0),(0,2),b) ∧
      rank3 ((0,0),(0,2),b) ≤ 3
```

- `cert3_0_7` · line 76 · unverified · axioms unavailable

```lean
lemma cert3_0_7 : ∀ b ∈ squares 3,
    Start 3 (0,0) (1,2) b →
    rankStep 3 rank3 policy3 ((0,0),(1,2),b) ∧
      rank3 ((0,0),(1,2),b) ≤ 3
```

- `cert3_0_8` · line 83 · unverified · axioms unavailable

```lean
lemma cert3_0_8 : ∀ b ∈ squares 3,
    Start 3 (0,0) (2,2) b →
    rankStep 3 rank3 policy3 ((0,0),(2,2),b) ∧
      rank3 ((0,0),(2,2),b) ≤ 3
```

- `cert3_1_0` · line 90 · unverified · axioms unavailable

```lean
lemma cert3_1_0 : ∀ b ∈ squares 3,
    Start 3 (1,0) (0,0) b →
    rankStep 3 rank3 policy3 ((1,0),(0,0),b) ∧
      rank3 ((1,0),(0,0),b) ≤ 3
```

- `cert3_1_1` · line 97 · unverified · axioms unavailable

```lean
lemma cert3_1_1 : ∀ b ∈ squares 3,
    Start 3 (1,0) (1,0) b →
    rankStep 3 rank3 policy3 ((1,0),(1,0),b) ∧
      rank3 ((1,0),(1,0),b) ≤ 3
```

- `cert3_1_2` · line 104 · unverified · axioms unavailable

```lean
lemma cert3_1_2 : ∀ b ∈ squares 3,
    Start 3 (1,0) (2,0) b →
    rankStep 3 rank3 policy3 ((1,0),(2,0),b) ∧
      rank3 ((1,0),(2,0),b) ≤ 3
```

- `cert3_1_3` · line 111 · unverified · axioms unavailable

```lean
lemma cert3_1_3 : ∀ b ∈ squares 3,
    Start 3 (1,0) (0,1) b →
    rankStep 3 rank3 policy3 ((1,0),(0,1),b) ∧
      rank3 ((1,0),(0,1),b) ≤ 3
```

- `cert3_1_4` · line 118 · unverified · axioms unavailable

```lean
lemma cert3_1_4 : ∀ b ∈ squares 3,
    Start 3 (1,0) (1,1) b →
    rankStep 3 rank3 policy3 ((1,0),(1,1),b) ∧
      rank3 ((1,0),(1,1),b) ≤ 3
```

- `cert3_1_5` · line 125 · unverified · axioms unavailable

```lean
lemma cert3_1_5 : ∀ b ∈ squares 3,
    Start 3 (1,0) (2,1) b →
    rankStep 3 rank3 policy3 ((1,0),(2,1),b) ∧
      rank3 ((1,0),(2,1),b) ≤ 3
```

- `cert3_1_6` · line 132 · unverified · axioms unavailable

```lean
lemma cert3_1_6 : ∀ b ∈ squares 3,
    Start 3 (1,0) (0,2) b →
    rankStep 3 rank3 policy3 ((1,0),(0,2),b) ∧
      rank3 ((1,0),(0,2),b) ≤ 3
```

- `cert3_1_7` · line 139 · unverified · axioms unavailable

```lean
lemma cert3_1_7 : ∀ b ∈ squares 3,
    Start 3 (1,0) (1,2) b →
    rankStep 3 rank3 policy3 ((1,0),(1,2),b) ∧
      rank3 ((1,0),(1,2),b) ≤ 3
```

- `cert3_1_8` · line 146 · unverified · axioms unavailable

```lean
lemma cert3_1_8 : ∀ b ∈ squares 3,
    Start 3 (1,0) (2,2) b →
    rankStep 3 rank3 policy3 ((1,0),(2,2),b) ∧
      rank3 ((1,0),(2,2),b) ≤ 3
```

- `cert3_2_0` · line 153 · unverified · axioms unavailable

```lean
lemma cert3_2_0 : ∀ b ∈ squares 3,
    Start 3 (2,0) (0,0) b →
    rankStep 3 rank3 policy3 ((2,0),(0,0),b) ∧
      rank3 ((2,0),(0,0),b) ≤ 3
```

- `cert3_2_1` · line 160 · unverified · axioms unavailable

```lean
lemma cert3_2_1 : ∀ b ∈ squares 3,
    Start 3 (2,0) (1,0) b →
    rankStep 3 rank3 policy3 ((2,0),(1,0),b) ∧
      rank3 ((2,0),(1,0),b) ≤ 3
```

- `cert3_2_2` · line 167 · unverified · axioms unavailable

```lean
lemma cert3_2_2 : ∀ b ∈ squares 3,
    Start 3 (2,0) (2,0) b →
    rankStep 3 rank3 policy3 ((2,0),(2,0),b) ∧
      rank3 ((2,0),(2,0),b) ≤ 3
```

- `cert3_2_3` · line 174 · unverified · axioms unavailable

```lean
lemma cert3_2_3 : ∀ b ∈ squares 3,
    Start 3 (2,0) (0,1) b →
    rankStep 3 rank3 policy3 ((2,0),(0,1),b) ∧
      rank3 ((2,0),(0,1),b) ≤ 3
```

- `cert3_2_4` · line 181 · unverified · axioms unavailable

```lean
lemma cert3_2_4 : ∀ b ∈ squares 3,
    Start 3 (2,0) (1,1) b →
    rankStep 3 rank3 policy3 ((2,0),(1,1),b) ∧
      rank3 ((2,0),(1,1),b) ≤ 3
```

- `cert3_2_5` · line 188 · unverified · axioms unavailable

```lean
lemma cert3_2_5 : ∀ b ∈ squares 3,
    Start 3 (2,0) (2,1) b →
    rankStep 3 rank3 policy3 ((2,0),(2,1),b) ∧
      rank3 ((2,0),(2,1),b) ≤ 3
```

- `cert3_2_6` · line 195 · unverified · axioms unavailable

```lean
lemma cert3_2_6 : ∀ b ∈ squares 3,
    Start 3 (2,0) (0,2) b →
    rankStep 3 rank3 policy3 ((2,0),(0,2),b) ∧
      rank3 ((2,0),(0,2),b) ≤ 3
```

- `cert3_2_7` · line 202 · unverified · axioms unavailable

```lean
lemma cert3_2_7 : ∀ b ∈ squares 3,
    Start 3 (2,0) (1,2) b →
    rankStep 3 rank3 policy3 ((2,0),(1,2),b) ∧
      rank3 ((2,0),(1,2),b) ≤ 3
```

- `cert3_2_8` · line 209 · unverified · axioms unavailable

```lean
lemma cert3_2_8 : ∀ b ∈ squares 3,
    Start 3 (2,0) (2,2) b →
    rankStep 3 rank3 policy3 ((2,0),(2,2),b) ∧
      rank3 ((2,0),(2,2),b) ≤ 3
```

- `cert3_3_0` · line 216 · unverified · axioms unavailable

```lean
lemma cert3_3_0 : ∀ b ∈ squares 3,
    Start 3 (0,1) (0,0) b →
    rankStep 3 rank3 policy3 ((0,1),(0,0),b) ∧
      rank3 ((0,1),(0,0),b) ≤ 3
```

- `cert3_3_1` · line 223 · unverified · axioms unavailable

```lean
lemma cert3_3_1 : ∀ b ∈ squares 3,
    Start 3 (0,1) (1,0) b →
    rankStep 3 rank3 policy3 ((0,1),(1,0),b) ∧
      rank3 ((0,1),(1,0),b) ≤ 3
```

- `cert3_3_2` · line 230 · unverified · axioms unavailable

```lean
lemma cert3_3_2 : ∀ b ∈ squares 3,
    Start 3 (0,1) (2,0) b →
    rankStep 3 rank3 policy3 ((0,1),(2,0),b) ∧
      rank3 ((0,1),(2,0),b) ≤ 3
```

- `cert3_3_3` · line 237 · unverified · axioms unavailable

```lean
lemma cert3_3_3 : ∀ b ∈ squares 3,
    Start 3 (0,1) (0,1) b →
    rankStep 3 rank3 policy3 ((0,1),(0,1),b) ∧
      rank3 ((0,1),(0,1),b) ≤ 3
```

- `cert3_3_4` · line 244 · unverified · axioms unavailable

```lean
lemma cert3_3_4 : ∀ b ∈ squares 3,
    Start 3 (0,1) (1,1) b →
    rankStep 3 rank3 policy3 ((0,1),(1,1),b) ∧
      rank3 ((0,1),(1,1),b) ≤ 3
```

- `cert3_3_5` · line 251 · unverified · axioms unavailable

```lean
lemma cert3_3_5 : ∀ b ∈ squares 3,
    Start 3 (0,1) (2,1) b →
    rankStep 3 rank3 policy3 ((0,1),(2,1),b) ∧
      rank3 ((0,1),(2,1),b) ≤ 3
```

- `cert3_3_6` · line 258 · unverified · axioms unavailable

```lean
lemma cert3_3_6 : ∀ b ∈ squares 3,
    Start 3 (0,1) (0,2) b →
    rankStep 3 rank3 policy3 ((0,1),(0,2),b) ∧
      rank3 ((0,1),(0,2),b) ≤ 3
```

- `cert3_3_7` · line 265 · unverified · axioms unavailable

```lean
lemma cert3_3_7 : ∀ b ∈ squares 3,
    Start 3 (0,1) (1,2) b →
    rankStep 3 rank3 policy3 ((0,1),(1,2),b) ∧
      rank3 ((0,1),(1,2),b) ≤ 3
```

- `cert3_3_8` · line 272 · unverified · axioms unavailable

```lean
lemma cert3_3_8 : ∀ b ∈ squares 3,
    Start 3 (0,1) (2,2) b →
    rankStep 3 rank3 policy3 ((0,1),(2,2),b) ∧
      rank3 ((0,1),(2,2),b) ≤ 3
```

- `cert3_4_0` · line 279 · unverified · axioms unavailable

```lean
lemma cert3_4_0 : ∀ b ∈ squares 3,
    Start 3 (1,1) (0,0) b →
    rankStep 3 rank3 policy3 ((1,1),(0,0),b) ∧
      rank3 ((1,1),(0,0),b) ≤ 3
```

- `cert3_4_1` · line 286 · unverified · axioms unavailable

```lean
lemma cert3_4_1 : ∀ b ∈ squares 3,
    Start 3 (1,1) (1,0) b →
    rankStep 3 rank3 policy3 ((1,1),(1,0),b) ∧
      rank3 ((1,1),(1,0),b) ≤ 3
```

- `cert3_4_2` · line 293 · unverified · axioms unavailable

```lean
lemma cert3_4_2 : ∀ b ∈ squares 3,
    Start 3 (1,1) (2,0) b →
    rankStep 3 rank3 policy3 ((1,1),(2,0),b) ∧
      rank3 ((1,1),(2,0),b) ≤ 3
```

- `cert3_4_3` · line 300 · unverified · axioms unavailable

```lean
lemma cert3_4_3 : ∀ b ∈ squares 3,
    Start 3 (1,1) (0,1) b →
    rankStep 3 rank3 policy3 ((1,1),(0,1),b) ∧
      rank3 ((1,1),(0,1),b) ≤ 3
```

- `cert3_4_4` · line 307 · unverified · axioms unavailable

```lean
lemma cert3_4_4 : ∀ b ∈ squares 3,
    Start 3 (1,1) (1,1) b →
    rankStep 3 rank3 policy3 ((1,1),(1,1),b) ∧
      rank3 ((1,1),(1,1),b) ≤ 3
```

- `cert3_4_5` · line 314 · unverified · axioms unavailable

```lean
lemma cert3_4_5 : ∀ b ∈ squares 3,
    Start 3 (1,1) (2,1) b →
    rankStep 3 rank3 policy3 ((1,1),(2,1),b) ∧
      rank3 ((1,1),(2,1),b) ≤ 3
```

- `cert3_4_6` · line 321 · unverified · axioms unavailable

```lean
lemma cert3_4_6 : ∀ b ∈ squares 3,
    Start 3 (1,1) (0,2) b →
    rankStep 3 rank3 policy3 ((1,1),(0,2),b) ∧
      rank3 ((1,1),(0,2),b) ≤ 3
```

- `cert3_4_7` · line 328 · unverified · axioms unavailable

```lean
lemma cert3_4_7 : ∀ b ∈ squares 3,
    Start 3 (1,1) (1,2) b →
    rankStep 3 rank3 policy3 ((1,1),(1,2),b) ∧
      rank3 ((1,1),(1,2),b) ≤ 3
```

- `cert3_4_8` · line 335 · unverified · axioms unavailable

```lean
lemma cert3_4_8 : ∀ b ∈ squares 3,
    Start 3 (1,1) (2,2) b →
    rankStep 3 rank3 policy3 ((1,1),(2,2),b) ∧
      rank3 ((1,1),(2,2),b) ≤ 3
```

- `cert3_5_0` · line 342 · unverified · axioms unavailable

```lean
lemma cert3_5_0 : ∀ b ∈ squares 3,
    Start 3 (2,1) (0,0) b →
    rankStep 3 rank3 policy3 ((2,1),(0,0),b) ∧
      rank3 ((2,1),(0,0),b) ≤ 3
```

- `cert3_5_1` · line 349 · unverified · axioms unavailable

```lean
lemma cert3_5_1 : ∀ b ∈ squares 3,
    Start 3 (2,1) (1,0) b →
    rankStep 3 rank3 policy3 ((2,1),(1,0),b) ∧
      rank3 ((2,1),(1,0),b) ≤ 3
```

- `cert3_5_2` · line 356 · unverified · axioms unavailable

```lean
lemma cert3_5_2 : ∀ b ∈ squares 3,
    Start 3 (2,1) (2,0) b →
    rankStep 3 rank3 policy3 ((2,1),(2,0),b) ∧
      rank3 ((2,1),(2,0),b) ≤ 3
```

- `cert3_5_3` · line 363 · unverified · axioms unavailable

```lean
lemma cert3_5_3 : ∀ b ∈ squares 3,
    Start 3 (2,1) (0,1) b →
    rankStep 3 rank3 policy3 ((2,1),(0,1),b) ∧
      rank3 ((2,1),(0,1),b) ≤ 3
```

- `cert3_5_4` · line 370 · unverified · axioms unavailable

```lean
lemma cert3_5_4 : ∀ b ∈ squares 3,
    Start 3 (2,1) (1,1) b →
    rankStep 3 rank3 policy3 ((2,1),(1,1),b) ∧
      rank3 ((2,1),(1,1),b) ≤ 3
```

- `cert3_5_5` · line 377 · unverified · axioms unavailable

```lean
lemma cert3_5_5 : ∀ b ∈ squares 3,
    Start 3 (2,1) (2,1) b →
    rankStep 3 rank3 policy3 ((2,1),(2,1),b) ∧
      rank3 ((2,1),(2,1),b) ≤ 3
```

- `cert3_5_6` · line 384 · unverified · axioms unavailable

```lean
lemma cert3_5_6 : ∀ b ∈ squares 3,
    Start 3 (2,1) (0,2) b →
    rankStep 3 rank3 policy3 ((2,1),(0,2),b) ∧
      rank3 ((2,1),(0,2),b) ≤ 3
```

- `cert3_5_7` · line 391 · unverified · axioms unavailable

```lean
lemma cert3_5_7 : ∀ b ∈ squares 3,
    Start 3 (2,1) (1,2) b →
    rankStep 3 rank3 policy3 ((2,1),(1,2),b) ∧
      rank3 ((2,1),(1,2),b) ≤ 3
```

- `cert3_5_8` · line 398 · unverified · axioms unavailable

```lean
lemma cert3_5_8 : ∀ b ∈ squares 3,
    Start 3 (2,1) (2,2) b →
    rankStep 3 rank3 policy3 ((2,1),(2,2),b) ∧
      rank3 ((2,1),(2,2),b) ≤ 3
```

- `cert3_6_0` · line 405 · unverified · axioms unavailable

```lean
lemma cert3_6_0 : ∀ b ∈ squares 3,
    Start 3 (0,2) (0,0) b →
    rankStep 3 rank3 policy3 ((0,2),(0,0),b) ∧
      rank3 ((0,2),(0,0),b) ≤ 3
```

- `cert3_6_1` · line 412 · unverified · axioms unavailable

```lean
lemma cert3_6_1 : ∀ b ∈ squares 3,
    Start 3 (0,2) (1,0) b →
    rankStep 3 rank3 policy3 ((0,2),(1,0),b) ∧
      rank3 ((0,2),(1,0),b) ≤ 3
```

- `cert3_6_2` · line 419 · unverified · axioms unavailable

```lean
lemma cert3_6_2 : ∀ b ∈ squares 3,
    Start 3 (0,2) (2,0) b →
    rankStep 3 rank3 policy3 ((0,2),(2,0),b) ∧
      rank3 ((0,2),(2,0),b) ≤ 3
```

- `cert3_6_3` · line 426 · unverified · axioms unavailable

```lean
lemma cert3_6_3 : ∀ b ∈ squares 3,
    Start 3 (0,2) (0,1) b →
    rankStep 3 rank3 policy3 ((0,2),(0,1),b) ∧
      rank3 ((0,2),(0,1),b) ≤ 3
```

- `cert3_6_4` · line 433 · unverified · axioms unavailable

```lean
lemma cert3_6_4 : ∀ b ∈ squares 3,
    Start 3 (0,2) (1,1) b →
    rankStep 3 rank3 policy3 ((0,2),(1,1),b) ∧
      rank3 ((0,2),(1,1),b) ≤ 3
```

- `cert3_6_5` · line 440 · unverified · axioms unavailable

```lean
lemma cert3_6_5 : ∀ b ∈ squares 3,
    Start 3 (0,2) (2,1) b →
    rankStep 3 rank3 policy3 ((0,2),(2,1),b) ∧
      rank3 ((0,2),(2,1),b) ≤ 3
```

- `cert3_6_6` · line 447 · unverified · axioms unavailable

```lean
lemma cert3_6_6 : ∀ b ∈ squares 3,
    Start 3 (0,2) (0,2) b →
    rankStep 3 rank3 policy3 ((0,2),(0,2),b) ∧
      rank3 ((0,2),(0,2),b) ≤ 3
```

- `cert3_6_7` · line 454 · unverified · axioms unavailable

```lean
lemma cert3_6_7 : ∀ b ∈ squares 3,
    Start 3 (0,2) (1,2) b →
    rankStep 3 rank3 policy3 ((0,2),(1,2),b) ∧
      rank3 ((0,2),(1,2),b) ≤ 3
```

- `cert3_6_8` · line 461 · unverified · axioms unavailable

```lean
lemma cert3_6_8 : ∀ b ∈ squares 3,
    Start 3 (0,2) (2,2) b →
    rankStep 3 rank3 policy3 ((0,2),(2,2),b) ∧
      rank3 ((0,2),(2,2),b) ≤ 3
```

- `cert3_7_0` · line 468 · unverified · axioms unavailable

```lean
lemma cert3_7_0 : ∀ b ∈ squares 3,
    Start 3 (1,2) (0,0) b →
    rankStep 3 rank3 policy3 ((1,2),(0,0),b) ∧
      rank3 ((1,2),(0,0),b) ≤ 3
```

- `cert3_7_1` · line 475 · unverified · axioms unavailable

```lean
lemma cert3_7_1 : ∀ b ∈ squares 3,
    Start 3 (1,2) (1,0) b →
    rankStep 3 rank3 policy3 ((1,2),(1,0),b) ∧
      rank3 ((1,2),(1,0),b) ≤ 3
```

- `cert3_7_2` · line 482 · unverified · axioms unavailable

```lean
lemma cert3_7_2 : ∀ b ∈ squares 3,
    Start 3 (1,2) (2,0) b →
    rankStep 3 rank3 policy3 ((1,2),(2,0),b) ∧
      rank3 ((1,2),(2,0),b) ≤ 3
```

- `cert3_7_3` · line 489 · unverified · axioms unavailable

```lean
lemma cert3_7_3 : ∀ b ∈ squares 3,
    Start 3 (1,2) (0,1) b →
    rankStep 3 rank3 policy3 ((1,2),(0,1),b) ∧
      rank3 ((1,2),(0,1),b) ≤ 3
```

- `cert3_7_4` · line 496 · unverified · axioms unavailable

```lean
lemma cert3_7_4 : ∀ b ∈ squares 3,
    Start 3 (1,2) (1,1) b →
    rankStep 3 rank3 policy3 ((1,2),(1,1),b) ∧
      rank3 ((1,2),(1,1),b) ≤ 3
```

- `cert3_7_5` · line 503 · unverified · axioms unavailable

```lean
lemma cert3_7_5 : ∀ b ∈ squares 3,
    Start 3 (1,2) (2,1) b →
    rankStep 3 rank3 policy3 ((1,2),(2,1),b) ∧
      rank3 ((1,2),(2,1),b) ≤ 3
```

- `cert3_7_6` · line 510 · unverified · axioms unavailable

```lean
lemma cert3_7_6 : ∀ b ∈ squares 3,
    Start 3 (1,2) (0,2) b →
    rankStep 3 rank3 policy3 ((1,2),(0,2),b) ∧
      rank3 ((1,2),(0,2),b) ≤ 3
```

- `cert3_7_7` · line 517 · unverified · axioms unavailable

```lean
lemma cert3_7_7 : ∀ b ∈ squares 3,
    Start 3 (1,2) (1,2) b →
    rankStep 3 rank3 policy3 ((1,2),(1,2),b) ∧
      rank3 ((1,2),(1,2),b) ≤ 3
```

- `cert3_7_8` · line 524 · unverified · axioms unavailable

```lean
lemma cert3_7_8 : ∀ b ∈ squares 3,
    Start 3 (1,2) (2,2) b →
    rankStep 3 rank3 policy3 ((1,2),(2,2),b) ∧
      rank3 ((1,2),(2,2),b) ≤ 3
```

- `cert3_8_0` · line 531 · unverified · axioms unavailable

```lean
lemma cert3_8_0 : ∀ b ∈ squares 3,
    Start 3 (2,2) (0,0) b →
    rankStep 3 rank3 policy3 ((2,2),(0,0),b) ∧
      rank3 ((2,2),(0,0),b) ≤ 3
```

- `cert3_8_1` · line 538 · unverified · axioms unavailable

```lean
lemma cert3_8_1 : ∀ b ∈ squares 3,
    Start 3 (2,2) (1,0) b →
    rankStep 3 rank3 policy3 ((2,2),(1,0),b) ∧
      rank3 ((2,2),(1,0),b) ≤ 3
```

- `cert3_8_2` · line 545 · unverified · axioms unavailable

```lean
lemma cert3_8_2 : ∀ b ∈ squares 3,
    Start 3 (2,2) (2,0) b →
    rankStep 3 rank3 policy3 ((2,2),(2,0),b) ∧
      rank3 ((2,2),(2,0),b) ≤ 3
```

- `cert3_8_3` · line 552 · unverified · axioms unavailable

```lean
lemma cert3_8_3 : ∀ b ∈ squares 3,
    Start 3 (2,2) (0,1) b →
    rankStep 3 rank3 policy3 ((2,2),(0,1),b) ∧
      rank3 ((2,2),(0,1),b) ≤ 3
```

- `cert3_8_4` · line 559 · unverified · axioms unavailable

```lean
lemma cert3_8_4 : ∀ b ∈ squares 3,
    Start 3 (2,2) (1,1) b →
    rankStep 3 rank3 policy3 ((2,2),(1,1),b) ∧
      rank3 ((2,2),(1,1),b) ≤ 3
```

- `cert3_8_5` · line 566 · unverified · axioms unavailable

```lean
lemma cert3_8_5 : ∀ b ∈ squares 3,
    Start 3 (2,2) (2,1) b →
    rankStep 3 rank3 policy3 ((2,2),(2,1),b) ∧
      rank3 ((2,2),(2,1),b) ≤ 3
```

- `cert3_8_6` · line 573 · unverified · axioms unavailable

```lean
lemma cert3_8_6 : ∀ b ∈ squares 3,
    Start 3 (2,2) (0,2) b →
    rankStep 3 rank3 policy3 ((2,2),(0,2),b) ∧
      rank3 ((2,2),(0,2),b) ≤ 3
```

- `cert3_8_7` · line 580 · unverified · axioms unavailable

```lean
lemma cert3_8_7 : ∀ b ∈ squares 3,
    Start 3 (2,2) (1,2) b →
    rankStep 3 rank3 policy3 ((2,2),(1,2),b) ∧
      rank3 ((2,2),(1,2),b) ≤ 3
```

- `cert3_8_8` · line 587 · unverified · axioms unavailable

```lean
lemma cert3_8_8 : ∀ b ∈ squares 3,
    Start 3 (2,2) (2,2) b →
    rankStep 3 rank3 policy3 ((2,2),(2,2),b) ∧
      rank3 ((2,2),(2,2),b) ≤ 3
```

- `rank3_certificate` · line 593 · unverified · axioms unavailable

```lean
lemma rank3_certificate : ∀ p ∈ positions 3, Start 3 p.1 p.2.1 p.2.2 →
    rankStep 3 rank3 policy3 p ∧ rank3 p ≤ 3
```

- `a_three_le` · line 685 · unverified · axioms unavailable

```lean
lemma a_three_le : a 3 ≤ 3
```

- `lower_three_check` · line 692 · unverified · axioms unavailable

```lean
lemma lower_three_check : winCheck 3 2 ((0,0),(1,0),(0,2)) = false
```

- `lower_three_start` · line 694 · unverified · axioms unavailable

```lean
lemma lower_three_start : Start 3 (0,0) (1,0) (0,2)
```

- `lower_three_not_win` · line 696 · unverified · axioms unavailable

```lean
lemma lower_three_not_win : ¬ Win 3 2 (0,0) (1,0) (0,2)
```

- `a_three` · line 705 · unverified · axioms unavailable

```lean
lemma a_three : a 3 = 3
```

### [`strip-defence-test.lean`](lean/strip-defence-test.lean)

**verified.**

- `OMA.A225552Work.onBoard_finite` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.onBoard_finite (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.Finite
```

- `OMA.A225552Work.least_lengths_subsingleton` · line 13 · verified · axioms `propext`

```lean
OMA.A225552Work.least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
  {k | IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k}.Subsingleton
```

- `OMA.A225552Work.lengths_finite` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_finite (n : ℕ) : (OMA.A225552Work.lengths n).Finite
```

- `OMA.A225552Work.lengths_bddAbove` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_bddAbove (n : ℕ) : BddAbove (OMA.A225552Work.lengths n)
```

- `OMA.A225552Work.least_length_le_a` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k) : k ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained {n : ℕ} (h : (OMA.A225552Work.lengths n).Nonempty) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.reach_aligned` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (h : OMA.S_oeis_a225552.Reach blk q s) :
  q.1 = s.1 ∨ q.2 = s.2
```

- `OMA.A225552Work.mate_one_start` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_start {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Start n (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_win` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_win {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Win n 1 (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_least` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_least {n : ℕ} (hn : 3 ≤ n) : IsLeast {j | OMA.S_oeis_a225552.Win n j (1, 2) (2, 1) (0, 0)} 1
```

- `OMA.A225552Work.one_le_a` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained_of_three_le` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.kAdj_symm` · line 112 · verified · axioms `propext`

```lean
OMA.A225552Work.kAdj_symm {u v : ℤ × ℤ} (h : OMA.S_oeis_a225552.KAdj u v) : OMA.S_oeis_a225552.KAdj v u
```

- `OMA.A225552Work.start_after_moves` · line 116 · verified · axioms `propext`

```lean
OMA.A225552Work.start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk wk' q') (hb : OMA.S_oeis_a225552.BMove n wk' q' bk b) (hc : b ≠ q') :
  OMA.S_oeis_a225552.Start n wk' q' b
```

- `OMA.A225552Work.win_succ` · line 135 · verified · axioms `propext`

```lean
OMA.A225552Work.win_succ {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  OMA.S_oeis_a225552.Win n (k + 1) wk q bk
```

- `OMA.A225552Work.win_of_le` · line 145 · verified · axioms `propext`

```lean
OMA.A225552Work.win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ} (hij : i ≤ j) (h : OMA.S_oeis_a225552.Win n i wk q bk) :
  OMA.S_oeis_a225552.Win n j wk q bk
```

- `OMA.A225552Work.least_of_win_not_prev` · line 151 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n (k + 1) wk q bk)
  (hprev : ¬OMA.S_oeis_a225552.Win n k wk q bk) : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 1)
```

- `OMA.A225552Work.previous_length` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.previous_length {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 2)) :
  ∃ w r b, OMA.S_oeis_a225552.Start n w r b ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j w r b} (k + 1)
```

- `OMA.A225552Work.lengths_no_gaps` · line 178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_no_gaps {n k j : ℕ} (hk : k ∈ OMA.A225552Work.lengths n) (hj : 1 ≤ j) (hjk : j ≤ k) :
  j ∈ OMA.A225552Work.lengths n
```

- `OMA.A225552Work.lengths_eq_interval` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
  OMA.A225552Work.lengths n = Set.Icc 1 (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.boardTriples_finite` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_finite (n : ℕ) : (OMA.A225552Work.boardTriples n).Finite
```

- `OMA.A225552Work.lengths_subset_depth_image` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_subset_depth_image (n : ℕ) :
  OMA.A225552Work.lengths n ⊆ OMA.A225552Work.depth n '' OMA.A225552Work.boardTriples n
```

- `OMA.A225552Work.board_ncard` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.board_ncard (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.ncard = n ^ 2
```

- `OMA.A225552Work.boardTriples_ncard` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_ncard (n : ℕ) : (OMA.A225552Work.boardTriples n).ncard = n ^ 6
```

- `OMA.A225552Work.a_le_board_count` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_board_count {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.a n ≤ n ^ 6
```

- `OMA.A225552Work.ray_right_iff` · line 250 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 + ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 + ↑j, q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_left_iff` · line 271 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 - ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 - ↑j, q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_up_iff` · line 292 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 + ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 + ↑j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.ray_down_iff` · line 313 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 - ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 - ↑j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.reach_coordinates` · line 334 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)) ∨
      (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)) ∨
        (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)) ∨
          s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.clear_horizontal_iff` · line 345 · verified · axioms none

```lean
OMA.A225552Work.clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
  (∀ (x : ℤ), lo < x → x < hi → (x, y) ≠ w) ↔ ¬(lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `OMA.A225552Work.clear_vertical_iff` · line 355 · verified · axioms none

```lean
OMA.A225552Work.clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
  (∀ (y : ℤ), lo < y → y < hi → (x, y) ≠ w) ↔ ¬(lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `OMA.A225552Work.attacked_coordinates` · line 365 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.attacked_coordinates (w q b : ℤ × ℤ) :
  OMA.S_oeis_a225552.Attacked w q b ↔
    q.1 < b.1 ∧ q.2 = b.2 ∧ ¬(q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2) ∨
      b.1 < q.1 ∧ q.2 = b.2 ∧ ¬(b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2) ∨
        q.2 < b.2 ∧ q.1 = b.1 ∧ ¬(q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1) ∨
          b.2 < q.2 ∧ q.1 = b.1 ∧ ¬(b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1)
```

- `OMA.A225552Work.reach_or_iff` · line 393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach (fun t => p₁ t ∨ p₂ t) q s ↔
    OMA.S_oeis_a225552.Reach p₁ q s ∧ OMA.S_oeis_a225552.Reach p₂ q s
```

- `OMA.A225552Work.wmove_decomposed` · line 408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
  OMA.S_oeis_a225552.WMove n w q b w' q' ↔
    q' = q ∧
        OMA.S_oeis_a225552.OnBoard n w' ∧
          OMA.S_oeis_a225552.KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬OMA.S_oeis_a225552.KAdj w' b ∨
      w' = w ∧
        OMA.S_oeis_a225552.OnBoard n q' ∧
          q' ≠ w ∧ q' ≠ b ∧ OMA.S_oeis_a225552.Attacked w q q' ∧ OMA.S_oeis_a225552.Attacked b q q'
```

- `OMA.A225552Work.mate_requires_close` · line 425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_requires_close {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n) (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (ha : OMA.S_oeis_a225552.Attacked w q bk) (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w q bk b) :
  |w.1 - bk.1| ≤ 2 ∧ |w.2 - bk.2| ≤ 2
```

- `OMA.A225552Work.wmove_king_distance` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_king_distance {n : ℕ} {wk q bk w r : ℤ × ℤ} (h : OMA.S_oeis_a225552.WMove n wk q bk w r) :
  |wk.1 - w.1| ≤ 1 ∧ |wk.2 - w.2| ≤ 1
```

- `OMA.A225552Work.win_requires_king_distance` · line 482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_requires_king_distance {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
  (hboard : OMA.S_oeis_a225552.OnBoard n bk) (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  |wk.1 - bk.1| ≤ 2 * ↑k + 1 ∧ |wk.2 - bk.2| ≤ 2 * ↑k + 1
```

- `OMA.A225552Work.strip_black` · line 507 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_black {n : ℕ} {y z x t : ℤ} {b : ℤ × ℤ} (hx : 0 ≤ x ∧ x ≤ 1) (ht : t ≤ y - 2) (hz : y - 1 ≤ z)
  (h : OMA.S_oeis_a225552.BMove n (1, y) (2, z) (x, t) b) : 0 ≤ b.1 ∧ b.1 ≤ 1 ∧ b.2 ≤ y - 2 ∧ b ≠ (2, z)
```

- `OMA.A225552Work.strip_checked_black` · line 516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_checked_black {n : ℕ} {y : ℤ} {b : ℤ × ℤ}
  (h : OMA.S_oeis_a225552.BMove n (1, y) (2, y - 2) (0, y - 2) b) : 0 ≤ b.1 ∧ b.1 ≤ 1 ∧ b.2 ≤ y - 3 ∧ b ≠ (2, y - 2)
```

- `OMA.A225552Work.strip_king_move` · line 524 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_king_move {n : ℕ} {y z x t : ℤ} (hn : 3 ≤ n) (hy : 3 ≤ y ∧ y < ↑n) (hx : 0 ≤ x ∧ x ≤ 1)
  (ht : t ≤ y - 3) : OMA.S_oeis_a225552.WMove n (1, y) (2, z) (x, t) (1, y - 1) (2, z)
```

- `OMA.A225552Work.strip_rook_move` · line 532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_rook_move {n : ℕ} {y z z' x t : ℤ} (hx : 0 ≤ x ∧ x ≤ 1) (hz' : 0 ≤ z' ∧ z' < ↑n) (hn : 3 ≤ n)
  (hne : z' ≠ z) : OMA.S_oeis_a225552.WMove n (1, y) (2, z) (x, t) (1, y) (2, z')
```

- `OMA.A225552Work.strip_has_reply` · line 541 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_has_reply {n : ℕ} {y z x t : ℤ} (hn : 3 ≤ n) (hy : 2 ≤ y) (hx : 0 ≤ x ∧ x ≤ 1)
  (ht : 0 ≤ t ∧ t ≤ y - 2 ∧ t < ↑n) (hz : y - 1 ≤ z) : ∃ b, OMA.S_oeis_a225552.BMove n (1, y) (2, z) (x, t) b
```

- `OMA.A225552Work.strip_win` · line 551 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_win (n Y : ℕ) (hn : 3 ≤ n) (hy : 2 ≤ Y ∧ Y < n) (z x t : ℤ) (hz : ↑Y - 1 ≤ z ∧ z < ↑n)
  (hx : 0 ≤ x ∧ x ≤ 1) (ht : 0 ≤ t ∧ t ≤ ↑Y - 2) : OMA.S_oeis_a225552.Win n (3 * Y - 4) (1, ↑Y) (2, z) (x, t)
```

- `OMA.A225552Work.bottom_reply` · line 622 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.bottom_reply {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n) (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (hb : bk.2 = 0 ∨ bk.2 = 1) (hw : 3 ≤ w.2) : ∃ b, OMA.S_oeis_a225552.BMove n w q bk b ∧ (b.2 = 0 ∨ b.2 = 1)
```

- `OMA.A225552Work.bottom_not_win` · line 641 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.bottom_not_win {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n) (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (hb : bk.2 = 0 ∨ bk.2 = 1) (hfar : ↑k + 3 ≤ wk.2) : ¬OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.linear_lower_bound` · line 659 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.linear_lower_bound {n : ℕ} (hn : 3 ≤ n) : n - 3 ≤ OMA.S_oeis_a225552.a n
```

### [`strip-test.lean`](lean/strip-test.lean)

**verified.**

- `OMA.A225552Work.onBoard_finite` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.onBoard_finite (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.Finite
```

- `OMA.A225552Work.least_lengths_subsingleton` · line 13 · verified · axioms `propext`

```lean
OMA.A225552Work.least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
  {k | IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k}.Subsingleton
```

- `OMA.A225552Work.lengths_finite` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_finite (n : ℕ) : (OMA.A225552Work.lengths n).Finite
```

- `OMA.A225552Work.lengths_bddAbove` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_bddAbove (n : ℕ) : BddAbove (OMA.A225552Work.lengths n)
```

- `OMA.A225552Work.least_length_le_a` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k) : k ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained {n : ℕ} (h : (OMA.A225552Work.lengths n).Nonempty) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.reach_aligned` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (h : OMA.S_oeis_a225552.Reach blk q s) :
  q.1 = s.1 ∨ q.2 = s.2
```

- `OMA.A225552Work.mate_one_start` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_start {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Start n (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_win` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_win {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Win n 1 (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_least` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_least {n : ℕ} (hn : 3 ≤ n) : IsLeast {j | OMA.S_oeis_a225552.Win n j (1, 2) (2, 1) (0, 0)} 1
```

- `OMA.A225552Work.one_le_a` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained_of_three_le` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.kAdj_symm` · line 112 · verified · axioms `propext`

```lean
OMA.A225552Work.kAdj_symm {u v : ℤ × ℤ} (h : OMA.S_oeis_a225552.KAdj u v) : OMA.S_oeis_a225552.KAdj v u
```

- `OMA.A225552Work.start_after_moves` · line 116 · verified · axioms `propext`

```lean
OMA.A225552Work.start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk wk' q') (hb : OMA.S_oeis_a225552.BMove n wk' q' bk b) (hc : b ≠ q') :
  OMA.S_oeis_a225552.Start n wk' q' b
```

- `OMA.A225552Work.win_succ` · line 135 · verified · axioms `propext`

```lean
OMA.A225552Work.win_succ {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  OMA.S_oeis_a225552.Win n (k + 1) wk q bk
```

- `OMA.A225552Work.win_of_le` · line 145 · verified · axioms `propext`

```lean
OMA.A225552Work.win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ} (hij : i ≤ j) (h : OMA.S_oeis_a225552.Win n i wk q bk) :
  OMA.S_oeis_a225552.Win n j wk q bk
```

- `OMA.A225552Work.least_of_win_not_prev` · line 151 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n (k + 1) wk q bk)
  (hprev : ¬OMA.S_oeis_a225552.Win n k wk q bk) : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 1)
```

- `OMA.A225552Work.previous_length` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.previous_length {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 2)) :
  ∃ w r b, OMA.S_oeis_a225552.Start n w r b ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j w r b} (k + 1)
```

- `OMA.A225552Work.lengths_no_gaps` · line 178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_no_gaps {n k j : ℕ} (hk : k ∈ OMA.A225552Work.lengths n) (hj : 1 ≤ j) (hjk : j ≤ k) :
  j ∈ OMA.A225552Work.lengths n
```

- `OMA.A225552Work.lengths_eq_interval` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
  OMA.A225552Work.lengths n = Set.Icc 1 (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.boardTriples_finite` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_finite (n : ℕ) : (OMA.A225552Work.boardTriples n).Finite
```

- `OMA.A225552Work.lengths_subset_depth_image` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_subset_depth_image (n : ℕ) :
  OMA.A225552Work.lengths n ⊆ OMA.A225552Work.depth n '' OMA.A225552Work.boardTriples n
```

- `OMA.A225552Work.board_ncard` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.board_ncard (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.ncard = n ^ 2
```

- `OMA.A225552Work.boardTriples_ncard` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_ncard (n : ℕ) : (OMA.A225552Work.boardTriples n).ncard = n ^ 6
```

- `OMA.A225552Work.a_le_board_count` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_board_count {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.a n ≤ n ^ 6
```

- `OMA.A225552Work.ray_right_iff` · line 250 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 + ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 + ↑j, q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_left_iff` · line 271 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 - ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 - ↑j, q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_up_iff` · line 292 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 + ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 + ↑j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.ray_down_iff` · line 313 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 - ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 - ↑j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.reach_coordinates` · line 334 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)) ∨
      (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)) ∨
        (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)) ∨
          s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.clear_horizontal_iff` · line 345 · verified · axioms none

```lean
OMA.A225552Work.clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
  (∀ (x : ℤ), lo < x → x < hi → (x, y) ≠ w) ↔ ¬(lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `OMA.A225552Work.clear_vertical_iff` · line 355 · verified · axioms none

```lean
OMA.A225552Work.clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
  (∀ (y : ℤ), lo < y → y < hi → (x, y) ≠ w) ↔ ¬(lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `OMA.A225552Work.attacked_coordinates` · line 365 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.attacked_coordinates (w q b : ℤ × ℤ) :
  OMA.S_oeis_a225552.Attacked w q b ↔
    q.1 < b.1 ∧ q.2 = b.2 ∧ ¬(q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2) ∨
      b.1 < q.1 ∧ q.2 = b.2 ∧ ¬(b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2) ∨
        q.2 < b.2 ∧ q.1 = b.1 ∧ ¬(q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1) ∨
          b.2 < q.2 ∧ q.1 = b.1 ∧ ¬(b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1)
```

- `OMA.A225552Work.reach_or_iff` · line 393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach (fun t => p₁ t ∨ p₂ t) q s ↔
    OMA.S_oeis_a225552.Reach p₁ q s ∧ OMA.S_oeis_a225552.Reach p₂ q s
```

- `OMA.A225552Work.wmove_decomposed` · line 408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
  OMA.S_oeis_a225552.WMove n w q b w' q' ↔
    q' = q ∧
        OMA.S_oeis_a225552.OnBoard n w' ∧
          OMA.S_oeis_a225552.KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬OMA.S_oeis_a225552.KAdj w' b ∨
      w' = w ∧
        OMA.S_oeis_a225552.OnBoard n q' ∧
          q' ≠ w ∧ q' ≠ b ∧ OMA.S_oeis_a225552.Attacked w q q' ∧ OMA.S_oeis_a225552.Attacked b q q'
```

- `OMA.A225552Work.strip_black` · line 425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_black {n : ℕ} {y z x t : ℤ} {b : ℤ × ℤ} (hx : 0 ≤ x ∧ x ≤ 1) (ht : t ≤ y - 2) (hz : y - 1 ≤ z)
  (h : OMA.S_oeis_a225552.BMove n (1, y) (2, z) (x, t) b) : 0 ≤ b.1 ∧ b.1 ≤ 1 ∧ b.2 ≤ y - 2 ∧ b ≠ (2, z)
```

- `OMA.A225552Work.strip_checked_black` · line 434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_checked_black {n : ℕ} {y : ℤ} {b : ℤ × ℤ}
  (h : OMA.S_oeis_a225552.BMove n (1, y) (2, y - 2) (0, y - 2) b) : 0 ≤ b.1 ∧ b.1 ≤ 1 ∧ b.2 ≤ y - 3 ∧ b ≠ (2, y - 2)
```

- `OMA.A225552Work.strip_king_move` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_king_move {n : ℕ} {y z x t : ℤ} (hn : 3 ≤ n) (hy : 3 ≤ y ∧ y < ↑n) (hx : 0 ≤ x ∧ x ≤ 1)
  (ht : t ≤ y - 3) : OMA.S_oeis_a225552.WMove n (1, y) (2, z) (x, t) (1, y - 1) (2, z)
```

- `OMA.A225552Work.strip_rook_move` · line 450 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_rook_move {n : ℕ} {y z z' x t : ℤ} (hx : 0 ≤ x ∧ x ≤ 1) (hz' : 0 ≤ z' ∧ z' < ↑n) (hn : 3 ≤ n)
  (hne : z' ≠ z) : OMA.S_oeis_a225552.WMove n (1, y) (2, z) (x, t) (1, y) (2, z')
```

- `OMA.A225552Work.strip_has_reply` · line 459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_has_reply {n : ℕ} {y z x t : ℤ} (hn : 3 ≤ n) (hy : 2 ≤ y) (hx : 0 ≤ x ∧ x ≤ 1)
  (ht : 0 ≤ t ∧ t ≤ y - 2 ∧ t < ↑n) (hz : y - 1 ≤ z) : ∃ b, OMA.S_oeis_a225552.BMove n (1, y) (2, z) (x, t) b
```

- `OMA.A225552Work.strip_win` · line 469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.strip_win (n Y : ℕ) (hn : 3 ≤ n) (hy : 2 ≤ Y ∧ Y < n) (z x t : ℤ) (hz : ↑Y - 1 ≤ z ∧ z < ↑n)
  (hx : 0 ≤ x ∧ x ≤ 1) (ht : 0 ≤ t ∧ t ≤ ↑Y - 2) : OMA.S_oeis_a225552.Win n (3 * Y - 4) (1, ↑Y) (2, z) (x, t)
```

### [`strip.lean`](lean/unverified/strip.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a225552`

- `strip_black` · line 4 · unverified · axioms unavailable

```lean
lemma strip_black {n : ℕ} {y z x t : ℤ} {b : ℤ × ℤ}
    (hx : 0 ≤ x ∧ x ≤ 1) (ht : t ≤ y-2) (hz : y-1 ≤ z)
    (h : BMove n (1,y) (2,z) (x,t) b) :
    0 ≤ b.1 ∧ b.1 ≤ 1 ∧ b.2 ≤ y-2 ∧ b ≠ (2,z)
```

- `strip_checked_black` · line 13 · unverified · axioms unavailable

```lean
lemma strip_checked_black {n : ℕ} {y : ℤ} {b : ℤ × ℤ}
    (h : BMove n (1,y) (2,y-2) (0,y-2) b) :
    0 ≤ b.1 ∧ b.1 ≤ 1 ∧ b.2 ≤ y-3 ∧ b ≠ (2,y-2)
```

- `strip_king_move` · line 21 · unverified · axioms unavailable

```lean
lemma strip_king_move {n : ℕ} {y z x t : ℤ}
    (hn : 3 ≤ n) (hy : 3 ≤ y ∧ y < n)
    (hx : 0 ≤ x ∧ x ≤ 1) (ht : t ≤ y-3) :
    WMove n (1,y) (2,z) (x,t) (1,y-1) (2,z)
```

- `strip_rook_move` · line 29 · unverified · axioms unavailable

```lean
lemma strip_rook_move {n : ℕ} {y z z' x t : ℤ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hz' : 0 ≤ z' ∧ z' < n) (hn : 3 ≤ n)
    (hne : z' ≠ z) :
    WMove n (1,y) (2,z) (x,t) (1,y) (2,z')
```

- `strip_has_reply` · line 38 · unverified · axioms unavailable

```lean
lemma strip_has_reply {n : ℕ} {y z x t : ℤ}
    (hn : 3 ≤ n) (hy : 2 ≤ y) (hx : 0 ≤ x ∧ x ≤ 1)
    (ht : 0 ≤ t ∧ t ≤ y-2 ∧ t < n) (hz : y-1 ≤ z) :
    ∃ b, BMove n (1,y) (2,z) (x,t) b
```

- `strip_win` · line 48 · unverified · axioms unavailable

```lean
lemma strip_win (n Y : ℕ) (hn : 3 ≤ n) (hy : 2 ≤ Y ∧ Y < n)
    (z x t : ℤ) (hz : (Y:ℤ)-1 ≤ z ∧ z < n)
    (hx : 0 ≤ x ∧ x ≤ 1) (ht : 0 ≤ t ∧ t ≤ (Y:ℤ)-2) :
    Win n (3*Y-4) (1,Y) (2,z) (x,t)
```

### [`strip_defence.lean`](lean/unverified/strip_defence.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a225552`

- `bottom_reply` · line 4 · unverified · axioms unavailable

```lean
lemma bottom_reply {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hboard : OnBoard n bk) (hb : bk.2 = 0 ∨ bk.2 = 1) (hw : 3 ≤ w.2) :
    ∃ b, BMove n w q bk b ∧ (b.2 = 0 ∨ b.2 = 1)
```

- `bottom_not_win` · line 23 · unverified · axioms unavailable

```lean
lemma bottom_not_win {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hboard : OnBoard n bk) (hb : bk.2 = 0 ∨ bk.2 = 1)
    (hfar : (k:ℤ)+3 ≤ wk.2) : ¬ Win n k wk q bk
```

- `linear_lower_bound` · line 41 · unverified · axioms unavailable

```lean
lemma linear_lower_bound {n : ℕ} (hn : 3 ≤ n) : n-3 ≤ a n
```

### [`symmetry.lean`](lean/unverified/symmetry.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a225552`

- `apply_twice` · line 15 · unverified · axioms unavailable

```lean
lemma apply_twice (s : ℤ × ℤ) : f (f s) = s
```

- `wmove` · line 17 · unverified · axioms unavailable

```lean
lemma wmove (wk q bk w r : ℤ × ℤ) :
    WMove n (f wk) (f q) (f bk) (f w) (f r) ↔ WMove n wk q bk w r
```

- `bmove` · line 21 · unverified · axioms unavailable

```lean
lemma bmove (w q bk b : ℤ × ℤ) :
    BMove n (f w) (f q) (f bk) (f b) ↔ BMove n w q bk b
```

- `start` · line 25 · unverified · axioms unavailable

```lean
lemma start (w q b : ℤ × ℤ) :
    Start n (f w) (f q) (f b) ↔ Start n w q b
```

- `win_forward` · line 29 · unverified · axioms unavailable

```lean
lemma win_forward {k : ℕ} {wk q bk : ℤ × ℤ}
    (hw : Win n k wk q bk) : Win n k (f wk) (f q) (f bk)
```

- `win` · line 50 · unverified · axioms unavailable

```lean
lemma win (k : ℕ) (wk q bk : ℤ × ℤ) :
    Win n k (f wk) (f q) (f bk) ↔ Win n k wk q bk
```

- `swapInvolution` · line 59 · unverified · axioms unavailable

```lean
theorem swapInvolution (n : ℕ) : SquareInvolution n Prod.swap
```

- `reflectXInvolution` · line 71 · unverified · axioms unavailable

```lean
theorem reflectXInvolution (n : ℕ) : SquareInvolution n (reflectX n)
```

- `win_swap` · line 86 · unverified · axioms unavailable

```lean
lemma win_swap (n k : ℕ) (wk q bk : ℤ × ℤ) :
    Win n k wk.swap q.swap bk.swap ↔ Win n k wk q bk
```

- `win_reflectX` · line 90 · unverified · axioms unavailable

```lean
lemma win_reflectX (n k : ℕ) (wk q bk : ℤ × ℤ) :
    Win n k (reflectX n wk) (reflectX n q) (reflectX n bk) ↔ Win n k wk q bk
```

### [`tile-fast-test.lean`](lean/unverified/tile-fast-test.lean)

**unverified — fails.**

First error

> omega could not prove the goal:
> a possible counterexample may satisfy the constraints
>   g ≥ 0
>   g - i ≤ 1
>   e ≥ 0
>   -1 ≤ d - f ≤ 1
>   c ≥ 0
>   b ≥ 0
>   b - c + i ≤ -2
>   b - c + h ≤ -2
>   b - e ≤ 0
>   b - h ≤ 0
>   b - i ≤ 0
>   b + d - e - h ≥ 4
> where
>  b := ↑m
>  c := ↑n
>  d := wk.2
>  e := ↑k
>  f := w.2
>  g := ↑?m.163
>  h := bk.2
>  i := bk.1

- `onBoard_finite` · line 8 · unverified · axioms unavailable

```lean
lemma onBoard_finite (n : ℕ) : {s | OnBoard n s}.Finite
```

- `least_lengths_subsingleton` · line 13 · unverified · axioms unavailable

```lean
lemma least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
    {k | IsLeast {j | Win n j wk q bk} k}.Subsingleton
```

- `lengths_finite` · line 18 · unverified · axioms unavailable

```lean
lemma lengths_finite (n : ℕ) : (lengths n).Finite
```

- `lengths_bddAbove` · line 28 · unverified · axioms unavailable

```lean
lemma lengths_bddAbove (n : ℕ) : BddAbove (lengths n)
```

- `least_length_le_a` · line 31 · unverified · axioms unavailable

```lean
lemma least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk) (hk : IsLeast {j | Win n j wk q bk} k) :
    k ≤ a n
```

- `a_attained` · line 36 · unverified · axioms unavailable

```lean
lemma a_attained {n : ℕ} (h : (lengths n).Nonempty) :
    ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} (a n)
```

- `reach_aligned` · line 41 · unverified · axioms unavailable

```lean
lemma reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ}
    (h : Reach blk q s) : q.1 = s.1 ∨ q.2 = s.2
```

- `mate_one_start` · line 47 · unverified · axioms unavailable

```lean
lemma mate_one_start {n : ℕ} (hn : 3 ≤ n) :
    Start n (1,2) (2,1) (0,0)
```

- `mate_one_win` · line 57 · unverified · axioms unavailable

```lean
lemma mate_one_win {n : ℕ} (hn : 3 ≤ n) :
    Win n 1 (1,2) (2,1) (0,0)
```

- `mate_one_least` · line 95 · unverified · axioms unavailable

```lean
lemma mate_one_least {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {j | Win n j (1,2) (2,1) (0,0)} 1
```

- `one_le_a` · line 103 · unverified · axioms unavailable

```lean
lemma one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ a n
```

- `a_attained_of_three_le` · line 106 · unverified · axioms unavailable

```lean
lemma a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} (a n)
```

- `kAdj_symm` · line 112 · unverified · axioms unavailable

```lean
lemma kAdj_symm {u v : ℤ × ℤ} (h : KAdj u v) : KAdj v u
```

- `start_after_moves` · line 116 · unverified · axioms unavailable

```lean
lemma start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : WMove n wk q bk wk' q')
    (hb : BMove n wk' q' bk b) (hc : b ≠ q') : Start n wk' q' b
```

- `win_succ` · line 135 · unverified · axioms unavailable

```lean
lemma win_succ {n k : ℕ} {wk q bk : ℤ × ℤ}
    (h : Win n k wk q bk) : Win n (k+1) wk q bk
```

- `win_of_le` · line 145 · unverified · axioms unavailable

```lean
lemma win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ}
    (hij : i ≤ j) (h : Win n i wk q bk) : Win n j wk q bk
```

- `least_of_win_not_prev` · line 151 · unverified · axioms unavailable

```lean
lemma least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ}
    (h : Win n (k+1) wk q bk) (hprev : ¬ Win n k wk q bk) :
    IsLeast {j | Win n j wk q bk} (k+1)
```

- `previous_length` · line 159 · unverified · axioms unavailable

```lean
lemma previous_length {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk)
    (hk : IsLeast {j | Win n j wk q bk} (k+2)) :
    ∃ w r b, Start n w r b ∧ IsLeast {j | Win n j w r b} (k+1)
```

- `lengths_no_gaps` · line 178 · unverified · axioms unavailable

```lean
lemma lengths_no_gaps {n k j : ℕ} (hk : k ∈ lengths n)
    (hj : 1 ≤ j) (hjk : j ≤ k) : j ∈ lengths n
```

- `lengths_eq_interval` · line 191 · unverified · axioms unavailable

```lean
lemma lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
    lengths n = Set.Icc 1 (a n)
```

- `boardTriples_finite` · line 209 · unverified · axioms unavailable

```lean
lemma boardTriples_finite (n : ℕ) : (boardTriples n).Finite
```

- `lengths_subset_depth_image` · line 212 · unverified · axioms unavailable

```lean
lemma lengths_subset_depth_image (n : ℕ) :
    lengths n ⊆ depth n '' boardTriples n
```

- `board_ncard` · line 217 · unverified · axioms unavailable

```lean
lemma board_ncard (n : ℕ) : {s | OnBoard n s}.ncard = n^2
```

- `boardTriples_ncard` · line 229 · unverified · axioms unavailable

```lean
lemma boardTriples_ncard (n : ℕ) : (boardTriples n).ncard = n^6
```

- `a_le_board_count` · line 233 · unverified · axioms unavailable

```lean
lemma a_le_board_count {n : ℕ} (hn : 3 ≤ n) : a n ≤ n^6
```

- `ray_right_iff` · line 249 · unverified · axioms unavailable

```lean
lemma ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1 + k, q.2) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1+j,q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧
      ∀ x : ℤ, q.1 < x → x < s.1 → ¬ blk (x,q.2)
```

- `ray_left_iff` · line 270 · unverified · axioms unavailable

```lean
lemma ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1 - k, q.2) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1-j,q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧
      ∀ x : ℤ, s.1 < x → x < q.1 → ¬ blk (x,q.2)
```

- `ray_up_iff` · line 291 · unverified · axioms unavailable

```lean
lemma ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1, q.2 + k) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1,q.2+j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧
      ∀ y : ℤ, q.2 < y → y < s.2 → ¬ blk (q.1,y)
```

- `ray_down_iff` · line 312 · unverified · axioms unavailable

```lean
lemma ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1, q.2 - k) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1,q.2-j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧
      ∀ y : ℤ, s.2 < y → y < q.2 → ¬ blk (q.1,y)
```

- `reach_coordinates` · line 333 · unverified · axioms unavailable

```lean
lemma reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ x : ℤ, q.1 < x → x < s.1 → ¬ blk (x,q.2)) ∨
    (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ x : ℤ, s.1 < x → x < q.1 → ¬ blk (x,q.2)) ∨
    (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ y : ℤ, q.2 < y → y < s.2 → ¬ blk (q.1,y)) ∨
    (s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ y : ℤ, s.2 < y → y < q.2 → ¬ blk (q.1,y))
```

- `clear_horizontal_iff` · line 344 · unverified · axioms unavailable

```lean
lemma clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
    (∀ x : ℤ, lo < x → x < hi → (x,y) ≠ w) ↔
      ¬ (lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `clear_vertical_iff` · line 354 · unverified · axioms unavailable

```lean
lemma clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
    (∀ y : ℤ, lo < y → y < hi → (x,y) ≠ w) ↔
      ¬ (lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `attacked_coordinates` · line 364 · unverified · axioms unavailable

```lean
lemma attacked_coordinates (w q b : ℤ × ℤ) :
    Attacked w q b ↔
    (q.1 < b.1 ∧ q.2 = b.2 ∧ ¬ (q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2)) ∨
    (b.1 < q.1 ∧ q.2 = b.2 ∧ ¬ (b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2)) ∨
    (q.2 < b.2 ∧ q.1 = b.1 ∧ ¬ (q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1)) ∨
    (b.2 < q.2 ∧ q.1 = b.1 ∧ ¬ (b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1))
```

- `reach_or_iff` · line 392 · unverified · axioms unavailable

```lean
lemma reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    Reach (fun t => p₁ t ∨ p₂ t) q s ↔ Reach p₁ q s ∧ Reach p₂ q s
```

- `wmove_decomposed` · line 407 · unverified · axioms unavailable

```lean
lemma wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
    WMove n w q b w' q' ↔
    ((q' = q ∧ OnBoard n w' ∧ KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬ KAdj w' b) ∨
      (w' = w ∧ OnBoard n q' ∧ q' ≠ w ∧ q' ≠ b ∧
        Attacked w q q' ∧ Attacked b q q'))
```

- `mate_requires_close` · line 423 · unverified · axioms unavailable

```lean
lemma mate_requires_close {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hboard : OnBoard n bk) (ha : Attacked w q bk)
    (hno : ¬ ∃ b, BMove n w q bk b) :
    |w.1-bk.1| ≤ 2 ∧ |w.2-bk.2| ≤ 2
```

- `wmove_king_distance` · line 473 · unverified · axioms unavailable

```lean
lemma wmove_king_distance {n : ℕ} {wk q bk w r : ℤ × ℤ}
    (h : WMove n wk q bk w r) : |wk.1-w.1| ≤ 1 ∧ |wk.2-w.2| ≤ 1
```

- `win_requires_king_distance` · line 480 · unverified · axioms unavailable

```lean
lemma win_requires_king_distance {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hn : 2 ≤ n) (hboard : OnBoard n bk) (h : Win n k wk q bk) :
    |wk.1-bk.1| ≤ 2*(k : ℤ)+1 ∧ |wk.2-bk.2| ≤ 2*(k : ℤ)+1
```

- `mate_requires_edge` · line 504 · unverified · axioms unavailable

```lean
lemma mate_requires_edge {n : ℕ} {w q bk : ℤ × ℤ}
    (hboard : OnBoard n bk) (hsep : ¬ (|w.1-bk.1| ≤ 1 ∧ |w.2-bk.2| ≤ 1))
    (ha : Attacked w q bk) (hno : ¬ ∃ b, BMove n w q bk b) :
    bk.1 = 0 ∨ bk.1 = n-1 ∨ bk.2 = 0 ∨ bk.2 = n-1
```

- `wmove_kings_separated` · line 545 · unverified · axioms unavailable

```lean
lemma wmove_kings_separated {n : ℕ} {wk q bk w r : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : WMove n wk q bk w r) :
    ¬ (|w.1-bk.1| ≤ 1 ∧ |w.2-bk.2| ≤ 1)
```

- `interior_not_win` · line 553 · unverified · axioms unavailable

```lean
lemma interior_not_win {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk)
    (hinterior : (k : ℤ) ≤ bk.1 ∧ bk.1 < n-k ∧
      (k : ℤ) ≤ bk.2 ∧ bk.2 < n-k) : ¬ Win n k wk q bk
```

- `tile_reply` · line 580 · unverified · axioms unavailable

```lean
lemma tile_reply {n : ℕ} {w q bk : ℤ × ℤ} {x y : ℤ}
    (htile : 0 ≤ x ∧ x+1 < n ∧ 0 ≤ y ∧ y+1 < n)
    (hb : (bk.1 = x ∨ bk.1 = x+1) ∧ (bk.2 = y ∨ bk.2 = y+1))
    (hw : y+3 ≤ w.2) :
    ∃ b, BMove n w q bk b ∧
      (b.1 = x ∨ b.1 = x+1) ∧ (b.2 = y ∨ b.2 = y+1)
```

- `tile_not_win` · line 597 · unverified · axioms unavailable

```lean
lemma tile_not_win {n k m : ℕ} {wk q bk : ℤ × ℤ} {x y : ℤ}
    (htile : (m:ℤ) ≤ x ∧ x+1 < n-m ∧ (m:ℤ) ≤ y ∧ y+1 < n-m)
    (hs : Start n wk q bk)
    (hb : (bk.1 = x ∨ bk.1 = x+1) ∧ (bk.2 = y ∨ bk.2 = y+1))
    (hfar : y+(k:ℤ)-m+3 ≤ wk.2) : ¬ Win n k wk q bk
```

### [`tile-fast-test2.lean`](lean/unverified/tile-fast-test2.lean)

**unverified — fails.**

First error

> omega could not prove the goal:
> a possible counterexample may satisfy the constraints
>   g ≥ 0
>   g - i ≤ 1
>   e ≥ 0
>   -1 ≤ d - f ≤ 1
>   c ≥ 0
>   b ≥ 0
>   b - c + i ≤ -2
>   b - c + h ≤ -2
>   b - e ≤ 0
>   b - h ≤ 0
>   b - i ≤ 0
>   b + d - e - h ≥ 4
> where
>  b := ↑m
>  c := ↑n
>  d := wk.2
>  e := ↑k
>  f := w.2
>  g := ↑?m.163
>  h := bk.2
>  i := bk.1

- `onBoard_finite` · line 8 · unverified · axioms unavailable

```lean
lemma onBoard_finite (n : ℕ) : {s | OnBoard n s}.Finite
```

- `least_lengths_subsingleton` · line 13 · unverified · axioms unavailable

```lean
lemma least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
    {k | IsLeast {j | Win n j wk q bk} k}.Subsingleton
```

- `lengths_finite` · line 18 · unverified · axioms unavailable

```lean
lemma lengths_finite (n : ℕ) : (lengths n).Finite
```

- `lengths_bddAbove` · line 28 · unverified · axioms unavailable

```lean
lemma lengths_bddAbove (n : ℕ) : BddAbove (lengths n)
```

- `least_length_le_a` · line 31 · unverified · axioms unavailable

```lean
lemma least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk) (hk : IsLeast {j | Win n j wk q bk} k) :
    k ≤ a n
```

- `a_attained` · line 36 · unverified · axioms unavailable

```lean
lemma a_attained {n : ℕ} (h : (lengths n).Nonempty) :
    ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} (a n)
```

- `reach_aligned` · line 41 · unverified · axioms unavailable

```lean
lemma reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ}
    (h : Reach blk q s) : q.1 = s.1 ∨ q.2 = s.2
```

- `mate_one_start` · line 47 · unverified · axioms unavailable

```lean
lemma mate_one_start {n : ℕ} (hn : 3 ≤ n) :
    Start n (1,2) (2,1) (0,0)
```

- `mate_one_win` · line 57 · unverified · axioms unavailable

```lean
lemma mate_one_win {n : ℕ} (hn : 3 ≤ n) :
    Win n 1 (1,2) (2,1) (0,0)
```

- `mate_one_least` · line 95 · unverified · axioms unavailable

```lean
lemma mate_one_least {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {j | Win n j (1,2) (2,1) (0,0)} 1
```

- `one_le_a` · line 103 · unverified · axioms unavailable

```lean
lemma one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ a n
```

- `a_attained_of_three_le` · line 106 · unverified · axioms unavailable

```lean
lemma a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} (a n)
```

- `kAdj_symm` · line 112 · unverified · axioms unavailable

```lean
lemma kAdj_symm {u v : ℤ × ℤ} (h : KAdj u v) : KAdj v u
```

- `start_after_moves` · line 116 · unverified · axioms unavailable

```lean
lemma start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : WMove n wk q bk wk' q')
    (hb : BMove n wk' q' bk b) (hc : b ≠ q') : Start n wk' q' b
```

- `win_succ` · line 135 · unverified · axioms unavailable

```lean
lemma win_succ {n k : ℕ} {wk q bk : ℤ × ℤ}
    (h : Win n k wk q bk) : Win n (k+1) wk q bk
```

- `win_of_le` · line 145 · unverified · axioms unavailable

```lean
lemma win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ}
    (hij : i ≤ j) (h : Win n i wk q bk) : Win n j wk q bk
```

- `least_of_win_not_prev` · line 151 · unverified · axioms unavailable

```lean
lemma least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ}
    (h : Win n (k+1) wk q bk) (hprev : ¬ Win n k wk q bk) :
    IsLeast {j | Win n j wk q bk} (k+1)
```

- `previous_length` · line 159 · unverified · axioms unavailable

```lean
lemma previous_length {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk)
    (hk : IsLeast {j | Win n j wk q bk} (k+2)) :
    ∃ w r b, Start n w r b ∧ IsLeast {j | Win n j w r b} (k+1)
```

- `lengths_no_gaps` · line 178 · unverified · axioms unavailable

```lean
lemma lengths_no_gaps {n k j : ℕ} (hk : k ∈ lengths n)
    (hj : 1 ≤ j) (hjk : j ≤ k) : j ∈ lengths n
```

- `lengths_eq_interval` · line 191 · unverified · axioms unavailable

```lean
lemma lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
    lengths n = Set.Icc 1 (a n)
```

- `boardTriples_finite` · line 209 · unverified · axioms unavailable

```lean
lemma boardTriples_finite (n : ℕ) : (boardTriples n).Finite
```

- `lengths_subset_depth_image` · line 212 · unverified · axioms unavailable

```lean
lemma lengths_subset_depth_image (n : ℕ) :
    lengths n ⊆ depth n '' boardTriples n
```

- `board_ncard` · line 217 · unverified · axioms unavailable

```lean
lemma board_ncard (n : ℕ) : {s | OnBoard n s}.ncard = n^2
```

- `boardTriples_ncard` · line 229 · unverified · axioms unavailable

```lean
lemma boardTriples_ncard (n : ℕ) : (boardTriples n).ncard = n^6
```

- `a_le_board_count` · line 233 · unverified · axioms unavailable

```lean
lemma a_le_board_count {n : ℕ} (hn : 3 ≤ n) : a n ≤ n^6
```

- `ray_right_iff` · line 249 · unverified · axioms unavailable

```lean
lemma ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1 + k, q.2) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1+j,q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧
      ∀ x : ℤ, q.1 < x → x < s.1 → ¬ blk (x,q.2)
```

- `ray_left_iff` · line 270 · unverified · axioms unavailable

```lean
lemma ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1 - k, q.2) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1-j,q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧
      ∀ x : ℤ, s.1 < x → x < q.1 → ¬ blk (x,q.2)
```

- `ray_up_iff` · line 291 · unverified · axioms unavailable

```lean
lemma ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1, q.2 + k) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1,q.2+j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧
      ∀ y : ℤ, q.2 < y → y < s.2 → ¬ blk (q.1,y)
```

- `ray_down_iff` · line 312 · unverified · axioms unavailable

```lean
lemma ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1, q.2 - k) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1,q.2-j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧
      ∀ y : ℤ, s.2 < y → y < q.2 → ¬ blk (q.1,y)
```

- `reach_coordinates` · line 333 · unverified · axioms unavailable

```lean
lemma reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ x : ℤ, q.1 < x → x < s.1 → ¬ blk (x,q.2)) ∨
    (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ x : ℤ, s.1 < x → x < q.1 → ¬ blk (x,q.2)) ∨
    (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ y : ℤ, q.2 < y → y < s.2 → ¬ blk (q.1,y)) ∨
    (s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ y : ℤ, s.2 < y → y < q.2 → ¬ blk (q.1,y))
```

- `clear_horizontal_iff` · line 344 · unverified · axioms unavailable

```lean
lemma clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
    (∀ x : ℤ, lo < x → x < hi → (x,y) ≠ w) ↔
      ¬ (lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `clear_vertical_iff` · line 354 · unverified · axioms unavailable

```lean
lemma clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
    (∀ y : ℤ, lo < y → y < hi → (x,y) ≠ w) ↔
      ¬ (lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `attacked_coordinates` · line 364 · unverified · axioms unavailable

```lean
lemma attacked_coordinates (w q b : ℤ × ℤ) :
    Attacked w q b ↔
    (q.1 < b.1 ∧ q.2 = b.2 ∧ ¬ (q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2)) ∨
    (b.1 < q.1 ∧ q.2 = b.2 ∧ ¬ (b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2)) ∨
    (q.2 < b.2 ∧ q.1 = b.1 ∧ ¬ (q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1)) ∨
    (b.2 < q.2 ∧ q.1 = b.1 ∧ ¬ (b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1))
```

- `reach_or_iff` · line 392 · unverified · axioms unavailable

```lean
lemma reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    Reach (fun t => p₁ t ∨ p₂ t) q s ↔ Reach p₁ q s ∧ Reach p₂ q s
```

- `wmove_decomposed` · line 407 · unverified · axioms unavailable

```lean
lemma wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
    WMove n w q b w' q' ↔
    ((q' = q ∧ OnBoard n w' ∧ KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬ KAdj w' b) ∨
      (w' = w ∧ OnBoard n q' ∧ q' ≠ w ∧ q' ≠ b ∧
        Attacked w q q' ∧ Attacked b q q'))
```

- `mate_requires_close` · line 423 · unverified · axioms unavailable

```lean
lemma mate_requires_close {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hboard : OnBoard n bk) (ha : Attacked w q bk)
    (hno : ¬ ∃ b, BMove n w q bk b) :
    |w.1-bk.1| ≤ 2 ∧ |w.2-bk.2| ≤ 2
```

- `wmove_king_distance` · line 473 · unverified · axioms unavailable

```lean
lemma wmove_king_distance {n : ℕ} {wk q bk w r : ℤ × ℤ}
    (h : WMove n wk q bk w r) : |wk.1-w.1| ≤ 1 ∧ |wk.2-w.2| ≤ 1
```

- `win_requires_king_distance` · line 480 · unverified · axioms unavailable

```lean
lemma win_requires_king_distance {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hn : 2 ≤ n) (hboard : OnBoard n bk) (h : Win n k wk q bk) :
    |wk.1-bk.1| ≤ 2*(k : ℤ)+1 ∧ |wk.2-bk.2| ≤ 2*(k : ℤ)+1
```

- `mate_requires_edge` · line 504 · unverified · axioms unavailable

```lean
lemma mate_requires_edge {n : ℕ} {w q bk : ℤ × ℤ}
    (hboard : OnBoard n bk) (hsep : ¬ (|w.1-bk.1| ≤ 1 ∧ |w.2-bk.2| ≤ 1))
    (ha : Attacked w q bk) (hno : ¬ ∃ b, BMove n w q bk b) :
    bk.1 = 0 ∨ bk.1 = n-1 ∨ bk.2 = 0 ∨ bk.2 = n-1
```

- `wmove_kings_separated` · line 545 · unverified · axioms unavailable

```lean
lemma wmove_kings_separated {n : ℕ} {wk q bk w r : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : WMove n wk q bk w r) :
    ¬ (|w.1-bk.1| ≤ 1 ∧ |w.2-bk.2| ≤ 1)
```

- `interior_not_win` · line 553 · unverified · axioms unavailable

```lean
lemma interior_not_win {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk)
    (hinterior : (k : ℤ) ≤ bk.1 ∧ bk.1 < n-k ∧
      (k : ℤ) ≤ bk.2 ∧ bk.2 < n-k) : ¬ Win n k wk q bk
```

- `tile_reply` · line 580 · unverified · axioms unavailable

```lean
lemma tile_reply {n : ℕ} {w q bk : ℤ × ℤ} {x y : ℤ}
    (htile : 0 ≤ x ∧ x+1 < n ∧ 0 ≤ y ∧ y+1 < n)
    (hb : (bk.1 = x ∨ bk.1 = x+1) ∧ (bk.2 = y ∨ bk.2 = y+1))
    (hw : y+3 ≤ w.2) :
    ∃ b, BMove n w q bk b ∧
      (b.1 = x ∨ b.1 = x+1) ∧ (b.2 = y ∨ b.2 = y+1)
```

- `tile_not_win` · line 621 · unverified · axioms unavailable

```lean
lemma tile_not_win {n k m : ℕ} {wk q bk : ℤ × ℤ} {x y : ℤ}
    (htile : (m:ℤ) ≤ x ∧ x+1 < n-m ∧ (m:ℤ) ≤ y ∧ y+1 < n-m)
    (hs : Start n wk q bk)
    (hb : (bk.1 = x ∨ bk.1 = x+1) ∧ (bk.2 = y ∨ bk.2 = y+1))
    (hfar : y+(k:ℤ)-m+3 ≤ wk.2) : ¬ Win n k wk q bk
```

### [`tile-fast-test3.lean`](lean/tile-fast-test3.lean)

**verified.**

- `OMA.A225552Work.onBoard_finite` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.onBoard_finite (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.Finite
```

- `OMA.A225552Work.least_lengths_subsingleton` · line 13 · verified · axioms `propext`

```lean
OMA.A225552Work.least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
  {k | IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k}.Subsingleton
```

- `OMA.A225552Work.lengths_finite` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_finite (n : ℕ) : (OMA.A225552Work.lengths n).Finite
```

- `OMA.A225552Work.lengths_bddAbove` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_bddAbove (n : ℕ) : BddAbove (OMA.A225552Work.lengths n)
```

- `OMA.A225552Work.least_length_le_a` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k) : k ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained {n : ℕ} (h : (OMA.A225552Work.lengths n).Nonempty) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.reach_aligned` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (h : OMA.S_oeis_a225552.Reach blk q s) :
  q.1 = s.1 ∨ q.2 = s.2
```

- `OMA.A225552Work.mate_one_start` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_start {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Start n (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_win` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_win {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Win n 1 (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_least` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_least {n : ℕ} (hn : 3 ≤ n) : IsLeast {j | OMA.S_oeis_a225552.Win n j (1, 2) (2, 1) (0, 0)} 1
```

- `OMA.A225552Work.one_le_a` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained_of_three_le` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.kAdj_symm` · line 112 · verified · axioms `propext`

```lean
OMA.A225552Work.kAdj_symm {u v : ℤ × ℤ} (h : OMA.S_oeis_a225552.KAdj u v) : OMA.S_oeis_a225552.KAdj v u
```

- `OMA.A225552Work.start_after_moves` · line 116 · verified · axioms `propext`

```lean
OMA.A225552Work.start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk wk' q') (hb : OMA.S_oeis_a225552.BMove n wk' q' bk b) (hc : b ≠ q') :
  OMA.S_oeis_a225552.Start n wk' q' b
```

- `OMA.A225552Work.win_succ` · line 135 · verified · axioms `propext`

```lean
OMA.A225552Work.win_succ {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  OMA.S_oeis_a225552.Win n (k + 1) wk q bk
```

- `OMA.A225552Work.win_of_le` · line 145 · verified · axioms `propext`

```lean
OMA.A225552Work.win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ} (hij : i ≤ j) (h : OMA.S_oeis_a225552.Win n i wk q bk) :
  OMA.S_oeis_a225552.Win n j wk q bk
```

- `OMA.A225552Work.least_of_win_not_prev` · line 151 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n (k + 1) wk q bk)
  (hprev : ¬OMA.S_oeis_a225552.Win n k wk q bk) : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 1)
```

- `OMA.A225552Work.previous_length` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.previous_length {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 2)) :
  ∃ w r b, OMA.S_oeis_a225552.Start n w r b ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j w r b} (k + 1)
```

- `OMA.A225552Work.lengths_no_gaps` · line 178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_no_gaps {n k j : ℕ} (hk : k ∈ OMA.A225552Work.lengths n) (hj : 1 ≤ j) (hjk : j ≤ k) :
  j ∈ OMA.A225552Work.lengths n
```

- `OMA.A225552Work.lengths_eq_interval` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
  OMA.A225552Work.lengths n = Set.Icc 1 (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.boardTriples_finite` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_finite (n : ℕ) : (OMA.A225552Work.boardTriples n).Finite
```

- `OMA.A225552Work.lengths_subset_depth_image` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_subset_depth_image (n : ℕ) :
  OMA.A225552Work.lengths n ⊆ OMA.A225552Work.depth n '' OMA.A225552Work.boardTriples n
```

- `OMA.A225552Work.board_ncard` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.board_ncard (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.ncard = n ^ 2
```

- `OMA.A225552Work.boardTriples_ncard` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_ncard (n : ℕ) : (OMA.A225552Work.boardTriples n).ncard = n ^ 6
```

- `OMA.A225552Work.a_le_board_count` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_board_count {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.a n ≤ n ^ 6
```

- `OMA.A225552Work.ray_right_iff` · line 249 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 + ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 + ↑j, q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_left_iff` · line 270 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 - ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 - ↑j, q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_up_iff` · line 291 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 + ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 + ↑j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.ray_down_iff` · line 312 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 - ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 - ↑j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.reach_coordinates` · line 333 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)) ∨
      (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)) ∨
        (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)) ∨
          s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.clear_horizontal_iff` · line 344 · verified · axioms none

```lean
OMA.A225552Work.clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
  (∀ (x : ℤ), lo < x → x < hi → (x, y) ≠ w) ↔ ¬(lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `OMA.A225552Work.clear_vertical_iff` · line 354 · verified · axioms none

```lean
OMA.A225552Work.clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
  (∀ (y : ℤ), lo < y → y < hi → (x, y) ≠ w) ↔ ¬(lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `OMA.A225552Work.attacked_coordinates` · line 364 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.attacked_coordinates (w q b : ℤ × ℤ) :
  OMA.S_oeis_a225552.Attacked w q b ↔
    q.1 < b.1 ∧ q.2 = b.2 ∧ ¬(q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2) ∨
      b.1 < q.1 ∧ q.2 = b.2 ∧ ¬(b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2) ∨
        q.2 < b.2 ∧ q.1 = b.1 ∧ ¬(q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1) ∨
          b.2 < q.2 ∧ q.1 = b.1 ∧ ¬(b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1)
```

- `OMA.A225552Work.reach_or_iff` · line 392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach (fun t => p₁ t ∨ p₂ t) q s ↔
    OMA.S_oeis_a225552.Reach p₁ q s ∧ OMA.S_oeis_a225552.Reach p₂ q s
```

- `OMA.A225552Work.wmove_decomposed` · line 407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
  OMA.S_oeis_a225552.WMove n w q b w' q' ↔
    q' = q ∧
        OMA.S_oeis_a225552.OnBoard n w' ∧
          OMA.S_oeis_a225552.KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬OMA.S_oeis_a225552.KAdj w' b ∨
      w' = w ∧
        OMA.S_oeis_a225552.OnBoard n q' ∧
          q' ≠ w ∧ q' ≠ b ∧ OMA.S_oeis_a225552.Attacked w q q' ∧ OMA.S_oeis_a225552.Attacked b q q'
```

- `OMA.A225552Work.mate_requires_close` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_requires_close {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n) (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (ha : OMA.S_oeis_a225552.Attacked w q bk) (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w q bk b) :
  |w.1 - bk.1| ≤ 2 ∧ |w.2 - bk.2| ≤ 2
```

- `OMA.A225552Work.wmove_king_distance` · line 473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_king_distance {n : ℕ} {wk q bk w r : ℤ × ℤ} (h : OMA.S_oeis_a225552.WMove n wk q bk w r) :
  |wk.1 - w.1| ≤ 1 ∧ |wk.2 - w.2| ≤ 1
```

- `OMA.A225552Work.win_requires_king_distance` · line 480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_requires_king_distance {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
  (hboard : OMA.S_oeis_a225552.OnBoard n bk) (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  |wk.1 - bk.1| ≤ 2 * ↑k + 1 ∧ |wk.2 - bk.2| ≤ 2 * ↑k + 1
```

- `OMA.A225552Work.mate_requires_edge` · line 504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_requires_edge {n : ℕ} {w q bk : ℤ × ℤ} (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (hsep : ¬(|w.1 - bk.1| ≤ 1 ∧ |w.2 - bk.2| ≤ 1)) (ha : OMA.S_oeis_a225552.Attacked w q bk)
  (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w q bk b) : bk.1 = 0 ∨ bk.1 = ↑n - 1 ∨ bk.2 = 0 ∨ bk.2 = ↑n - 1
```

- `OMA.A225552Work.wmove_kings_separated` · line 545 · verified · axioms `propext`

```lean
OMA.A225552Work.wmove_kings_separated {n : ℕ} {wk q bk w r : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk w r) : ¬(|w.1 - bk.1| ≤ 1 ∧ |w.2 - bk.2| ≤ 1)
```

- `OMA.A225552Work.interior_not_win` · line 553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.interior_not_win {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hinterior : ↑k ≤ bk.1 ∧ bk.1 < ↑n - ↑k ∧ ↑k ≤ bk.2 ∧ bk.2 < ↑n - ↑k) : ¬OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.tile_reply` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.tile_reply {n : ℕ} {w q bk : ℤ × ℤ} {x y : ℤ} (htile : 0 ≤ x ∧ x + 1 < ↑n ∧ 0 ≤ y ∧ y + 1 < ↑n)
  (hb : (bk.1 = x ∨ bk.1 = x + 1) ∧ (bk.2 = y ∨ bk.2 = y + 1)) (hw : y + 3 ≤ w.2) :
  ∃ b, OMA.S_oeis_a225552.BMove n w q bk b ∧ (b.1 = x ∨ b.1 = x + 1) ∧ (b.2 = y ∨ b.2 = y + 1)
```

- `OMA.A225552Work.tile_not_win` · line 621 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.tile_not_win {n k m : ℕ} {wk q bk : ℤ × ℤ} {x y : ℤ}
  (htile : ↑m ≤ x ∧ x + 1 < ↑n - ↑m ∧ ↑m ≤ y ∧ y + 1 < ↑n - ↑m) (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hb : (bk.1 = x ∨ bk.1 = x + 1) ∧ (bk.2 = y ∨ bk.2 = y + 1)) (hfar : y + ↑k - ↑m + 3 ≤ wk.2) :
  ¬OMA.S_oeis_a225552.Win n k wk q bk
```

### [`tile-margin-fast.lean`](lean/tile-margin-fast.lean)

**verified.**

- `OMA.A225552Work.onBoard_finite` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.onBoard_finite (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.Finite
```

- `OMA.A225552Work.least_lengths_subsingleton` · line 13 · verified · axioms `propext`

```lean
OMA.A225552Work.least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
  {k | IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k}.Subsingleton
```

- `OMA.A225552Work.lengths_finite` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_finite (n : ℕ) : (OMA.A225552Work.lengths n).Finite
```

- `OMA.A225552Work.lengths_bddAbove` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_bddAbove (n : ℕ) : BddAbove (OMA.A225552Work.lengths n)
```

- `OMA.A225552Work.least_length_le_a` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k) : k ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained {n : ℕ} (h : (OMA.A225552Work.lengths n).Nonempty) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.reach_aligned` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (h : OMA.S_oeis_a225552.Reach blk q s) :
  q.1 = s.1 ∨ q.2 = s.2
```

- `OMA.A225552Work.mate_one_start` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_start {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Start n (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_win` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_win {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Win n 1 (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_least` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_least {n : ℕ} (hn : 3 ≤ n) : IsLeast {j | OMA.S_oeis_a225552.Win n j (1, 2) (2, 1) (0, 0)} 1
```

- `OMA.A225552Work.one_le_a` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained_of_three_le` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.kAdj_symm` · line 112 · verified · axioms `propext`

```lean
OMA.A225552Work.kAdj_symm {u v : ℤ × ℤ} (h : OMA.S_oeis_a225552.KAdj u v) : OMA.S_oeis_a225552.KAdj v u
```

- `OMA.A225552Work.start_after_moves` · line 116 · verified · axioms `propext`

```lean
OMA.A225552Work.start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk wk' q') (hb : OMA.S_oeis_a225552.BMove n wk' q' bk b) (hc : b ≠ q') :
  OMA.S_oeis_a225552.Start n wk' q' b
```

- `OMA.A225552Work.win_succ` · line 135 · verified · axioms `propext`

```lean
OMA.A225552Work.win_succ {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  OMA.S_oeis_a225552.Win n (k + 1) wk q bk
```

- `OMA.A225552Work.win_of_le` · line 145 · verified · axioms `propext`

```lean
OMA.A225552Work.win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ} (hij : i ≤ j) (h : OMA.S_oeis_a225552.Win n i wk q bk) :
  OMA.S_oeis_a225552.Win n j wk q bk
```

- `OMA.A225552Work.least_of_win_not_prev` · line 151 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n (k + 1) wk q bk)
  (hprev : ¬OMA.S_oeis_a225552.Win n k wk q bk) : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 1)
```

- `OMA.A225552Work.previous_length` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.previous_length {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 2)) :
  ∃ w r b, OMA.S_oeis_a225552.Start n w r b ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j w r b} (k + 1)
```

- `OMA.A225552Work.lengths_no_gaps` · line 178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_no_gaps {n k j : ℕ} (hk : k ∈ OMA.A225552Work.lengths n) (hj : 1 ≤ j) (hjk : j ≤ k) :
  j ∈ OMA.A225552Work.lengths n
```

- `OMA.A225552Work.lengths_eq_interval` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
  OMA.A225552Work.lengths n = Set.Icc 1 (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.boardTriples_finite` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_finite (n : ℕ) : (OMA.A225552Work.boardTriples n).Finite
```

- `OMA.A225552Work.lengths_subset_depth_image` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_subset_depth_image (n : ℕ) :
  OMA.A225552Work.lengths n ⊆ OMA.A225552Work.depth n '' OMA.A225552Work.boardTriples n
```

- `OMA.A225552Work.board_ncard` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.board_ncard (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.ncard = n ^ 2
```

- `OMA.A225552Work.boardTriples_ncard` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_ncard (n : ℕ) : (OMA.A225552Work.boardTriples n).ncard = n ^ 6
```

- `OMA.A225552Work.a_le_board_count` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_board_count {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.a n ≤ n ^ 6
```

- `OMA.A225552Work.ray_right_iff` · line 249 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 + ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 + ↑j, q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_left_iff` · line 270 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 - ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 - ↑j, q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_up_iff` · line 291 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 + ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 + ↑j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.ray_down_iff` · line 312 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 - ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 - ↑j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.reach_coordinates` · line 333 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)) ∨
      (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)) ∨
        (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)) ∨
          s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.clear_horizontal_iff` · line 344 · verified · axioms none

```lean
OMA.A225552Work.clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
  (∀ (x : ℤ), lo < x → x < hi → (x, y) ≠ w) ↔ ¬(lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `OMA.A225552Work.clear_vertical_iff` · line 354 · verified · axioms none

```lean
OMA.A225552Work.clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
  (∀ (y : ℤ), lo < y → y < hi → (x, y) ≠ w) ↔ ¬(lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `OMA.A225552Work.attacked_coordinates` · line 364 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.attacked_coordinates (w q b : ℤ × ℤ) :
  OMA.S_oeis_a225552.Attacked w q b ↔
    q.1 < b.1 ∧ q.2 = b.2 ∧ ¬(q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2) ∨
      b.1 < q.1 ∧ q.2 = b.2 ∧ ¬(b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2) ∨
        q.2 < b.2 ∧ q.1 = b.1 ∧ ¬(q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1) ∨
          b.2 < q.2 ∧ q.1 = b.1 ∧ ¬(b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1)
```

- `OMA.A225552Work.reach_or_iff` · line 392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach (fun t => p₁ t ∨ p₂ t) q s ↔
    OMA.S_oeis_a225552.Reach p₁ q s ∧ OMA.S_oeis_a225552.Reach p₂ q s
```

- `OMA.A225552Work.wmove_decomposed` · line 407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
  OMA.S_oeis_a225552.WMove n w q b w' q' ↔
    q' = q ∧
        OMA.S_oeis_a225552.OnBoard n w' ∧
          OMA.S_oeis_a225552.KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬OMA.S_oeis_a225552.KAdj w' b ∨
      w' = w ∧
        OMA.S_oeis_a225552.OnBoard n q' ∧
          q' ≠ w ∧ q' ≠ b ∧ OMA.S_oeis_a225552.Attacked w q q' ∧ OMA.S_oeis_a225552.Attacked b q q'
```

- `OMA.A225552Work.mate_requires_close` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_requires_close {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n) (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (ha : OMA.S_oeis_a225552.Attacked w q bk) (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w q bk b) :
  |w.1 - bk.1| ≤ 2 ∧ |w.2 - bk.2| ≤ 2
```

- `OMA.A225552Work.wmove_king_distance` · line 473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_king_distance {n : ℕ} {wk q bk w r : ℤ × ℤ} (h : OMA.S_oeis_a225552.WMove n wk q bk w r) :
  |wk.1 - w.1| ≤ 1 ∧ |wk.2 - w.2| ≤ 1
```

- `OMA.A225552Work.win_requires_king_distance` · line 480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_requires_king_distance {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
  (hboard : OMA.S_oeis_a225552.OnBoard n bk) (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  |wk.1 - bk.1| ≤ 2 * ↑k + 1 ∧ |wk.2 - bk.2| ≤ 2 * ↑k + 1
```

- `OMA.A225552Work.SquareInvolution.inv` · line 505 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.inv {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (self : OMA.A225552Work.SquareInvolution n f) :
  Function.Involutive f
```

- `OMA.A225552Work.SquareInvolution.board` · line 506 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.board {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (self : OMA.A225552Work.SquareInvolution n f)
  (s : ℤ × ℤ) : OMA.S_oeis_a225552.OnBoard n (f s) ↔ OMA.S_oeis_a225552.OnBoard n s
```

- `OMA.A225552Work.SquareInvolution.adj` · line 507 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.adj {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (self : OMA.A225552Work.SquareInvolution n f)
  (s t : ℤ × ℤ) : OMA.S_oeis_a225552.KAdj (f s) (f t) ↔ OMA.S_oeis_a225552.KAdj s t
```

- `OMA.A225552Work.SquareInvolution.attack` · line 508 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.attack {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (self : OMA.A225552Work.SquareInvolution n f)
  (w q b : ℤ × ℤ) : OMA.S_oeis_a225552.Attacked (f w) (f q) (f b) ↔ OMA.S_oeis_a225552.Attacked w q b
```

- `OMA.A225552Work.SquareInvolution.apply_twice` · line 515 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.apply_twice {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f)
  (s : ℤ × ℤ) : f (f s) = s
```

- `OMA.A225552Work.SquareInvolution.wmove` · line 517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.SquareInvolution.wmove {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f)
  (wk q bk w r : ℤ × ℤ) :
  OMA.S_oeis_a225552.WMove n (f wk) (f q) (f bk) (f w) (f r) ↔ OMA.S_oeis_a225552.WMove n wk q bk w r
```

- `OMA.A225552Work.SquareInvolution.bmove` · line 521 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.bmove {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f)
  (w q bk b : ℤ × ℤ) : OMA.S_oeis_a225552.BMove n (f w) (f q) (f bk) (f b) ↔ OMA.S_oeis_a225552.BMove n w q bk b
```

- `OMA.A225552Work.SquareInvolution.start` · line 525 · verified · axioms `propext`

```lean
OMA.A225552Work.SquareInvolution.start {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f)
  (w q b : ℤ × ℤ) : OMA.S_oeis_a225552.Start n (f w) (f q) (f b) ↔ OMA.S_oeis_a225552.Start n w q b
```

- `OMA.A225552Work.SquareInvolution.win_forward` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.SquareInvolution.win_forward {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f)
  {k : ℕ} {wk q bk : ℤ × ℤ} (hw : OMA.S_oeis_a225552.Win n k wk q bk) : OMA.S_oeis_a225552.Win n k (f wk) (f q) (f bk)
```

- `OMA.A225552Work.SquareInvolution.win` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.SquareInvolution.win {n : ℕ} {f : ℤ × ℤ → ℤ × ℤ} (h : OMA.A225552Work.SquareInvolution n f) (k : ℕ)
  (wk q bk : ℤ × ℤ) : OMA.S_oeis_a225552.Win n k (f wk) (f q) (f bk) ↔ OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.swapInvolution` · line 559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.swapInvolution (n : ℕ) : OMA.A225552Work.SquareInvolution n Prod.swap
```

- `OMA.A225552Work.reflectXInvolution` · line 571 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reflectXInvolution (n : ℕ) : OMA.A225552Work.SquareInvolution n (OMA.A225552Work.reflectX n)
```

- `OMA.A225552Work.win_swap` · line 586 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_swap (n k : ℕ) (wk q bk : ℤ × ℤ) :
  OMA.S_oeis_a225552.Win n k wk.swap q.swap bk.swap ↔ OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.win_reflectX` · line 590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_reflectX (n k : ℕ) (wk q bk : ℤ × ℤ) :
  OMA.S_oeis_a225552.Win n k (OMA.A225552Work.reflectX n wk) (OMA.A225552Work.reflectX n q)
      (OMA.A225552Work.reflectX n bk) ↔
    OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.mate_requires_edge` · line 598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_requires_edge {n : ℕ} {w q bk : ℤ × ℤ} (hboard : OMA.S_oeis_a225552.OnBoard n bk)
  (hsep : ¬(|w.1 - bk.1| ≤ 1 ∧ |w.2 - bk.2| ≤ 1)) (ha : OMA.S_oeis_a225552.Attacked w q bk)
  (hno : ¬∃ b, OMA.S_oeis_a225552.BMove n w q bk b) : bk.1 = 0 ∨ bk.1 = ↑n - 1 ∨ bk.2 = 0 ∨ bk.2 = ↑n - 1
```

- `OMA.A225552Work.wmove_kings_separated` · line 639 · verified · axioms `propext`

```lean
OMA.A225552Work.wmove_kings_separated {n : ℕ} {wk q bk w r : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk w r) : ¬(|w.1 - bk.1| ≤ 1 ∧ |w.2 - bk.2| ≤ 1)
```

- `OMA.A225552Work.interior_not_win` · line 647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.interior_not_win {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hinterior : ↑k ≤ bk.1 ∧ bk.1 < ↑n - ↑k ∧ ↑k ≤ bk.2 ∧ bk.2 < ↑n - ↑k) : ¬OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.reflectYInvolution` · line 675 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reflectYInvolution (n : ℕ) : OMA.A225552Work.SquareInvolution n (OMA.A225552Work.reflectY n)
```

- `OMA.A225552Work.tile_reply` · line 687 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.tile_reply {n : ℕ} {w q bk : ℤ × ℤ} {x y : ℤ} (htile : 0 ≤ x ∧ x + 1 < ↑n ∧ 0 ≤ y ∧ y + 1 < ↑n)
  (hb : (bk.1 = x ∨ bk.1 = x + 1) ∧ (bk.2 = y ∨ bk.2 = y + 1)) (hw : y + 3 ≤ w.2) :
  ∃ b, OMA.S_oeis_a225552.BMove n w q bk b ∧ (b.1 = x ∨ b.1 = x + 1) ∧ (b.2 = y ∨ b.2 = y + 1)
```

- `OMA.A225552Work.tile_not_win` · line 728 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.tile_not_win {n k m : ℕ} {wk q bk : ℤ × ℤ} {x y : ℤ}
  (htile : ↑m ≤ x ∧ x + 1 < ↑n - ↑m ∧ ↑m ≤ y ∧ y + 1 < ↑n - ↑m) (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hb : (bk.1 = x ∨ bk.1 = x + 1) ∧ (bk.2 = y ∨ bk.2 = y + 1)) (hfar : y + ↑k - ↑m + 3 ≤ wk.2) :
  ¬OMA.S_oeis_a225552.Win n k wk q bk
```

- `OMA.A225552Work.win_king_y_margin` · line 749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_king_y_margin {n k m : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.Win n k wk q bk)
  (hmargin : ↑m + 1 ≤ bk.1 ∧ bk.1 < ↑n - ↑m ∧ ↑m + 1 ≤ bk.2 ∧ bk.2 < ↑n - ↑m) : wk.2 - bk.2 + ↑m ≤ ↑k + 1
```

- `OMA.A225552Work.win_requires_king_distance_margin` · line 758 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.win_requires_king_distance_margin {n k m : ℕ} {wk q bk : ℤ × ℤ}
  (hs : OMA.S_oeis_a225552.Start n wk q bk) (hw : OMA.S_oeis_a225552.Win n k wk q bk)
  (hmargin : ↑m + 1 ≤ bk.1 ∧ bk.1 < ↑n - ↑m - 1 ∧ ↑m + 1 ≤ bk.2 ∧ bk.2 < ↑n - ↑m - 1) :
  |wk.1 - bk.1| + ↑m ≤ ↑k + 1 ∧ |wk.2 - bk.2| + ↑m ≤ ↑k + 1
```

### [`tile-margin-test.lean`](lean/unverified/tile-margin-test.lean)

**unverified — fails.**

First error

> omega could not prove the goal:
> a possible counterexample may satisfy the constraints
>   f ≥ 0
>   d ≥ 0
>   c ≥ 0
>   c - d + e ≤ -2
>   c - e ≤ -1
>   c - e - f + g ≤ 1
>   c - f + i ≥ 2
>   c + e - f - g ≤ 1
>   b - c ≥ 1
>   b - c + f - h ≥ -1
>   b + c - d ≤ -2
>   b + c - f - h ≤ 1
> where
>  b := bk.1
>  c := ↑m
>  d := ↑n
>  e := bk.2
>  f := ↑k
>  g := wk.2
>  h := wk.1
>  i := |wk.1 - bk.1|

- `onBoard_finite` · line 8 · unverified · axioms unavailable

```lean
lemma onBoard_finite (n : ℕ) : {s | OnBoard n s}.Finite
```

- `least_lengths_subsingleton` · line 13 · unverified · axioms unavailable

```lean
lemma least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
    {k | IsLeast {j | Win n j wk q bk} k}.Subsingleton
```

- `lengths_finite` · line 18 · unverified · axioms unavailable

```lean
lemma lengths_finite (n : ℕ) : (lengths n).Finite
```

- `lengths_bddAbove` · line 28 · unverified · axioms unavailable

```lean
lemma lengths_bddAbove (n : ℕ) : BddAbove (lengths n)
```

- `least_length_le_a` · line 31 · unverified · axioms unavailable

```lean
lemma least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk) (hk : IsLeast {j | Win n j wk q bk} k) :
    k ≤ a n
```

- `a_attained` · line 36 · unverified · axioms unavailable

```lean
lemma a_attained {n : ℕ} (h : (lengths n).Nonempty) :
    ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} (a n)
```

- `reach_aligned` · line 41 · unverified · axioms unavailable

```lean
lemma reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ}
    (h : Reach blk q s) : q.1 = s.1 ∨ q.2 = s.2
```

- `mate_one_start` · line 47 · unverified · axioms unavailable

```lean
lemma mate_one_start {n : ℕ} (hn : 3 ≤ n) :
    Start n (1,2) (2,1) (0,0)
```

- `mate_one_win` · line 57 · unverified · axioms unavailable

```lean
lemma mate_one_win {n : ℕ} (hn : 3 ≤ n) :
    Win n 1 (1,2) (2,1) (0,0)
```

- `mate_one_least` · line 95 · unverified · axioms unavailable

```lean
lemma mate_one_least {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {j | Win n j (1,2) (2,1) (0,0)} 1
```

- `one_le_a` · line 103 · unverified · axioms unavailable

```lean
lemma one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ a n
```

- `a_attained_of_three_le` · line 106 · unverified · axioms unavailable

```lean
lemma a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} (a n)
```

- `kAdj_symm` · line 112 · unverified · axioms unavailable

```lean
lemma kAdj_symm {u v : ℤ × ℤ} (h : KAdj u v) : KAdj v u
```

- `start_after_moves` · line 116 · unverified · axioms unavailable

```lean
lemma start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : WMove n wk q bk wk' q')
    (hb : BMove n wk' q' bk b) (hc : b ≠ q') : Start n wk' q' b
```

- `win_succ` · line 135 · unverified · axioms unavailable

```lean
lemma win_succ {n k : ℕ} {wk q bk : ℤ × ℤ}
    (h : Win n k wk q bk) : Win n (k+1) wk q bk
```

- `win_of_le` · line 145 · unverified · axioms unavailable

```lean
lemma win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ}
    (hij : i ≤ j) (h : Win n i wk q bk) : Win n j wk q bk
```

- `least_of_win_not_prev` · line 151 · unverified · axioms unavailable

```lean
lemma least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ}
    (h : Win n (k+1) wk q bk) (hprev : ¬ Win n k wk q bk) :
    IsLeast {j | Win n j wk q bk} (k+1)
```

- `previous_length` · line 159 · unverified · axioms unavailable

```lean
lemma previous_length {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk)
    (hk : IsLeast {j | Win n j wk q bk} (k+2)) :
    ∃ w r b, Start n w r b ∧ IsLeast {j | Win n j w r b} (k+1)
```

- `lengths_no_gaps` · line 178 · unverified · axioms unavailable

```lean
lemma lengths_no_gaps {n k j : ℕ} (hk : k ∈ lengths n)
    (hj : 1 ≤ j) (hjk : j ≤ k) : j ∈ lengths n
```

- `lengths_eq_interval` · line 191 · unverified · axioms unavailable

```lean
lemma lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
    lengths n = Set.Icc 1 (a n)
```

- `boardTriples_finite` · line 209 · unverified · axioms unavailable

```lean
lemma boardTriples_finite (n : ℕ) : (boardTriples n).Finite
```

- `lengths_subset_depth_image` · line 212 · unverified · axioms unavailable

```lean
lemma lengths_subset_depth_image (n : ℕ) :
    lengths n ⊆ depth n '' boardTriples n
```

- `board_ncard` · line 217 · unverified · axioms unavailable

```lean
lemma board_ncard (n : ℕ) : {s | OnBoard n s}.ncard = n^2
```

- `boardTriples_ncard` · line 229 · unverified · axioms unavailable

```lean
lemma boardTriples_ncard (n : ℕ) : (boardTriples n).ncard = n^6
```

- `a_le_board_count` · line 233 · unverified · axioms unavailable

```lean
lemma a_le_board_count {n : ℕ} (hn : 3 ≤ n) : a n ≤ n^6
```

- `ray_right_iff` · line 249 · unverified · axioms unavailable

```lean
lemma ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1 + k, q.2) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1+j,q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧
      ∀ x : ℤ, q.1 < x → x < s.1 → ¬ blk (x,q.2)
```

- `ray_left_iff` · line 270 · unverified · axioms unavailable

```lean
lemma ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1 - k, q.2) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1-j,q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧
      ∀ x : ℤ, s.1 < x → x < q.1 → ¬ blk (x,q.2)
```

- `ray_up_iff` · line 291 · unverified · axioms unavailable

```lean
lemma ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1, q.2 + k) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1,q.2+j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧
      ∀ y : ℤ, q.2 < y → y < s.2 → ¬ blk (q.1,y)
```

- `ray_down_iff` · line 312 · unverified · axioms unavailable

```lean
lemma ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1, q.2 - k) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1,q.2-j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧
      ∀ y : ℤ, s.2 < y → y < q.2 → ¬ blk (q.1,y)
```

- `reach_coordinates` · line 333 · unverified · axioms unavailable

```lean
lemma reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ x : ℤ, q.1 < x → x < s.1 → ¬ blk (x,q.2)) ∨
    (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ x : ℤ, s.1 < x → x < q.1 → ¬ blk (x,q.2)) ∨
    (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ y : ℤ, q.2 < y → y < s.2 → ¬ blk (q.1,y)) ∨
    (s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ y : ℤ, s.2 < y → y < q.2 → ¬ blk (q.1,y))
```

- `clear_horizontal_iff` · line 344 · unverified · axioms unavailable

```lean
lemma clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
    (∀ x : ℤ, lo < x → x < hi → (x,y) ≠ w) ↔
      ¬ (lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `clear_vertical_iff` · line 354 · unverified · axioms unavailable

```lean
lemma clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
    (∀ y : ℤ, lo < y → y < hi → (x,y) ≠ w) ↔
      ¬ (lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `attacked_coordinates` · line 364 · unverified · axioms unavailable

```lean
lemma attacked_coordinates (w q b : ℤ × ℤ) :
    Attacked w q b ↔
    (q.1 < b.1 ∧ q.2 = b.2 ∧ ¬ (q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2)) ∨
    (b.1 < q.1 ∧ q.2 = b.2 ∧ ¬ (b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2)) ∨
    (q.2 < b.2 ∧ q.1 = b.1 ∧ ¬ (q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1)) ∨
    (b.2 < q.2 ∧ q.1 = b.1 ∧ ¬ (b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1))
```

- `reach_or_iff` · line 392 · unverified · axioms unavailable

```lean
lemma reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    Reach (fun t => p₁ t ∨ p₂ t) q s ↔ Reach p₁ q s ∧ Reach p₂ q s
```

- `wmove_decomposed` · line 407 · unverified · axioms unavailable

```lean
lemma wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
    WMove n w q b w' q' ↔
    ((q' = q ∧ OnBoard n w' ∧ KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬ KAdj w' b) ∨
      (w' = w ∧ OnBoard n q' ∧ q' ≠ w ∧ q' ≠ b ∧
        Attacked w q q' ∧ Attacked b q q'))
```

- `mate_requires_close` · line 423 · unverified · axioms unavailable

```lean
lemma mate_requires_close {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hboard : OnBoard n bk) (ha : Attacked w q bk)
    (hno : ¬ ∃ b, BMove n w q bk b) :
    |w.1-bk.1| ≤ 2 ∧ |w.2-bk.2| ≤ 2
```

- `wmove_king_distance` · line 473 · unverified · axioms unavailable

```lean
lemma wmove_king_distance {n : ℕ} {wk q bk w r : ℤ × ℤ}
    (h : WMove n wk q bk w r) : |wk.1-w.1| ≤ 1 ∧ |wk.2-w.2| ≤ 1
```

- `win_requires_king_distance` · line 480 · unverified · axioms unavailable

```lean
lemma win_requires_king_distance {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hn : 2 ≤ n) (hboard : OnBoard n bk) (h : Win n k wk q bk) :
    |wk.1-bk.1| ≤ 2*(k : ℤ)+1 ∧ |wk.2-bk.2| ≤ 2*(k : ℤ)+1
```

- `apply_twice` · line 515 · unverified · axioms unavailable

```lean
lemma apply_twice (s : ℤ × ℤ) : f (f s) = s
```

- `wmove` · line 517 · unverified · axioms unavailable

```lean
lemma wmove (wk q bk w r : ℤ × ℤ) :
    WMove n (f wk) (f q) (f bk) (f w) (f r) ↔ WMove n wk q bk w r
```

- `bmove` · line 521 · unverified · axioms unavailable

```lean
lemma bmove (w q bk b : ℤ × ℤ) :
    BMove n (f w) (f q) (f bk) (f b) ↔ BMove n w q bk b
```

- `start` · line 525 · unverified · axioms unavailable

```lean
lemma start (w q b : ℤ × ℤ) :
    Start n (f w) (f q) (f b) ↔ Start n w q b
```

- `win_forward` · line 529 · unverified · axioms unavailable

```lean
lemma win_forward {k : ℕ} {wk q bk : ℤ × ℤ}
    (hw : Win n k wk q bk) : Win n k (f wk) (f q) (f bk)
```

- `win` · line 550 · unverified · axioms unavailable

```lean
lemma win (k : ℕ) (wk q bk : ℤ × ℤ) :
    Win n k (f wk) (f q) (f bk) ↔ Win n k wk q bk
```

- `swapInvolution` · line 559 · unverified · axioms unavailable

```lean
theorem swapInvolution (n : ℕ) : SquareInvolution n Prod.swap
```

- `reflectXInvolution` · line 571 · unverified · axioms unavailable

```lean
theorem reflectXInvolution (n : ℕ) : SquareInvolution n (reflectX n)
```

- `win_swap` · line 586 · unverified · axioms unavailable

```lean
lemma win_swap (n k : ℕ) (wk q bk : ℤ × ℤ) :
    Win n k wk.swap q.swap bk.swap ↔ Win n k wk q bk
```

- `win_reflectX` · line 590 · unverified · axioms unavailable

```lean
lemma win_reflectX (n k : ℕ) (wk q bk : ℤ × ℤ) :
    Win n k (reflectX n wk) (reflectX n q) (reflectX n bk) ↔ Win n k wk q bk
```

- `mate_requires_edge` · line 598 · unverified · axioms unavailable

```lean
lemma mate_requires_edge {n : ℕ} {w q bk : ℤ × ℤ}
    (hboard : OnBoard n bk) (hsep : ¬ (|w.1-bk.1| ≤ 1 ∧ |w.2-bk.2| ≤ 1))
    (ha : Attacked w q bk) (hno : ¬ ∃ b, BMove n w q bk b) :
    bk.1 = 0 ∨ bk.1 = n-1 ∨ bk.2 = 0 ∨ bk.2 = n-1
```

- `wmove_kings_separated` · line 639 · unverified · axioms unavailable

```lean
lemma wmove_kings_separated {n : ℕ} {wk q bk w r : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : WMove n wk q bk w r) :
    ¬ (|w.1-bk.1| ≤ 1 ∧ |w.2-bk.2| ≤ 1)
```

- `interior_not_win` · line 647 · unverified · axioms unavailable

```lean
lemma interior_not_win {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk)
    (hinterior : (k : ℤ) ≤ bk.1 ∧ bk.1 < n-k ∧
      (k : ℤ) ≤ bk.2 ∧ bk.2 < n-k) : ¬ Win n k wk q bk
```

- `strip_black` · line 673 · unverified · axioms unavailable

```lean
lemma strip_black {n : ℕ} {y z x t : ℤ} {b : ℤ × ℤ}
    (hx : 0 ≤ x ∧ x ≤ 1) (ht : t ≤ y-2) (hz : y-1 ≤ z)
    (h : BMove n (1,y) (2,z) (x,t) b) :
    0 ≤ b.1 ∧ b.1 ≤ 1 ∧ b.2 ≤ y-2 ∧ b ≠ (2,z)
```

- `strip_checked_black` · line 682 · unverified · axioms unavailable

```lean
lemma strip_checked_black {n : ℕ} {y : ℤ} {b : ℤ × ℤ}
    (h : BMove n (1,y) (2,y-2) (0,y-2) b) :
    0 ≤ b.1 ∧ b.1 ≤ 1 ∧ b.2 ≤ y-3 ∧ b ≠ (2,y-2)
```

- `strip_king_move` · line 690 · unverified · axioms unavailable

```lean
lemma strip_king_move {n : ℕ} {y z x t : ℤ}
    (hn : 3 ≤ n) (hy : 3 ≤ y ∧ y < n)
    (hx : 0 ≤ x ∧ x ≤ 1) (ht : t ≤ y-3) :
    WMove n (1,y) (2,z) (x,t) (1,y-1) (2,z)
```

- `strip_rook_move` · line 698 · unverified · axioms unavailable

```lean
lemma strip_rook_move {n : ℕ} {y z z' x t : ℤ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hz' : 0 ≤ z' ∧ z' < n) (hn : 3 ≤ n)
    (hne : z' ≠ z) :
    WMove n (1,y) (2,z) (x,t) (1,y) (2,z')
```

- `strip_has_reply` · line 707 · unverified · axioms unavailable

```lean
lemma strip_has_reply {n : ℕ} {y z x t : ℤ}
    (hn : 3 ≤ n) (hy : 2 ≤ y) (hx : 0 ≤ x ∧ x ≤ 1)
    (ht : 0 ≤ t ∧ t ≤ y-2 ∧ t < n) (hz : y-1 ≤ z) :
    ∃ b, BMove n (1,y) (2,z) (x,t) b
```

- `strip_win` · line 717 · unverified · axioms unavailable

```lean
lemma strip_win (n Y : ℕ) (hn : 3 ≤ n) (hy : 2 ≤ Y ∧ Y < n)
    (z x t : ℤ) (hz : (Y:ℤ)-1 ≤ z ∧ z < n)
    (hx : 0 ≤ x ∧ x ≤ 1) (ht : 0 ≤ t ∧ t ≤ (Y:ℤ)-2) :
    Win n (3*Y-4) (1,Y) (2,z) (x,t)
```

- `bottom_reply` · line 787 · unverified · axioms unavailable

```lean
lemma bottom_reply {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hboard : OnBoard n bk) (hb : bk.2 = 0 ∨ bk.2 = 1) (hw : 3 ≤ w.2) :
    ∃ b, BMove n w q bk b ∧ (b.2 = 0 ∨ b.2 = 1)
```

- `bottom_not_win` · line 806 · unverified · axioms unavailable

```lean
lemma bottom_not_win {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hboard : OnBoard n bk) (hb : bk.2 = 0 ∨ bk.2 = 1)
    (hfar : (k:ℤ)+3 ≤ wk.2) : ¬ Win n k wk q bk
```

- `linear_lower_bound` · line 824 · unverified · axioms unavailable

```lean
lemma linear_lower_bound {n : ℕ} (hn : 3 ≤ n) : n-3 ≤ a n
```

- `horizontal_mate_near` · line 852 · unverified · axioms unavailable

```lean
lemma horizontal_mate_near {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hb : OnBoard n bk) (hx : q.1 ≠ bk.1) (hy : q.2 = bk.2)
    (hno : ¬ ∃ b, BMove n w q bk b) : |w.1-bk.1| ≤ 1
```

- `vertical_mate_near` · line 867 · unverified · axioms unavailable

```lean
lemma vertical_mate_near {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hb : OnBoard n bk) (hx : q.1 = bk.1) (hy : q.2 ≠ bk.2)
    (hno : ¬ ∃ b, BMove n w q bk b) : |w.2-bk.2| ≤ 1
```

- `mate_keeps_king` · line 882 · unverified · axioms unavailable

```lean
lemma mate_keeps_king {n : ℕ} {wk q bk w r : ℤ × ℤ} (hn : 2 ≤ n)
    (hs : Start n wk q bk) (hm : WMove n wk q bk w r)
    (ha : Attacked w r bk) (hno : ¬ ∃ b, BMove n w r bk b) : w = wk
```

- `bottom_not_win_sharp` · line 907 · unverified · axioms unavailable

```lean
lemma bottom_not_win_sharp {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hs : Start n wk q bk) (hb : bk.2 = 0 ∨ bk.2 = 1)
    (hfar : (k:ℤ)+2 ≤ wk.2) : ¬ Win n k wk q bk
```

- `linear_lower_bound_sharp` · line 937 · unverified · axioms unavailable

```lean
lemma linear_lower_bound_sharp {n : ℕ} (hn : 3 ≤ n) : n-2 ≤ a n
```

- `row_strip_reply` · line 966 · unverified · axioms unavailable

```lean
lemma row_strip_reply {n : ℕ} {w q bk : ℤ × ℤ} {lo : ℤ} (hn : 2 ≤ n)
    (hrows : 0 ≤ lo ∧ lo+1 < n) (hboard : OnBoard n bk) (hb : bk.2 = lo ∨ bk.2 = lo+1) (hw : lo+3 ≤ w.2) :
    ∃ b, BMove n w q bk b ∧ (b.2 = lo ∨ b.2 = lo+1)
```

- `row_strip_not_win` · line 986 · unverified · axioms unavailable

```lean
lemma row_strip_not_win {n k : ℕ} {wk q bk : ℤ × ℤ} {lo : ℤ} (hn : 2 ≤ n)
    (hrows : 0 ≤ lo ∧ lo+1 < n) (hs : Start n wk q bk) (hb : bk.2 = lo ∨ bk.2 = lo+1)
    (hfar : lo+(k:ℤ)+2 ≤ wk.2) : ¬ Win n k wk q bk
```

- `win_king_y_bound` · line 1017 · unverified · axioms unavailable

```lean
lemma win_king_y_bound {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hs : Start n wk q bk) (hw : Win n k wk q bk) : wk.2-bk.2 ≤ (k:ℤ)+1
```

- `reflectYInvolution` · line 1032 · unverified · axioms unavailable

```lean
lemma reflectYInvolution (n : ℕ) : SquareInvolution n (reflectY n)
```

- `win_requires_king_distance_sharp` · line 1038 · unverified · axioms unavailable

```lean
lemma win_requires_king_distance_sharp {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hs : Start n wk q bk) (hw : Win n k wk q bk) :
    |wk.1-bk.1| ≤ (k:ℤ)+1 ∧ |wk.2-bk.2| ≤ (k:ℤ)+1
```

- `tile_reply` · line 1060 · unverified · axioms unavailable

```lean
lemma tile_reply {n : ℕ} {w q bk : ℤ × ℤ} {x y : ℤ}
    (htile : 0 ≤ x ∧ x+1 < n ∧ 0 ≤ y ∧ y+1 < n)
    (hb : (bk.1 = x ∨ bk.1 = x+1) ∧ (bk.2 = y ∨ bk.2 = y+1))
    (hw : y+3 ≤ w.2) :
    ∃ b, BMove n w q bk b ∧
      (b.1 = x ∨ b.1 = x+1) ∧ (b.2 = y ∨ b.2 = y+1)
```

- `tile_not_win` · line 1101 · unverified · axioms unavailable

```lean
lemma tile_not_win {n k m : ℕ} {wk q bk : ℤ × ℤ} {x y : ℤ}
    (htile : (m:ℤ) ≤ x ∧ x+1 < n-m ∧ (m:ℤ) ≤ y ∧ y+1 < n-m)
    (hs : Start n wk q bk)
    (hb : (bk.1 = x ∨ bk.1 = x+1) ∧ (bk.2 = y ∨ bk.2 = y+1))
    (hfar : y+(k:ℤ)-m+3 ≤ wk.2) : ¬ Win n k wk q bk
```

- `win_king_y_margin` · line 1122 · unverified · axioms unavailable

```lean
lemma win_king_y_margin {n k m : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : Win n k wk q bk)
    (hmargin : (m:ℤ)+1 ≤ bk.1 ∧ bk.1 < n-m ∧
      (m:ℤ)+1 ≤ bk.2 ∧ bk.2 < n-m) :
    wk.2-bk.2+m ≤ (k:ℤ)+1
```

- `win_requires_king_distance_margin` · line 1131 · unverified · axioms unavailable

```lean
lemma win_requires_king_distance_margin {n k m : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : Win n k wk q bk)
    (hmargin : (m:ℤ)+1 ≤ bk.1 ∧ bk.1 < n-m-1 ∧
      (m:ℤ)+1 ≤ bk.2 ∧ bk.2 < n-m-1) :
    |wk.1-bk.1|+m ≤ (k:ℤ)+1 ∧ |wk.2-bk.2|+m ≤ (k:ℤ)+1
```

### [`tile-test.lean`](lean/unverified/tile-test.lean)

**unverified — fails.**

First error

> omega could not prove the goal:
> a possible counterexample may satisfy the constraints
>   g ≥ 0
>   g - i ≤ 1
>   e ≥ 0
>   -1 ≤ d - f ≤ 1
>   c ≥ 0
>   b ≥ 0
>   b - c + i ≤ -2
>   b - c + h ≤ -2
>   b - e ≤ 0
>   b - h ≤ 0
>   b - i ≤ 0
>   b + d - e - h ≥ 4
> where
>  b := ↑m
>  c := ↑n
>  d := wk.2
>  e := ↑k
>  f := w.2
>  g := ↑?m.163
>  h := bk.2
>  i := bk.1

- `onBoard_finite` · line 9 · unverified · axioms unavailable

```lean
lemma onBoard_finite (n : ℕ) : {s | OnBoard n s}.Finite
```

- `least_lengths_subsingleton` · line 14 · unverified · axioms unavailable

```lean
lemma least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
    {k | IsLeast {j | Win n j wk q bk} k}.Subsingleton
```

- `lengths_finite` · line 19 · unverified · axioms unavailable

```lean
lemma lengths_finite (n : ℕ) : (lengths n).Finite
```

- `lengths_bddAbove` · line 29 · unverified · axioms unavailable

```lean
lemma lengths_bddAbove (n : ℕ) : BddAbove (lengths n)
```

- `least_length_le_a` · line 32 · unverified · axioms unavailable

```lean
lemma least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk) (hk : IsLeast {j | Win n j wk q bk} k) :
    k ≤ a n
```

- `a_attained` · line 37 · unverified · axioms unavailable

```lean
lemma a_attained {n : ℕ} (h : (lengths n).Nonempty) :
    ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} (a n)
```

- `reach_aligned` · line 42 · unverified · axioms unavailable

```lean
lemma reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ}
    (h : Reach blk q s) : q.1 = s.1 ∨ q.2 = s.2
```

- `mate_one_start` · line 48 · unverified · axioms unavailable

```lean
lemma mate_one_start {n : ℕ} (hn : 3 ≤ n) :
    Start n (1,2) (2,1) (0,0)
```

- `mate_one_win` · line 58 · unverified · axioms unavailable

```lean
lemma mate_one_win {n : ℕ} (hn : 3 ≤ n) :
    Win n 1 (1,2) (2,1) (0,0)
```

- `mate_one_least` · line 96 · unverified · axioms unavailable

```lean
lemma mate_one_least {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {j | Win n j (1,2) (2,1) (0,0)} 1
```

- `one_le_a` · line 104 · unverified · axioms unavailable

```lean
lemma one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ a n
```

- `a_attained_of_three_le` · line 107 · unverified · axioms unavailable

```lean
lemma a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} (a n)
```

- `kAdj_symm` · line 113 · unverified · axioms unavailable

```lean
lemma kAdj_symm {u v : ℤ × ℤ} (h : KAdj u v) : KAdj v u
```

- `start_after_moves` · line 117 · unverified · axioms unavailable

```lean
lemma start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : WMove n wk q bk wk' q')
    (hb : BMove n wk' q' bk b) (hc : b ≠ q') : Start n wk' q' b
```

- `win_succ` · line 136 · unverified · axioms unavailable

```lean
lemma win_succ {n k : ℕ} {wk q bk : ℤ × ℤ}
    (h : Win n k wk q bk) : Win n (k+1) wk q bk
```

- `win_of_le` · line 146 · unverified · axioms unavailable

```lean
lemma win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ}
    (hij : i ≤ j) (h : Win n i wk q bk) : Win n j wk q bk
```

- `least_of_win_not_prev` · line 152 · unverified · axioms unavailable

```lean
lemma least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ}
    (h : Win n (k+1) wk q bk) (hprev : ¬ Win n k wk q bk) :
    IsLeast {j | Win n j wk q bk} (k+1)
```

- `previous_length` · line 160 · unverified · axioms unavailable

```lean
lemma previous_length {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk)
    (hk : IsLeast {j | Win n j wk q bk} (k+2)) :
    ∃ w r b, Start n w r b ∧ IsLeast {j | Win n j w r b} (k+1)
```

- `lengths_no_gaps` · line 179 · unverified · axioms unavailable

```lean
lemma lengths_no_gaps {n k j : ℕ} (hk : k ∈ lengths n)
    (hj : 1 ≤ j) (hjk : j ≤ k) : j ∈ lengths n
```

- `lengths_eq_interval` · line 192 · unverified · axioms unavailable

```lean
lemma lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
    lengths n = Set.Icc 1 (a n)
```

- `boardTriples_finite` · line 210 · unverified · axioms unavailable

```lean
lemma boardTriples_finite (n : ℕ) : (boardTriples n).Finite
```

- `lengths_subset_depth_image` · line 213 · unverified · axioms unavailable

```lean
lemma lengths_subset_depth_image (n : ℕ) :
    lengths n ⊆ depth n '' boardTriples n
```

- `board_ncard` · line 218 · unverified · axioms unavailable

```lean
lemma board_ncard (n : ℕ) : {s | OnBoard n s}.ncard = n^2
```

- `boardTriples_ncard` · line 230 · unverified · axioms unavailable

```lean
lemma boardTriples_ncard (n : ℕ) : (boardTriples n).ncard = n^6
```

- `a_le_board_count` · line 234 · unverified · axioms unavailable

```lean
lemma a_le_board_count {n : ℕ} (hn : 3 ≤ n) : a n ≤ n^6
```

- `ray_right_iff` · line 250 · unverified · axioms unavailable

```lean
lemma ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1 + k, q.2) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1+j,q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧
      ∀ x : ℤ, q.1 < x → x < s.1 → ¬ blk (x,q.2)
```

- `ray_left_iff` · line 271 · unverified · axioms unavailable

```lean
lemma ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1 - k, q.2) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1-j,q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧
      ∀ x : ℤ, s.1 < x → x < q.1 → ¬ blk (x,q.2)
```

- `ray_up_iff` · line 292 · unverified · axioms unavailable

```lean
lemma ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1, q.2 + k) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1,q.2+j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧
      ∀ y : ℤ, q.2 < y → y < s.2 → ¬ blk (q.1,y)
```

- `ray_down_iff` · line 313 · unverified · axioms unavailable

```lean
lemma ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1, q.2 - k) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1,q.2-j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧
      ∀ y : ℤ, s.2 < y → y < q.2 → ¬ blk (q.1,y)
```

- `reach_coordinates` · line 334 · unverified · axioms unavailable

```lean
lemma reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ x : ℤ, q.1 < x → x < s.1 → ¬ blk (x,q.2)) ∨
    (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ x : ℤ, s.1 < x → x < q.1 → ¬ blk (x,q.2)) ∨
    (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ y : ℤ, q.2 < y → y < s.2 → ¬ blk (q.1,y)) ∨
    (s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ y : ℤ, s.2 < y → y < q.2 → ¬ blk (q.1,y))
```

- `clear_horizontal_iff` · line 345 · unverified · axioms unavailable

```lean
lemma clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
    (∀ x : ℤ, lo < x → x < hi → (x,y) ≠ w) ↔
      ¬ (lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `clear_vertical_iff` · line 355 · unverified · axioms unavailable

```lean
lemma clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
    (∀ y : ℤ, lo < y → y < hi → (x,y) ≠ w) ↔
      ¬ (lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `attacked_coordinates` · line 365 · unverified · axioms unavailable

```lean
lemma attacked_coordinates (w q b : ℤ × ℤ) :
    Attacked w q b ↔
    (q.1 < b.1 ∧ q.2 = b.2 ∧ ¬ (q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2)) ∨
    (b.1 < q.1 ∧ q.2 = b.2 ∧ ¬ (b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2)) ∨
    (q.2 < b.2 ∧ q.1 = b.1 ∧ ¬ (q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1)) ∨
    (b.2 < q.2 ∧ q.1 = b.1 ∧ ¬ (b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1))
```

- `reach_or_iff` · line 393 · unverified · axioms unavailable

```lean
lemma reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    Reach (fun t => p₁ t ∨ p₂ t) q s ↔ Reach p₁ q s ∧ Reach p₂ q s
```

- `wmove_decomposed` · line 408 · unverified · axioms unavailable

```lean
lemma wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
    WMove n w q b w' q' ↔
    ((q' = q ∧ OnBoard n w' ∧ KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬ KAdj w' b) ∨
      (w' = w ∧ OnBoard n q' ∧ q' ≠ w ∧ q' ≠ b ∧
        Attacked w q q' ∧ Attacked b q q'))
```

- `mem_squares` · line 430 · unverified · axioms unavailable

```lean
lemma mem_squares (n : ℕ) (s : ℤ × ℤ) : s ∈ squares n ↔ OnBoard n s
```

- `mem_positions` · line 448 · unverified · axioms unavailable

```lean
lemma mem_positions (n : ℕ) (p : Position) :
    p ∈ positions n ↔ OnBoard n p.1 ∧ OnBoard n p.2.1 ∧ OnBoard n p.2.2
```

- `start_mem_positions` · line 452 · unverified · axioms unavailable

```lean
lemma start_mem_positions {n : ℕ} {wk q bk : ℤ × ℤ} (h : Start n wk q bk) :
    (wk,q,bk) ∈ positions n
```

- `wmove_mem_candidates` · line 459 · unverified · axioms unavailable

```lean
lemma wmove_mem_candidates {n : ℕ} {wk q bk w r : ℤ × ℤ}
    (h : WMove n wk q bk w r) : (w,r) ∈ candidates n wk q
```

- `nonStalemate_iff` · line 476 · unverified · axioms unavailable

```lean
lemma nonStalemate_iff (n : ℕ) (wk q bk : ℤ × ℤ) :
    nonStalemate n wk q bk ↔ Attacked wk q bk ∨ ∃ b, BMove n wk q bk b
```

- `winCheck_iff` · line 493 · unverified · axioms unavailable

```lean
lemma winCheck_iff (n k : ℕ) (p : Position) :
    winCheck n k p = true ↔ Win n k p.1 p.2.1 p.2.2
```

- `win_of_rank_certificate` · line 527 · unverified · axioms unavailable

```lean
lemma win_of_rank_certificate (n : ℕ) (rank : Position → ℕ)
    (policy : Position → (ℤ × ℤ) × (ℤ × ℤ))
    (h : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → rankStep n rank policy p) :
    ∀ p, Start n p.1 p.2.1 p.2.2 → Win n (rank p) p.1 p.2.1 p.2.2
```

- `a_le_of_all_start_win` · line 549 · unverified · axioms unavailable

```lean
lemma a_le_of_all_start_win {n k : ℕ}
    (h : ∀ wk q bk, Start n wk q bk → Win n k wk q bk) : a n ≤ k
```

- `a_le_of_rank_certificate` · line 556 · unverified · axioms unavailable

```lean
lemma a_le_of_rank_certificate (n k : ℕ) (rank : Position → ℕ)
    (policy : Position → (ℤ × ℤ) × (ℤ × ℤ))
    (hc : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → rankStep n rank policy p)
    (hb : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → rank p ≤ k) : a n ≤ k
```

- `rank_le_of_win` · line 577 · unverified · axioms unavailable

```lean
lemma rank_le_of_win (n : ℕ) (rank : Position → ℕ)
    (hc : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → lowerRankStep n rank p)
    {k : ℕ} {wk q bk : ℤ × ℤ} (hs : Start n wk q bk) (hw : Win n k wk q bk) :
    rank (wk,q,bk) ≤ k
```

- `a_eq_of_rank_certificates` · line 595 · unverified · axioms unavailable

```lean
lemma a_eq_of_rank_certificates (n t : ℕ) (rank : Position → ℕ)
    (policy : Position → (ℤ × ℤ) × (ℤ × ℤ))
    (hu : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → rankStep n rank policy p)
    (hl : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → lowerRankStep n rank p)
    (hb : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → rank p ≤ t)
    (he : ∃ wk q bk, Start n wk q bk ∧ rank (wk,q,bk) = t) : a n = t
```

- `mate_requires_close` · line 614 · unverified · axioms unavailable

```lean
lemma mate_requires_close {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hboard : OnBoard n bk) (ha : Attacked w q bk)
    (hno : ¬ ∃ b, BMove n w q bk b) :
    |w.1-bk.1| ≤ 2 ∧ |w.2-bk.2| ≤ 2
```

- `wmove_king_distance` · line 664 · unverified · axioms unavailable

```lean
lemma wmove_king_distance {n : ℕ} {wk q bk w r : ℤ × ℤ}
    (h : WMove n wk q bk w r) : |wk.1-w.1| ≤ 1 ∧ |wk.2-w.2| ≤ 1
```

- `win_requires_king_distance` · line 671 · unverified · axioms unavailable

```lean
lemma win_requires_king_distance {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hn : 2 ≤ n) (hboard : OnBoard n bk) (h : Win n k wk q bk) :
    |wk.1-bk.1| ≤ 2*(k : ℤ)+1 ∧ |wk.2-bk.2| ≤ 2*(k : ℤ)+1
```

- `apply_twice` · line 706 · unverified · axioms unavailable

```lean
lemma apply_twice (s : ℤ × ℤ) : f (f s) = s
```

- `wmove` · line 708 · unverified · axioms unavailable

```lean
lemma wmove (wk q bk w r : ℤ × ℤ) :
    WMove n (f wk) (f q) (f bk) (f w) (f r) ↔ WMove n wk q bk w r
```

- `bmove` · line 712 · unverified · axioms unavailable

```lean
lemma bmove (w q bk b : ℤ × ℤ) :
    BMove n (f w) (f q) (f bk) (f b) ↔ BMove n w q bk b
```

- `start` · line 716 · unverified · axioms unavailable

```lean
lemma start (w q b : ℤ × ℤ) :
    Start n (f w) (f q) (f b) ↔ Start n w q b
```

- `win_forward` · line 720 · unverified · axioms unavailable

```lean
lemma win_forward {k : ℕ} {wk q bk : ℤ × ℤ}
    (hw : Win n k wk q bk) : Win n k (f wk) (f q) (f bk)
```

- `win` · line 741 · unverified · axioms unavailable

```lean
lemma win (k : ℕ) (wk q bk : ℤ × ℤ) :
    Win n k (f wk) (f q) (f bk) ↔ Win n k wk q bk
```

- `swapInvolution` · line 750 · unverified · axioms unavailable

```lean
theorem swapInvolution (n : ℕ) : SquareInvolution n Prod.swap
```

- `reflectXInvolution` · line 762 · unverified · axioms unavailable

```lean
theorem reflectXInvolution (n : ℕ) : SquareInvolution n (reflectX n)
```

- `win_swap` · line 777 · unverified · axioms unavailable

```lean
lemma win_swap (n k : ℕ) (wk q bk : ℤ × ℤ) :
    Win n k wk.swap q.swap bk.swap ↔ Win n k wk q bk
```

- `win_reflectX` · line 781 · unverified · axioms unavailable

```lean
lemma win_reflectX (n k : ℕ) (wk q bk : ℤ × ℤ) :
    Win n k (reflectX n wk) (reflectX n q) (reflectX n bk) ↔ Win n k wk q bk
```

- `targetValue_step` · line 792 · unverified · axioms unavailable

```lean
lemma targetValue_step (n : ℕ) : targetValue (n+6) = targetValue n + 14
```

- `formula_of_six_step` · line 797 · unverified · axioms unavailable

```lean
lemma formula_of_six_step
    (hbase : ∀ n : ℕ, 25 ≤ n → n ≤ 30 → (a n : ℤ) = targetValue n)
    (hstep : ∀ n : ℕ, 25 ≤ n → a (n+6) = a n+14) :
    ∀ n : ℕ, 24 < n → (a n : ℤ) = targetValue n
```

- `cert3_0_0` · line 845 · unverified · axioms unavailable

```lean
lemma cert3_0_0 : ∀ b ∈ squares 3,
    Start 3 (0,0) (0,0) b →
    rankStep 3 rank3 policy3 ((0,0),(0,0),b) ∧
      rank3 ((0,0),(0,0),b) ≤ 3
```

- `cert3_0_1` · line 852 · unverified · axioms unavailable

```lean
lemma cert3_0_1 : ∀ b ∈ squares 3,
    Start 3 (0,0) (1,0) b →
    rankStep 3 rank3 policy3 ((0,0),(1,0),b) ∧
      rank3 ((0,0),(1,0),b) ≤ 3
```

- `cert3_0_2` · line 859 · unverified · axioms unavailable

```lean
lemma cert3_0_2 : ∀ b ∈ squares 3,
    Start 3 (0,0) (2,0) b →
    rankStep 3 rank3 policy3 ((0,0),(2,0),b) ∧
      rank3 ((0,0),(2,0),b) ≤ 3
```

- `cert3_0_3` · line 866 · unverified · axioms unavailable

```lean
lemma cert3_0_3 : ∀ b ∈ squares 3,
    Start 3 (0,0) (0,1) b →
    rankStep 3 rank3 policy3 ((0,0),(0,1),b) ∧
      rank3 ((0,0),(0,1),b) ≤ 3
```

- `cert3_0_4` · line 873 · unverified · axioms unavailable

```lean
lemma cert3_0_4 : ∀ b ∈ squares 3,
    Start 3 (0,0) (1,1) b →
    rankStep 3 rank3 policy3 ((0,0),(1,1),b) ∧
      rank3 ((0,0),(1,1),b) ≤ 3
```

- `cert3_0_5` · line 880 · unverified · axioms unavailable

```lean
lemma cert3_0_5 : ∀ b ∈ squares 3,
    Start 3 (0,0) (2,1) b →
    rankStep 3 rank3 policy3 ((0,0),(2,1),b) ∧
      rank3 ((0,0),(2,1),b) ≤ 3
```

- `cert3_0_6` · line 887 · unverified · axioms unavailable

```lean
lemma cert3_0_6 : ∀ b ∈ squares 3,
    Start 3 (0,0) (0,2) b →
    rankStep 3 rank3 policy3 ((0,0),(0,2),b) ∧
      rank3 ((0,0),(0,2),b) ≤ 3
```

- `cert3_0_7` · line 894 · unverified · axioms unavailable

```lean
lemma cert3_0_7 : ∀ b ∈ squares 3,
    Start 3 (0,0) (1,2) b →
    rankStep 3 rank3 policy3 ((0,0),(1,2),b) ∧
      rank3 ((0,0),(1,2),b) ≤ 3
```

- `cert3_0_8` · line 901 · unverified · axioms unavailable

```lean
lemma cert3_0_8 : ∀ b ∈ squares 3,
    Start 3 (0,0) (2,2) b →
    rankStep 3 rank3 policy3 ((0,0),(2,2),b) ∧
      rank3 ((0,0),(2,2),b) ≤ 3
```

- `cert3_1_0` · line 908 · unverified · axioms unavailable

```lean
lemma cert3_1_0 : ∀ b ∈ squares 3,
    Start 3 (1,0) (0,0) b →
    rankStep 3 rank3 policy3 ((1,0),(0,0),b) ∧
      rank3 ((1,0),(0,0),b) ≤ 3
```

- `cert3_1_1` · line 915 · unverified · axioms unavailable

```lean
lemma cert3_1_1 : ∀ b ∈ squares 3,
    Start 3 (1,0) (1,0) b →
    rankStep 3 rank3 policy3 ((1,0),(1,0),b) ∧
      rank3 ((1,0),(1,0),b) ≤ 3
```

- `cert3_1_2` · line 922 · unverified · axioms unavailable

```lean
lemma cert3_1_2 : ∀ b ∈ squares 3,
    Start 3 (1,0) (2,0) b →
    rankStep 3 rank3 policy3 ((1,0),(2,0),b) ∧
      rank3 ((1,0),(2,0),b) ≤ 3
```

- `cert3_1_3` · line 929 · unverified · axioms unavailable

```lean
lemma cert3_1_3 : ∀ b ∈ squares 3,
    Start 3 (1,0) (0,1) b →
    rankStep 3 rank3 policy3 ((1,0),(0,1),b) ∧
      rank3 ((1,0),(0,1),b) ≤ 3
```

- `cert3_1_4` · line 936 · unverified · axioms unavailable

```lean
lemma cert3_1_4 : ∀ b ∈ squares 3,
    Start 3 (1,0) (1,1) b →
    rankStep 3 rank3 policy3 ((1,0),(1,1),b) ∧
      rank3 ((1,0),(1,1),b) ≤ 3
```

- `cert3_1_5` · line 943 · unverified · axioms unavailable

```lean
lemma cert3_1_5 : ∀ b ∈ squares 3,
    Start 3 (1,0) (2,1) b →
    rankStep 3 rank3 policy3 ((1,0),(2,1),b) ∧
      rank3 ((1,0),(2,1),b) ≤ 3
```

- `cert3_1_6` · line 950 · unverified · axioms unavailable

```lean
lemma cert3_1_6 : ∀ b ∈ squares 3,
    Start 3 (1,0) (0,2) b →
    rankStep 3 rank3 policy3 ((1,0),(0,2),b) ∧
      rank3 ((1,0),(0,2),b) ≤ 3
```

- `cert3_1_7` · line 957 · unverified · axioms unavailable

```lean
lemma cert3_1_7 : ∀ b ∈ squares 3,
    Start 3 (1,0) (1,2) b →
    rankStep 3 rank3 policy3 ((1,0),(1,2),b) ∧
      rank3 ((1,0),(1,2),b) ≤ 3
```

- `cert3_1_8` · line 964 · unverified · axioms unavailable

```lean
lemma cert3_1_8 : ∀ b ∈ squares 3,
    Start 3 (1,0) (2,2) b →
    rankStep 3 rank3 policy3 ((1,0),(2,2),b) ∧
      rank3 ((1,0),(2,2),b) ≤ 3
```

- `cert3_2_0` · line 971 · unverified · axioms unavailable

```lean
lemma cert3_2_0 : ∀ b ∈ squares 3,
    Start 3 (2,0) (0,0) b →
    rankStep 3 rank3 policy3 ((2,0),(0,0),b) ∧
      rank3 ((2,0),(0,0),b) ≤ 3
```

- `cert3_2_1` · line 978 · unverified · axioms unavailable

```lean
lemma cert3_2_1 : ∀ b ∈ squares 3,
    Start 3 (2,0) (1,0) b →
    rankStep 3 rank3 policy3 ((2,0),(1,0),b) ∧
      rank3 ((2,0),(1,0),b) ≤ 3
```

- `cert3_2_2` · line 985 · unverified · axioms unavailable

```lean
lemma cert3_2_2 : ∀ b ∈ squares 3,
    Start 3 (2,0) (2,0) b →
    rankStep 3 rank3 policy3 ((2,0),(2,0),b) ∧
      rank3 ((2,0),(2,0),b) ≤ 3
```

- `cert3_2_3` · line 992 · unverified · axioms unavailable

```lean
lemma cert3_2_3 : ∀ b ∈ squares 3,
    Start 3 (2,0) (0,1) b →
    rankStep 3 rank3 policy3 ((2,0),(0,1),b) ∧
      rank3 ((2,0),(0,1),b) ≤ 3
```

- `cert3_2_4` · line 999 · unverified · axioms unavailable

```lean
lemma cert3_2_4 : ∀ b ∈ squares 3,
    Start 3 (2,0) (1,1) b →
    rankStep 3 rank3 policy3 ((2,0),(1,1),b) ∧
      rank3 ((2,0),(1,1),b) ≤ 3
```

- `cert3_2_5` · line 1006 · unverified · axioms unavailable

```lean
lemma cert3_2_5 : ∀ b ∈ squares 3,
    Start 3 (2,0) (2,1) b →
    rankStep 3 rank3 policy3 ((2,0),(2,1),b) ∧
      rank3 ((2,0),(2,1),b) ≤ 3
```

- `cert3_2_6` · line 1013 · unverified · axioms unavailable

```lean
lemma cert3_2_6 : ∀ b ∈ squares 3,
    Start 3 (2,0) (0,2) b →
    rankStep 3 rank3 policy3 ((2,0),(0,2),b) ∧
      rank3 ((2,0),(0,2),b) ≤ 3
```

- `cert3_2_7` · line 1020 · unverified · axioms unavailable

```lean
lemma cert3_2_7 : ∀ b ∈ squares 3,
    Start 3 (2,0) (1,2) b →
    rankStep 3 rank3 policy3 ((2,0),(1,2),b) ∧
      rank3 ((2,0),(1,2),b) ≤ 3
```

- `cert3_2_8` · line 1027 · unverified · axioms unavailable

```lean
lemma cert3_2_8 : ∀ b ∈ squares 3,
    Start 3 (2,0) (2,2) b →
    rankStep 3 rank3 policy3 ((2,0),(2,2),b) ∧
      rank3 ((2,0),(2,2),b) ≤ 3
```

- `cert3_3_0` · line 1034 · unverified · axioms unavailable

```lean
lemma cert3_3_0 : ∀ b ∈ squares 3,
    Start 3 (0,1) (0,0) b →
    rankStep 3 rank3 policy3 ((0,1),(0,0),b) ∧
      rank3 ((0,1),(0,0),b) ≤ 3
```

- `cert3_3_1` · line 1041 · unverified · axioms unavailable

```lean
lemma cert3_3_1 : ∀ b ∈ squares 3,
    Start 3 (0,1) (1,0) b →
    rankStep 3 rank3 policy3 ((0,1),(1,0),b) ∧
      rank3 ((0,1),(1,0),b) ≤ 3
```

- `cert3_3_2` · line 1048 · unverified · axioms unavailable

```lean
lemma cert3_3_2 : ∀ b ∈ squares 3,
    Start 3 (0,1) (2,0) b →
    rankStep 3 rank3 policy3 ((0,1),(2,0),b) ∧
      rank3 ((0,1),(2,0),b) ≤ 3
```

- `cert3_3_3` · line 1055 · unverified · axioms unavailable

```lean
lemma cert3_3_3 : ∀ b ∈ squares 3,
    Start 3 (0,1) (0,1) b →
    rankStep 3 rank3 policy3 ((0,1),(0,1),b) ∧
      rank3 ((0,1),(0,1),b) ≤ 3
```

- `cert3_3_4` · line 1062 · unverified · axioms unavailable

```lean
lemma cert3_3_4 : ∀ b ∈ squares 3,
    Start 3 (0,1) (1,1) b →
    rankStep 3 rank3 policy3 ((0,1),(1,1),b) ∧
      rank3 ((0,1),(1,1),b) ≤ 3
```

- `cert3_3_5` · line 1069 · unverified · axioms unavailable

```lean
lemma cert3_3_5 : ∀ b ∈ squares 3,
    Start 3 (0,1) (2,1) b →
    rankStep 3 rank3 policy3 ((0,1),(2,1),b) ∧
      rank3 ((0,1),(2,1),b) ≤ 3
```

- `cert3_3_6` · line 1076 · unverified · axioms unavailable

```lean
lemma cert3_3_6 : ∀ b ∈ squares 3,
    Start 3 (0,1) (0,2) b →
    rankStep 3 rank3 policy3 ((0,1),(0,2),b) ∧
      rank3 ((0,1),(0,2),b) ≤ 3
```

- `cert3_3_7` · line 1083 · unverified · axioms unavailable

```lean
lemma cert3_3_7 : ∀ b ∈ squares 3,
    Start 3 (0,1) (1,2) b →
    rankStep 3 rank3 policy3 ((0,1),(1,2),b) ∧
      rank3 ((0,1),(1,2),b) ≤ 3
```

- `cert3_3_8` · line 1090 · unverified · axioms unavailable

```lean
lemma cert3_3_8 : ∀ b ∈ squares 3,
    Start 3 (0,1) (2,2) b →
    rankStep 3 rank3 policy3 ((0,1),(2,2),b) ∧
      rank3 ((0,1),(2,2),b) ≤ 3
```

- `cert3_4_0` · line 1097 · unverified · axioms unavailable

```lean
lemma cert3_4_0 : ∀ b ∈ squares 3,
    Start 3 (1,1) (0,0) b →
    rankStep 3 rank3 policy3 ((1,1),(0,0),b) ∧
      rank3 ((1,1),(0,0),b) ≤ 3
```

- `cert3_4_1` · line 1104 · unverified · axioms unavailable

```lean
lemma cert3_4_1 : ∀ b ∈ squares 3,
    Start 3 (1,1) (1,0) b →
    rankStep 3 rank3 policy3 ((1,1),(1,0),b) ∧
      rank3 ((1,1),(1,0),b) ≤ 3
```

- `cert3_4_2` · line 1111 · unverified · axioms unavailable

```lean
lemma cert3_4_2 : ∀ b ∈ squares 3,
    Start 3 (1,1) (2,0) b →
    rankStep 3 rank3 policy3 ((1,1),(2,0),b) ∧
      rank3 ((1,1),(2,0),b) ≤ 3
```

- `cert3_4_3` · line 1118 · unverified · axioms unavailable

```lean
lemma cert3_4_3 : ∀ b ∈ squares 3,
    Start 3 (1,1) (0,1) b →
    rankStep 3 rank3 policy3 ((1,1),(0,1),b) ∧
      rank3 ((1,1),(0,1),b) ≤ 3
```

- `cert3_4_4` · line 1125 · unverified · axioms unavailable

```lean
lemma cert3_4_4 : ∀ b ∈ squares 3,
    Start 3 (1,1) (1,1) b →
    rankStep 3 rank3 policy3 ((1,1),(1,1),b) ∧
      rank3 ((1,1),(1,1),b) ≤ 3
```

- `cert3_4_5` · line 1132 · unverified · axioms unavailable

```lean
lemma cert3_4_5 : ∀ b ∈ squares 3,
    Start 3 (1,1) (2,1) b →
    rankStep 3 rank3 policy3 ((1,1),(2,1),b) ∧
      rank3 ((1,1),(2,1),b) ≤ 3
```

- `cert3_4_6` · line 1139 · unverified · axioms unavailable

```lean
lemma cert3_4_6 : ∀ b ∈ squares 3,
    Start 3 (1,1) (0,2) b →
    rankStep 3 rank3 policy3 ((1,1),(0,2),b) ∧
      rank3 ((1,1),(0,2),b) ≤ 3
```

- `cert3_4_7` · line 1146 · unverified · axioms unavailable

```lean
lemma cert3_4_7 : ∀ b ∈ squares 3,
    Start 3 (1,1) (1,2) b →
    rankStep 3 rank3 policy3 ((1,1),(1,2),b) ∧
      rank3 ((1,1),(1,2),b) ≤ 3
```

- `cert3_4_8` · line 1153 · unverified · axioms unavailable

```lean
lemma cert3_4_8 : ∀ b ∈ squares 3,
    Start 3 (1,1) (2,2) b →
    rankStep 3 rank3 policy3 ((1,1),(2,2),b) ∧
      rank3 ((1,1),(2,2),b) ≤ 3
```

- `cert3_5_0` · line 1160 · unverified · axioms unavailable

```lean
lemma cert3_5_0 : ∀ b ∈ squares 3,
    Start 3 (2,1) (0,0) b →
    rankStep 3 rank3 policy3 ((2,1),(0,0),b) ∧
      rank3 ((2,1),(0,0),b) ≤ 3
```

- `cert3_5_1` · line 1167 · unverified · axioms unavailable

```lean
lemma cert3_5_1 : ∀ b ∈ squares 3,
    Start 3 (2,1) (1,0) b →
    rankStep 3 rank3 policy3 ((2,1),(1,0),b) ∧
      rank3 ((2,1),(1,0),b) ≤ 3
```

- `cert3_5_2` · line 1174 · unverified · axioms unavailable

```lean
lemma cert3_5_2 : ∀ b ∈ squares 3,
    Start 3 (2,1) (2,0) b →
    rankStep 3 rank3 policy3 ((2,1),(2,0),b) ∧
      rank3 ((2,1),(2,0),b) ≤ 3
```

- `cert3_5_3` · line 1181 · unverified · axioms unavailable

```lean
lemma cert3_5_3 : ∀ b ∈ squares 3,
    Start 3 (2,1) (0,1) b →
    rankStep 3 rank3 policy3 ((2,1),(0,1),b) ∧
      rank3 ((2,1),(0,1),b) ≤ 3
```

- `cert3_5_4` · line 1188 · unverified · axioms unavailable

```lean
lemma cert3_5_4 : ∀ b ∈ squares 3,
    Start 3 (2,1) (1,1) b →
    rankStep 3 rank3 policy3 ((2,1),(1,1),b) ∧
      rank3 ((2,1),(1,1),b) ≤ 3
```

- `cert3_5_5` · line 1195 · unverified · axioms unavailable

```lean
lemma cert3_5_5 : ∀ b ∈ squares 3,
    Start 3 (2,1) (2,1) b →
    rankStep 3 rank3 policy3 ((2,1),(2,1),b) ∧
      rank3 ((2,1),(2,1),b) ≤ 3
```

- `cert3_5_6` · line 1202 · unverified · axioms unavailable

```lean
lemma cert3_5_6 : ∀ b ∈ squares 3,
    Start 3 (2,1) (0,2) b →
    rankStep 3 rank3 policy3 ((2,1),(0,2),b) ∧
      rank3 ((2,1),(0,2),b) ≤ 3
```

- `cert3_5_7` · line 1209 · unverified · axioms unavailable

```lean
lemma cert3_5_7 : ∀ b ∈ squares 3,
    Start 3 (2,1) (1,2) b →
    rankStep 3 rank3 policy3 ((2,1),(1,2),b) ∧
      rank3 ((2,1),(1,2),b) ≤ 3
```

- `cert3_5_8` · line 1216 · unverified · axioms unavailable

```lean
lemma cert3_5_8 : ∀ b ∈ squares 3,
    Start 3 (2,1) (2,2) b →
    rankStep 3 rank3 policy3 ((2,1),(2,2),b) ∧
      rank3 ((2,1),(2,2),b) ≤ 3
```

- `cert3_6_0` · line 1223 · unverified · axioms unavailable

```lean
lemma cert3_6_0 : ∀ b ∈ squares 3,
    Start 3 (0,2) (0,0) b →
    rankStep 3 rank3 policy3 ((0,2),(0,0),b) ∧
      rank3 ((0,2),(0,0),b) ≤ 3
```

- `cert3_6_1` · line 1230 · unverified · axioms unavailable

```lean
lemma cert3_6_1 : ∀ b ∈ squares 3,
    Start 3 (0,2) (1,0) b →
    rankStep 3 rank3 policy3 ((0,2),(1,0),b) ∧
      rank3 ((0,2),(1,0),b) ≤ 3
```

- `cert3_6_2` · line 1237 · unverified · axioms unavailable

```lean
lemma cert3_6_2 : ∀ b ∈ squares 3,
    Start 3 (0,2) (2,0) b →
    rankStep 3 rank3 policy3 ((0,2),(2,0),b) ∧
      rank3 ((0,2),(2,0),b) ≤ 3
```

- `cert3_6_3` · line 1244 · unverified · axioms unavailable

```lean
lemma cert3_6_3 : ∀ b ∈ squares 3,
    Start 3 (0,2) (0,1) b →
    rankStep 3 rank3 policy3 ((0,2),(0,1),b) ∧
      rank3 ((0,2),(0,1),b) ≤ 3
```

- `cert3_6_4` · line 1251 · unverified · axioms unavailable

```lean
lemma cert3_6_4 : ∀ b ∈ squares 3,
    Start 3 (0,2) (1,1) b →
    rankStep 3 rank3 policy3 ((0,2),(1,1),b) ∧
      rank3 ((0,2),(1,1),b) ≤ 3
```

- `cert3_6_5` · line 1258 · unverified · axioms unavailable

```lean
lemma cert3_6_5 : ∀ b ∈ squares 3,
    Start 3 (0,2) (2,1) b →
    rankStep 3 rank3 policy3 ((0,2),(2,1),b) ∧
      rank3 ((0,2),(2,1),b) ≤ 3
```

- `cert3_6_6` · line 1265 · unverified · axioms unavailable

```lean
lemma cert3_6_6 : ∀ b ∈ squares 3,
    Start 3 (0,2) (0,2) b →
    rankStep 3 rank3 policy3 ((0,2),(0,2),b) ∧
      rank3 ((0,2),(0,2),b) ≤ 3
```

- `cert3_6_7` · line 1272 · unverified · axioms unavailable

```lean
lemma cert3_6_7 : ∀ b ∈ squares 3,
    Start 3 (0,2) (1,2) b →
    rankStep 3 rank3 policy3 ((0,2),(1,2),b) ∧
      rank3 ((0,2),(1,2),b) ≤ 3
```

- `cert3_6_8` · line 1279 · unverified · axioms unavailable

```lean
lemma cert3_6_8 : ∀ b ∈ squares 3,
    Start 3 (0,2) (2,2) b →
    rankStep 3 rank3 policy3 ((0,2),(2,2),b) ∧
      rank3 ((0,2),(2,2),b) ≤ 3
```

- `cert3_7_0` · line 1286 · unverified · axioms unavailable

```lean
lemma cert3_7_0 : ∀ b ∈ squares 3,
    Start 3 (1,2) (0,0) b →
    rankStep 3 rank3 policy3 ((1,2),(0,0),b) ∧
      rank3 ((1,2),(0,0),b) ≤ 3
```

- `cert3_7_1` · line 1293 · unverified · axioms unavailable

```lean
lemma cert3_7_1 : ∀ b ∈ squares 3,
    Start 3 (1,2) (1,0) b →
    rankStep 3 rank3 policy3 ((1,2),(1,0),b) ∧
      rank3 ((1,2),(1,0),b) ≤ 3
```

- `cert3_7_2` · line 1300 · unverified · axioms unavailable

```lean
lemma cert3_7_2 : ∀ b ∈ squares 3,
    Start 3 (1,2) (2,0) b →
    rankStep 3 rank3 policy3 ((1,2),(2,0),b) ∧
      rank3 ((1,2),(2,0),b) ≤ 3
```

- `cert3_7_3` · line 1307 · unverified · axioms unavailable

```lean
lemma cert3_7_3 : ∀ b ∈ squares 3,
    Start 3 (1,2) (0,1) b →
    rankStep 3 rank3 policy3 ((1,2),(0,1),b) ∧
      rank3 ((1,2),(0,1),b) ≤ 3
```

- `cert3_7_4` · line 1314 · unverified · axioms unavailable

```lean
lemma cert3_7_4 : ∀ b ∈ squares 3,
    Start 3 (1,2) (1,1) b →
    rankStep 3 rank3 policy3 ((1,2),(1,1),b) ∧
      rank3 ((1,2),(1,1),b) ≤ 3
```

- `cert3_7_5` · line 1321 · unverified · axioms unavailable

```lean
lemma cert3_7_5 : ∀ b ∈ squares 3,
    Start 3 (1,2) (2,1) b →
    rankStep 3 rank3 policy3 ((1,2),(2,1),b) ∧
      rank3 ((1,2),(2,1),b) ≤ 3
```

- `cert3_7_6` · line 1328 · unverified · axioms unavailable

```lean
lemma cert3_7_6 : ∀ b ∈ squares 3,
    Start 3 (1,2) (0,2) b →
    rankStep 3 rank3 policy3 ((1,2),(0,2),b) ∧
      rank3 ((1,2),(0,2),b) ≤ 3
```

- `cert3_7_7` · line 1335 · unverified · axioms unavailable

```lean
lemma cert3_7_7 : ∀ b ∈ squares 3,
    Start 3 (1,2) (1,2) b →
    rankStep 3 rank3 policy3 ((1,2),(1,2),b) ∧
      rank3 ((1,2),(1,2),b) ≤ 3
```

- `cert3_7_8` · line 1342 · unverified · axioms unavailable

```lean
lemma cert3_7_8 : ∀ b ∈ squares 3,
    Start 3 (1,2) (2,2) b →
    rankStep 3 rank3 policy3 ((1,2),(2,2),b) ∧
      rank3 ((1,2),(2,2),b) ≤ 3
```

- `cert3_8_0` · line 1349 · unverified · axioms unavailable

```lean
lemma cert3_8_0 : ∀ b ∈ squares 3,
    Start 3 (2,2) (0,0) b →
    rankStep 3 rank3 policy3 ((2,2),(0,0),b) ∧
      rank3 ((2,2),(0,0),b) ≤ 3
```

- `cert3_8_1` · line 1356 · unverified · axioms unavailable

```lean
lemma cert3_8_1 : ∀ b ∈ squares 3,
    Start 3 (2,2) (1,0) b →
    rankStep 3 rank3 policy3 ((2,2),(1,0),b) ∧
      rank3 ((2,2),(1,0),b) ≤ 3
```

- `cert3_8_2` · line 1363 · unverified · axioms unavailable

```lean
lemma cert3_8_2 : ∀ b ∈ squares 3,
    Start 3 (2,2) (2,0) b →
    rankStep 3 rank3 policy3 ((2,2),(2,0),b) ∧
      rank3 ((2,2),(2,0),b) ≤ 3
```

- `cert3_8_3` · line 1370 · unverified · axioms unavailable

```lean
lemma cert3_8_3 : ∀ b ∈ squares 3,
    Start 3 (2,2) (0,1) b →
    rankStep 3 rank3 policy3 ((2,2),(0,1),b) ∧
      rank3 ((2,2),(0,1),b) ≤ 3
```

- `cert3_8_4` · line 1377 · unverified · axioms unavailable

```lean
lemma cert3_8_4 : ∀ b ∈ squares 3,
    Start 3 (2,2) (1,1) b →
    rankStep 3 rank3 policy3 ((2,2),(1,1),b) ∧
      rank3 ((2,2),(1,1),b) ≤ 3
```

- `cert3_8_5` · line 1384 · unverified · axioms unavailable

```lean
lemma cert3_8_5 : ∀ b ∈ squares 3,
    Start 3 (2,2) (2,1) b →
    rankStep 3 rank3 policy3 ((2,2),(2,1),b) ∧
      rank3 ((2,2),(2,1),b) ≤ 3
```

- `cert3_8_6` · line 1391 · unverified · axioms unavailable

```lean
lemma cert3_8_6 : ∀ b ∈ squares 3,
    Start 3 (2,2) (0,2) b →
    rankStep 3 rank3 policy3 ((2,2),(0,2),b) ∧
      rank3 ((2,2),(0,2),b) ≤ 3
```

- `cert3_8_7` · line 1398 · unverified · axioms unavailable

```lean
lemma cert3_8_7 : ∀ b ∈ squares 3,
    Start 3 (2,2) (1,2) b →
    rankStep 3 rank3 policy3 ((2,2),(1,2),b) ∧
      rank3 ((2,2),(1,2),b) ≤ 3
```

- `cert3_8_8` · line 1405 · unverified · axioms unavailable

```lean
lemma cert3_8_8 : ∀ b ∈ squares 3,
    Start 3 (2,2) (2,2) b →
    rankStep 3 rank3 policy3 ((2,2),(2,2),b) ∧
      rank3 ((2,2),(2,2),b) ≤ 3
```

- `rank3_certificate` · line 1411 · unverified · axioms unavailable

```lean
lemma rank3_certificate : ∀ p ∈ positions 3, Start 3 p.1 p.2.1 p.2.2 →
    rankStep 3 rank3 policy3 p ∧ rank3 p ≤ 3
```

- `a_three_le` · line 1503 · unverified · axioms unavailable

```lean
lemma a_three_le : a 3 ≤ 3
```

- `lower_three_check` · line 1510 · unverified · axioms unavailable

```lean
lemma lower_three_check : winCheck 3 2 ((0,0),(1,0),(0,2)) = false
```

- `lower_three_start` · line 1512 · unverified · axioms unavailable

```lean
lemma lower_three_start : Start 3 (0,0) (1,0) (0,2)
```

- `lower_three_not_win` · line 1514 · unverified · axioms unavailable

```lean
lemma lower_three_not_win : ¬ Win 3 2 (0,0) (1,0) (0,2)
```

- `a_three` · line 1523 · unverified · axioms unavailable

```lean
lemma a_three : a 3 = 3
```

- `mate_requires_edge` · line 1538 · unverified · axioms unavailable

```lean
lemma mate_requires_edge {n : ℕ} {w q bk : ℤ × ℤ}
    (hboard : OnBoard n bk) (hsep : ¬ (|w.1-bk.1| ≤ 1 ∧ |w.2-bk.2| ≤ 1))
    (ha : Attacked w q bk) (hno : ¬ ∃ b, BMove n w q bk b) :
    bk.1 = 0 ∨ bk.1 = n-1 ∨ bk.2 = 0 ∨ bk.2 = n-1
```

- `wmove_kings_separated` · line 1579 · unverified · axioms unavailable

```lean
lemma wmove_kings_separated {n : ℕ} {wk q bk w r : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : WMove n wk q bk w r) :
    ¬ (|w.1-bk.1| ≤ 1 ∧ |w.2-bk.2| ≤ 1)
```

- `interior_not_win` · line 1587 · unverified · axioms unavailable

```lean
lemma interior_not_win {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk)
    (hinterior : (k : ℤ) ≤ bk.1 ∧ bk.1 < n-k ∧
      (k : ℤ) ≤ bk.2 ∧ bk.2 < n-k) : ¬ Win n k wk q bk
```

- `strip_black` · line 1614 · unverified · axioms unavailable

```lean
lemma strip_black {n : ℕ} {y z x t : ℤ} {b : ℤ × ℤ}
    (hx : 0 ≤ x ∧ x ≤ 1) (ht : t ≤ y-2) (hz : y-1 ≤ z)
    (h : BMove n (1,y) (2,z) (x,t) b) :
    0 ≤ b.1 ∧ b.1 ≤ 1 ∧ b.2 ≤ y-2 ∧ b ≠ (2,z)
```

- `strip_checked_black` · line 1623 · unverified · axioms unavailable

```lean
lemma strip_checked_black {n : ℕ} {y : ℤ} {b : ℤ × ℤ}
    (h : BMove n (1,y) (2,y-2) (0,y-2) b) :
    0 ≤ b.1 ∧ b.1 ≤ 1 ∧ b.2 ≤ y-3 ∧ b ≠ (2,y-2)
```

- `strip_king_move` · line 1631 · unverified · axioms unavailable

```lean
lemma strip_king_move {n : ℕ} {y z x t : ℤ}
    (hn : 3 ≤ n) (hy : 3 ≤ y ∧ y < n)
    (hx : 0 ≤ x ∧ x ≤ 1) (ht : t ≤ y-3) :
    WMove n (1,y) (2,z) (x,t) (1,y-1) (2,z)
```

- `strip_rook_move` · line 1639 · unverified · axioms unavailable

```lean
lemma strip_rook_move {n : ℕ} {y z z' x t : ℤ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hz' : 0 ≤ z' ∧ z' < n) (hn : 3 ≤ n)
    (hne : z' ≠ z) :
    WMove n (1,y) (2,z) (x,t) (1,y) (2,z')
```

- `strip_has_reply` · line 1648 · unverified · axioms unavailable

```lean
lemma strip_has_reply {n : ℕ} {y z x t : ℤ}
    (hn : 3 ≤ n) (hy : 2 ≤ y) (hx : 0 ≤ x ∧ x ≤ 1)
    (ht : 0 ≤ t ∧ t ≤ y-2 ∧ t < n) (hz : y-1 ≤ z) :
    ∃ b, BMove n (1,y) (2,z) (x,t) b
```

- `strip_win` · line 1658 · unverified · axioms unavailable

```lean
lemma strip_win (n Y : ℕ) (hn : 3 ≤ n) (hy : 2 ≤ Y ∧ Y < n)
    (z x t : ℤ) (hz : (Y:ℤ)-1 ≤ z ∧ z < n)
    (hx : 0 ≤ x ∧ x ≤ 1) (ht : 0 ≤ t ∧ t ≤ (Y:ℤ)-2) :
    Win n (3*Y-4) (1,Y) (2,z) (x,t)
```

- `bottom_reply` · line 1729 · unverified · axioms unavailable

```lean
lemma bottom_reply {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hboard : OnBoard n bk) (hb : bk.2 = 0 ∨ bk.2 = 1) (hw : 3 ≤ w.2) :
    ∃ b, BMove n w q bk b ∧ (b.2 = 0 ∨ b.2 = 1)
```

- `bottom_not_win` · line 1748 · unverified · axioms unavailable

```lean
lemma bottom_not_win {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hboard : OnBoard n bk) (hb : bk.2 = 0 ∨ bk.2 = 1)
    (hfar : (k:ℤ)+3 ≤ wk.2) : ¬ Win n k wk q bk
```

- `linear_lower_bound` · line 1766 · unverified · axioms unavailable

```lean
lemma linear_lower_bound {n : ℕ} (hn : 3 ≤ n) : n-3 ≤ a n
```

- `horizontal_mate_near` · line 1795 · unverified · axioms unavailable

```lean
lemma horizontal_mate_near {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hb : OnBoard n bk) (hx : q.1 ≠ bk.1) (hy : q.2 = bk.2)
    (hno : ¬ ∃ b, BMove n w q bk b) : |w.1-bk.1| ≤ 1
```

- `vertical_mate_near` · line 1810 · unverified · axioms unavailable

```lean
lemma vertical_mate_near {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hb : OnBoard n bk) (hx : q.1 = bk.1) (hy : q.2 ≠ bk.2)
    (hno : ¬ ∃ b, BMove n w q bk b) : |w.2-bk.2| ≤ 1
```

- `mate_keeps_king` · line 1825 · unverified · axioms unavailable

```lean
lemma mate_keeps_king {n : ℕ} {wk q bk w r : ℤ × ℤ} (hn : 2 ≤ n)
    (hs : Start n wk q bk) (hm : WMove n wk q bk w r)
    (ha : Attacked w r bk) (hno : ¬ ∃ b, BMove n w r bk b) : w = wk
```

- `bottom_not_win_sharp` · line 1850 · unverified · axioms unavailable

```lean
lemma bottom_not_win_sharp {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hs : Start n wk q bk) (hb : bk.2 = 0 ∨ bk.2 = 1)
    (hfar : (k:ℤ)+2 ≤ wk.2) : ¬ Win n k wk q bk
```

- `linear_lower_bound_sharp` · line 1880 · unverified · axioms unavailable

```lean
lemma linear_lower_bound_sharp {n : ℕ} (hn : 3 ≤ n) : n-2 ≤ a n
```

- `row_strip_reply` · line 1910 · unverified · axioms unavailable

```lean
lemma row_strip_reply {n : ℕ} {w q bk : ℤ × ℤ} {lo : ℤ} (hn : 2 ≤ n)
    (hrows : 0 ≤ lo ∧ lo+1 < n) (hboard : OnBoard n bk) (hb : bk.2 = lo ∨ bk.2 = lo+1) (hw : lo+3 ≤ w.2) :
    ∃ b, BMove n w q bk b ∧ (b.2 = lo ∨ b.2 = lo+1)
```

- `row_strip_not_win` · line 1930 · unverified · axioms unavailable

```lean
lemma row_strip_not_win {n k : ℕ} {wk q bk : ℤ × ℤ} {lo : ℤ} (hn : 2 ≤ n)
    (hrows : 0 ≤ lo ∧ lo+1 < n) (hs : Start n wk q bk) (hb : bk.2 = lo ∨ bk.2 = lo+1)
    (hfar : lo+(k:ℤ)+2 ≤ wk.2) : ¬ Win n k wk q bk
```

- `win_king_y_bound` · line 1961 · unverified · axioms unavailable

```lean
lemma win_king_y_bound {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hs : Start n wk q bk) (hw : Win n k wk q bk) : wk.2-bk.2 ≤ (k:ℤ)+1
```

- `reflectYInvolution` · line 1976 · unverified · axioms unavailable

```lean
lemma reflectYInvolution (n : ℕ) : SquareInvolution n (reflectY n)
```

- `win_requires_king_distance_sharp` · line 1982 · unverified · axioms unavailable

```lean
lemma win_requires_king_distance_sharp {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hs : Start n wk q bk) (hw : Win n k wk q bk) :
    |wk.1-bk.1| ≤ (k:ℤ)+1 ∧ |wk.2-bk.2| ≤ (k:ℤ)+1
```

- `tile_reply` · line 2004 · unverified · axioms unavailable

```lean
lemma tile_reply {n : ℕ} {w q bk : ℤ × ℤ} {x y : ℤ}
    (htile : 0 ≤ x ∧ x+1 < n ∧ 0 ≤ y ∧ y+1 < n)
    (hb : (bk.1 = x ∨ bk.1 = x+1) ∧ (bk.2 = y ∨ bk.2 = y+1))
    (hw : y+3 ≤ w.2) :
    ∃ b, BMove n w q bk b ∧
      (b.1 = x ∨ b.1 = x+1) ∧ (b.2 = y ∨ b.2 = y+1)
```

- `tile_not_win` · line 2021 · unverified · axioms unavailable

```lean
lemma tile_not_win {n k m : ℕ} {wk q bk : ℤ × ℤ} {x y : ℤ}
    (htile : (m:ℤ) ≤ x ∧ x+1 < n-m ∧ (m:ℤ) ≤ y ∧ y+1 < n-m)
    (hs : Start n wk q bk)
    (hb : (bk.1 = x ∨ bk.1 = x+1) ∧ (bk.2 = y ∨ bk.2 = y+1))
    (hfar : y+(k:ℤ)-m+3 ≤ wk.2) : ¬ Win n k wk q bk
```

### [`tile.lean`](lean/unverified/tile.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a225552`

- `tile_reply` · line 5 · unverified · axioms unavailable

```lean
lemma tile_reply {n : ℕ} {w q bk : ℤ × ℤ} {x y : ℤ}
    (htile : 0 ≤ x ∧ x+1 < n ∧ 0 ≤ y ∧ y+1 < n)
    (hb : (bk.1 = x ∨ bk.1 = x+1) ∧ (bk.2 = y ∨ bk.2 = y+1))
    (hw : y+3 ≤ w.2) :
    ∃ b, BMove n w q bk b ∧
      (b.1 = x ∨ b.1 = x+1) ∧ (b.2 = y ∨ b.2 = y+1)
```

- `tile_not_win` · line 46 · unverified · axioms unavailable

```lean
lemma tile_not_win {n k m : ℕ} {wk q bk : ℤ × ℤ} {x y : ℤ}
    (htile : (m:ℤ) ≤ x ∧ x+1 < n-m ∧ (m:ℤ) ≤ y ∧ y+1 < n-m)
    (hs : Start n wk q bk)
    (hb : (bk.1 = x ∨ bk.1 = x+1) ∧ (bk.2 = y ∨ bk.2 = y+1))
    (hfar : y+(k:ℤ)-m+3 ≤ wk.2) : ¬ Win n k wk q bk
```

- `win_king_y_margin` · line 67 · unverified · axioms unavailable

```lean
lemma win_king_y_margin {n k m : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : Win n k wk q bk)
    (hmargin : (m:ℤ)+1 ≤ bk.1 ∧ bk.1 < n-m ∧
      (m:ℤ)+1 ≤ bk.2 ∧ bk.2 < n-m) :
    wk.2-bk.2+m ≤ (k:ℤ)+1
```

- `win_requires_king_distance_margin` · line 76 · unverified · axioms unavailable

```lean
lemma win_requires_king_distance_margin {n k m : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : Win n k wk q bk)
    (hmargin : (m:ℤ)+1 ≤ bk.1 ∧ bk.1 < n-m-1 ∧
      (m:ℤ)+1 ≤ bk.2 ∧ bk.2 < n-m-1) :
    |wk.1-bk.1|+m ≤ (k:ℤ)+1 ∧ |wk.2-bk.2|+m ≤ (k:ℤ)+1
```

### [`twelve-test.lean`](lean/twelve-test.lean)

**verified.**

- `OMA.A225552Work.onBoard_finite` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.onBoard_finite (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.Finite
```

- `OMA.A225552Work.least_lengths_subsingleton` · line 13 · verified · axioms `propext`

```lean
OMA.A225552Work.least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
  {k | IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k}.Subsingleton
```

- `OMA.A225552Work.lengths_finite` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_finite (n : ℕ) : (OMA.A225552Work.lengths n).Finite
```

- `OMA.A225552Work.lengths_bddAbove` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_bddAbove (n : ℕ) : BddAbove (OMA.A225552Work.lengths n)
```

- `OMA.A225552Work.least_length_le_a` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k) : k ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained {n : ℕ} (h : (OMA.A225552Work.lengths n).Nonempty) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.reach_aligned` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (h : OMA.S_oeis_a225552.Reach blk q s) :
  q.1 = s.1 ∨ q.2 = s.2
```

- `OMA.A225552Work.mate_one_start` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_start {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Start n (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_win` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_win {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Win n 1 (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_least` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_least {n : ℕ} (hn : 3 ≤ n) : IsLeast {j | OMA.S_oeis_a225552.Win n j (1, 2) (2, 1) (0, 0)} 1
```

- `OMA.A225552Work.one_le_a` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained_of_three_le` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.kAdj_symm` · line 112 · verified · axioms `propext`

```lean
OMA.A225552Work.kAdj_symm {u v : ℤ × ℤ} (h : OMA.S_oeis_a225552.KAdj u v) : OMA.S_oeis_a225552.KAdj v u
```

- `OMA.A225552Work.start_after_moves` · line 116 · verified · axioms `propext`

```lean
OMA.A225552Work.start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk wk' q') (hb : OMA.S_oeis_a225552.BMove n wk' q' bk b) (hc : b ≠ q') :
  OMA.S_oeis_a225552.Start n wk' q' b
```

- `OMA.A225552Work.win_succ` · line 135 · verified · axioms `propext`

```lean
OMA.A225552Work.win_succ {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  OMA.S_oeis_a225552.Win n (k + 1) wk q bk
```

- `OMA.A225552Work.win_of_le` · line 145 · verified · axioms `propext`

```lean
OMA.A225552Work.win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ} (hij : i ≤ j) (h : OMA.S_oeis_a225552.Win n i wk q bk) :
  OMA.S_oeis_a225552.Win n j wk q bk
```

- `OMA.A225552Work.least_of_win_not_prev` · line 151 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n (k + 1) wk q bk)
  (hprev : ¬OMA.S_oeis_a225552.Win n k wk q bk) : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 1)
```

- `OMA.A225552Work.previous_length` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.previous_length {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 2)) :
  ∃ w r b, OMA.S_oeis_a225552.Start n w r b ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j w r b} (k + 1)
```

- `OMA.A225552Work.lengths_no_gaps` · line 178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_no_gaps {n k j : ℕ} (hk : k ∈ OMA.A225552Work.lengths n) (hj : 1 ≤ j) (hjk : j ≤ k) :
  j ∈ OMA.A225552Work.lengths n
```

- `OMA.A225552Work.lengths_eq_interval` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
  OMA.A225552Work.lengths n = Set.Icc 1 (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.boardTriples_finite` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_finite (n : ℕ) : (OMA.A225552Work.boardTriples n).Finite
```

- `OMA.A225552Work.lengths_subset_depth_image` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_subset_depth_image (n : ℕ) :
  OMA.A225552Work.lengths n ⊆ OMA.A225552Work.depth n '' OMA.A225552Work.boardTriples n
```

- `OMA.A225552Work.board_ncard` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.board_ncard (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.ncard = n ^ 2
```

- `OMA.A225552Work.boardTriples_ncard` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_ncard (n : ℕ) : (OMA.A225552Work.boardTriples n).ncard = n ^ 6
```

- `OMA.A225552Work.a_le_board_count` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_board_count {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.a n ≤ n ^ 6
```

- `OMA.A225552Work.targetValue_step` · line 252 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.targetValue_step (n : ℕ) : OMA.A225552Work.targetValue (n + 6) = OMA.A225552Work.targetValue n + 14
```

- `OMA.A225552Work.formula_of_six_step` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.formula_of_six_step
  (hbase : ∀ (n : ℕ), 25 ≤ n → n ≤ 30 → ↑(OMA.S_oeis_a225552.a n) = OMA.A225552Work.targetValue n)
  (hstep : ∀ (n : ℕ), 25 ≤ n → OMA.S_oeis_a225552.a (n + 6) = OMA.S_oeis_a225552.a n + 14) (n : ℕ) :
  24 < n → ↑(OMA.S_oeis_a225552.a n) = OMA.A225552Work.targetValue n
```

- `OMA.A225552Work.targetValue_twelve_step` · line 282 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.targetValue_twelve_step (n : ℕ) :
  OMA.A225552Work.targetValue (n + 12) = OMA.A225552Work.targetValue n + 28
```

- `OMA.A225552Work.formula_of_twelve_step` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.formula_of_twelve_step
  (hbase : ∀ (n : ℕ), 25 ≤ n → n ≤ 36 → ↑(OMA.S_oeis_a225552.a n) = OMA.A225552Work.targetValue n)
  (hstep : ∀ (n : ℕ), 25 ≤ n → OMA.S_oeis_a225552.a (n + 12) = OMA.S_oeis_a225552.a n + 28) (n : ℕ) :
  24 < n → ↑(OMA.S_oeis_a225552.a n) = OMA.A225552Work.targetValue n
```

- `OMA.A225552Work.a_le_of_depth_compression` · line 308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_of_depth_compression {n m c : ℕ} (hn : 3 ≤ n)
  (hc :
    ∀ (wk q bk : ℤ × ℤ) (k : ℕ),
      OMA.S_oeis_a225552.Start n wk q bk →
        IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k →
          ∃ w r b j, OMA.S_oeis_a225552.Start m w r b ∧ IsLeast {i | OMA.S_oeis_a225552.Win m i w r b} j ∧ k ≤ j + c) :
  OMA.S_oeis_a225552.a n ≤ OMA.S_oeis_a225552.a m + c
```

### [`twelve.lean`](lean/unverified/twelve.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a225552`

- `targetValue_twelve_step` · line 4 · unverified · axioms unavailable

```lean
lemma targetValue_twelve_step (n : ℕ) : targetValue (n+12) = targetValue n + 28
```

- `formula_of_twelve_step` · line 9 · unverified · axioms unavailable

```lean
lemma formula_of_twelve_step
    (hbase : ∀ n : ℕ, 25 ≤ n → n ≤ 36 → (a n : ℤ) = targetValue n)
    (hstep : ∀ n : ℕ, 25 ≤ n → a (n+12) = a n+28) :
    ∀ n : ℕ, 24 < n → (a n : ℤ) = targetValue n
```

- `a_le_of_depth_compression` · line 30 · unverified · axioms unavailable

```lean
lemma a_le_of_depth_compression {n m c : ℕ} (hn : 3 ≤ n)
    (hc : ∀ wk q bk k, Start n wk q bk → IsLeast {j | Win n j wk q bk} k →
      ∃ w r b j, Start m w r b ∧ IsLeast {i | Win m i w r b} j ∧ k ≤ j+c) :
    a n ≤ a m+c
```

### [`witness-test.lean`](lean/witness-test.lean)

**verified.**

- `OMA.A225552Work.onBoard_finite` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.onBoard_finite (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.Finite
```

- `OMA.A225552Work.least_lengths_subsingleton` · line 13 · verified · axioms `propext`

```lean
OMA.A225552Work.least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
  {k | IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k}.Subsingleton
```

- `OMA.A225552Work.lengths_finite` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_finite (n : ℕ) : (OMA.A225552Work.lengths n).Finite
```

- `OMA.A225552Work.lengths_bddAbove` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_bddAbove (n : ℕ) : BddAbove (OMA.A225552Work.lengths n)
```

- `OMA.A225552Work.least_length_le_a` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} k) : k ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained {n : ℕ} (h : (OMA.A225552Work.lengths n).Nonempty) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.reach_aligned` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (h : OMA.S_oeis_a225552.Reach blk q s) :
  q.1 = s.1 ∨ q.2 = s.2
```

- `OMA.A225552Work.mate_one_start` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_start {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Start n (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_win` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_win {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.Win n 1 (1, 2) (2, 1) (0, 0)
```

- `OMA.A225552Work.mate_one_least` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.mate_one_least {n : ℕ} (hn : 3 ≤ n) : IsLeast {j | OMA.S_oeis_a225552.Win n j (1, 2) (2, 1) (0, 0)} 1
```

- `OMA.A225552Work.one_le_a` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ OMA.S_oeis_a225552.a n
```

- `OMA.A225552Work.a_attained_of_three_le` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
  ∃ wk q bk,
    OMA.S_oeis_a225552.Start n wk q bk ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.kAdj_symm` · line 112 · verified · axioms `propext`

```lean
OMA.A225552Work.kAdj_symm {u v : ℤ × ℤ} (h : OMA.S_oeis_a225552.KAdj u v) : OMA.S_oeis_a225552.KAdj v u
```

- `OMA.A225552Work.start_after_moves` · line 116 · verified · axioms `propext`

```lean
OMA.A225552Work.start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hw : OMA.S_oeis_a225552.WMove n wk q bk wk' q') (hb : OMA.S_oeis_a225552.BMove n wk' q' bk b) (hc : b ≠ q') :
  OMA.S_oeis_a225552.Start n wk' q' b
```

- `OMA.A225552Work.win_succ` · line 135 · verified · axioms `propext`

```lean
OMA.A225552Work.win_succ {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n k wk q bk) :
  OMA.S_oeis_a225552.Win n (k + 1) wk q bk
```

- `OMA.A225552Work.win_of_le` · line 145 · verified · axioms `propext`

```lean
OMA.A225552Work.win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ} (hij : i ≤ j) (h : OMA.S_oeis_a225552.Win n i wk q bk) :
  OMA.S_oeis_a225552.Win n j wk q bk
```

- `OMA.A225552Work.least_of_win_not_prev` · line 151 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ} (h : OMA.S_oeis_a225552.Win n (k + 1) wk q bk)
  (hprev : ¬OMA.S_oeis_a225552.Win n k wk q bk) : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 1)
```

- `OMA.A225552Work.previous_length` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.previous_length {n k : ℕ} {wk q bk : ℤ × ℤ} (hs : OMA.S_oeis_a225552.Start n wk q bk)
  (hk : IsLeast {j | OMA.S_oeis_a225552.Win n j wk q bk} (k + 2)) :
  ∃ w r b, OMA.S_oeis_a225552.Start n w r b ∧ IsLeast {j | OMA.S_oeis_a225552.Win n j w r b} (k + 1)
```

- `OMA.A225552Work.lengths_no_gaps` · line 178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_no_gaps {n k j : ℕ} (hk : k ∈ OMA.A225552Work.lengths n) (hj : 1 ≤ j) (hjk : j ≤ k) :
  j ∈ OMA.A225552Work.lengths n
```

- `OMA.A225552Work.lengths_eq_interval` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
  OMA.A225552Work.lengths n = Set.Icc 1 (OMA.S_oeis_a225552.a n)
```

- `OMA.A225552Work.boardTriples_finite` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_finite (n : ℕ) : (OMA.A225552Work.boardTriples n).Finite
```

- `OMA.A225552Work.lengths_subset_depth_image` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.lengths_subset_depth_image (n : ℕ) :
  OMA.A225552Work.lengths n ⊆ OMA.A225552Work.depth n '' OMA.A225552Work.boardTriples n
```

- `OMA.A225552Work.board_ncard` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.board_ncard (n : ℕ) : {s | OMA.S_oeis_a225552.OnBoard n s}.ncard = n ^ 2
```

- `OMA.A225552Work.boardTriples_ncard` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.boardTriples_ncard (n : ℕ) : (OMA.A225552Work.boardTriples n).ncard = n ^ 6
```

- `OMA.A225552Work.a_le_board_count` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.a_le_board_count {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225552.a n ≤ n ^ 6
```

- `OMA.A225552Work.ray_right_iff` · line 249 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 + ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 + ↑j, q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_left_iff` · line 270 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1 - ↑k, q.2) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1 - ↑j, q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)
```

- `OMA.A225552Work.ray_up_iff` · line 291 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 + ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 + ↑j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.ray_down_iff` · line 312 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  (∃ k, 1 ≤ k ∧ s = (q.1, q.2 - ↑k) ∧ ∀ (j : ℕ), 1 ≤ j → j < k → ¬blk (q.1, q.2 - ↑j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.reach_coordinates` · line 333 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), q.1 < x → x < s.1 → ¬blk (x, q.2)) ∨
      (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ (x : ℤ), s.1 < x → x < q.1 → ¬blk (x, q.2)) ∨
        (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), q.2 < y → y < s.2 → ¬blk (q.1, y)) ∨
          s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ (y : ℤ), s.2 < y → y < q.2 → ¬blk (q.1, y)
```

- `OMA.A225552Work.clear_horizontal_iff` · line 344 · verified · axioms none

```lean
OMA.A225552Work.clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
  (∀ (x : ℤ), lo < x → x < hi → (x, y) ≠ w) ↔ ¬(lo < w.1 ∧ w.1 < hi ∧ y = w.2)
```

- `OMA.A225552Work.clear_vertical_iff` · line 354 · verified · axioms none

```lean
OMA.A225552Work.clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
  (∀ (y : ℤ), lo < y → y < hi → (x, y) ≠ w) ↔ ¬(lo < w.2 ∧ w.2 < hi ∧ x = w.1)
```

- `OMA.A225552Work.attacked_coordinates` · line 364 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A225552Work.attacked_coordinates (w q b : ℤ × ℤ) :
  OMA.S_oeis_a225552.Attacked w q b ↔
    q.1 < b.1 ∧ q.2 = b.2 ∧ ¬(q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2) ∨
      b.1 < q.1 ∧ q.2 = b.2 ∧ ¬(b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2) ∨
        q.2 < b.2 ∧ q.1 = b.1 ∧ ¬(q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1) ∨
          b.2 < q.2 ∧ q.1 = b.1 ∧ ¬(b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1)
```

- `OMA.A225552Work.reach_or_iff` · line 392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
  OMA.S_oeis_a225552.Reach (fun t => p₁ t ∨ p₂ t) q s ↔
    OMA.S_oeis_a225552.Reach p₁ q s ∧ OMA.S_oeis_a225552.Reach p₂ q s
```

- `OMA.A225552Work.wmove_decomposed` · line 407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
  OMA.S_oeis_a225552.WMove n w q b w' q' ↔
    q' = q ∧
        OMA.S_oeis_a225552.OnBoard n w' ∧
          OMA.S_oeis_a225552.KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬OMA.S_oeis_a225552.KAdj w' b ∨
      w' = w ∧
        OMA.S_oeis_a225552.OnBoard n q' ∧
          q' ≠ w ∧ q' ≠ b ∧ OMA.S_oeis_a225552.Attacked w q q' ∧ OMA.S_oeis_a225552.Attacked b q q'
```

- `OMA.A225552Work.central_witness_start` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.central_witness_start {n : ℕ} (hn : 5 ≤ n) :
  OMA.S_oeis_a225552.Start n (OMA.A225552Work.centralWitness n).1 (OMA.A225552Work.centralWitness n).2.1
    (OMA.A225552Work.centralWitness n).2.2
```

- `OMA.A225552Work.central_witness_lower_bound` · line 433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225552Work.central_witness_lower_bound {n k : ℕ} (hn : 5 ≤ n)
  (hw :
    OMA.S_oeis_a225552.Win n (k + 1) (OMA.A225552Work.centralWitness n).1 (OMA.A225552Work.centralWitness n).2.1
      (OMA.A225552Work.centralWitness n).2.2)
  (hprev :
    ¬OMA.S_oeis_a225552.Win n k (OMA.A225552Work.centralWitness n).1 (OMA.A225552Work.centralWitness n).2.1
        (OMA.A225552Work.centralWitness n).2.2) :
  k + 1 ≤ OMA.S_oeis_a225552.a n
```

### [`witness.lean`](lean/unverified/witness.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a225552`

- `central_witness_start` · line 8 · unverified · axioms unavailable

```lean
lemma central_witness_start {n : ℕ} (hn : 5 ≤ n) :
    Start n (centralWitness n).1 (centralWitness n).2.1 (centralWitness n).2.2
```

- `central_witness_lower_bound` · line 14 · unverified · axioms unavailable

```lean
lemma central_witness_lower_bound {n k : ℕ} (hn : 5 ≤ n)
    (hw : Win n (k+1) (centralWitness n).1 (centralWitness n).2.1 (centralWitness n).2.2)
    (hprev : ¬ Win n k (centralWitness n).1 (centralWitness n).2.1 (centralWitness n).2.2) :
    k+1 ≤ a n
```

## Beaten and unfiled work

- [`oeis-a225552.lean`](unfiled/oeis-a225552.lean) · unfiled · Proof attempt for A225552: Longest checkmate in king and rook versus king endgame on an n X n chessboard. · `type_of% @OMA.S_oeis_a225552.main` · **rejected · omega could not prove the goal:** · axioms unavailable · Unknown (no submission recorded)
