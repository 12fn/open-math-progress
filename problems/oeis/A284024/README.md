# oeis-a284024

A284024: Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular

[Left to Solve](https://lefttosolve.com/p/oeis-a284024) · [OEIS A284024](https://oeis.org/A284024)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T07:00:49Z
- Time spent · 146 min
- Outcome · capacity → released (gap)

**Approach.** Reduce the recurrence and generating-function identity to the central clock, search exact finite trajectories and local/relational invariants, analyze periodic moving-frame regions and additive conserved quantities, and certify finite prefixes and countermodels to stronger hypotheses in Lean.

**Where it broke.** The implication ∀ t : ℕ, 22 ≤ t → t % 2 = 1 → cell 782 t 1 0 = false → cell 782 (t+2) 1 0 = true is not proved. In particular there is no established invariant forcing cell 782 t 2 1 = true for every t≥21. The moving-depth theorem requires 2^d-1≤t, which fails at the central depth d=t-2 for t≥5; the fixed depth-64 triangle does not cover the central cell for unbounded t. The finite countermodel also preserves every right-moving depth d≤78 forever and the initial main diagonal, so the proved finite-fringe periodicity together with the other stated local hypotheses is still insufficient.

**Salvage.** `A284024Work.update_eq`, `A284024Work.update_idempotent`, `A284024Work.update_isolated`, `A284024Work.cell_step`, `A284024Work.paired`, `A284024Work.inactive_on_count`, `A284024Work.inactive_off_count`, `A284024Work.stalled_fixed`, `A284024Work.stalled_axis`, `A284024Work.stalled_support`, `A284024Work.stalled_diagonal`, `A284024Work.stalled_swap`, `A284024Work.stalled_neg_i`, `A284024Work.stalled_neg_j`, `A284024Work.stalled_evolve`, `A284024Work.stationary_clock_countermodel`, `A284024Work.normalize_fixed`, `A284024Work.paired_of_fixed`, `A284024Work.normalize_paired`, `A284024Work.negLeft`, `A284024Work.negRight`, `A284024Work.cell_neg_i`, `A284024Work.cell_neg_j`, `A284024Work.cell_swap`, `A284024Work.cell_natAbs`, `A284024Work.rowUpdate_bit`, `A284024Work.one_bit`, `A284024Work.westRow_bit`, `A284024Work.packedStep_bit`, `A284024Work.packed_certificate`, `A284024Work.packed_step_ok`, `A284024Work.natAbs_pred`, `A284024Work.initial_row`, `A284024Work.cell_packed`, `A284024Work.update_swap_ew`, `A284024Work.update_swap_ns`, `A284024Work.abs_neighbors`, `A284024Work.rowStep_at_integer`, `A284024Work.finite_row_certificate_correct`, `A284024Work.fieldUpdate_neg_i`, `A284024Work.fieldUpdate_neg_j`, `A284024Work.fieldUpdate_swap`, `A284024Work.normalize_neg_i`, `A284024Work.normalize_neg_j`, `A284024Work.normalize_swap`, `A284024Work.field_natAbs`, `A284024Work.rawPerturbation_neg_i`, `A284024Work.rawPerturbation_neg_j`, `A284024Work.rawPerturbation_swap`, `A284024Work.perturbation_neg_i`, `A284024Work.perturbation_neg_j`, `A284024Work.perturbation_swap`, `A284024Work.perturbation_natAbs`, `A284024Work.perturb_initial_certificate`, `A284024Work.perturb_step_certificate`, `A284024Work.perturb_initial`, `A284024Work.perturb_step`, `A284024Work.perturbation_loses_support`, `A284024Work.perturbation_close_certificate`, `A284024Work.perturbation_agrees_near_origin`, `A284024Work.perturbation_remains_paired`, `A284024Work.a_eq_packed`, `A284024Work.packed_recurrence_prefix`, `A284024Work.recurrence_prefix`, `A284024Work.packed_support_prefix`, `A284024Work.support_prefix`, `A284024Work.line_trial`, `A284024Work.line_trial_100`, `A284024Work.embedZ_nonneg`, `A284024Work.embedZ_interior`, `A284024Work.embedZ_initial`, `A284024Work.embed_steps`, `A284024Work.lineStep_bit`, `A284024Work.line_initial`, `A284024Work.cell_line`, `A284024Work.line_trial_500`, `A284024Work.support_at_500`, `A284024Work.a_eq_line`, `A284024Work.list_getD_le_fold_max`, `A284024Work.packed_row_100_bound`, `A284024Work.rawPerturbation_finite`, `A284024Work.perturbation_finite`, `A284024Work.finite_phase_consistent_countermodel`, `A284024Work.evolve_cell`, `A284024Work.actual_support_167`, `A284024Work.perturbation_changes_future_support`, `A284024Work.translation16_counterexample`, `A284024Work.translation32_counterexample`, `A284024Work.east_outside`, `A284024Work.frame_advance`, `A284024Work.frame_forever`, `A284024Work.cell_abs_j`, `A284024Work.frame64_certificate`, `A284024Work.frame64_initial`, `A284024Work.frame64_periodic`, `A284024Work.sheared_translation64`, `A284024Work.bool_map_cube`, `A284024Work.drive_add`, `A284024Work.drive_periodic`, `A284024Work.drive_sequence`, `A284024Work.driven_eventual_period`, `A284024Work.front_step`, `A284024Work.front_negative`, `A284024Work.front_zero_step`, `A284024Work.front_dyadic_period`, `A284024Work.frame_dyadic_period`, `A284024Work.cell_packed_100_all`, `A284024Work.cell_sorted_abs`, `A284024Work.rawPerturbation_agrees_outside`, `A284024Work.perturbation_agrees_right`, `A284024Work.evolve_halfplane_agreement`, `A284024Work.perturbation_preserves_fringe`, `A284024Work.finite_countermodel_same_fringe`, `A284024Work.rawPerturbation_agrees_near_diagonal`, `A284024Work.perturbation_agrees_diagonal`

**Closeness (self-estimate).** Partial: the original recurrence is kernel-checked for 33≤n≤100; fixed moving depths have proved eventual dyadic periods, including an explicit 64-step triangle period. The indispensable unbounded central-support assertion remains open in this proof attempt.

**Recorded Lean result.** The target check reports REJECTED: lint: forbidden: 'sorry'. The original target placeholder was not replaced. The saved partial-result file compiles, and its audited theorems use only propext, Classical.choice and Quot.sound; the remaining obstruction is an unproved mathematical implication, not an unresolved elaboration error in those lemmas.

**Dead-end summary.**

DEAD END: The unbounded central-support implication remains unproved.

Write C_t(i,j) for Rule 782 and F(c,e,w,n,s) for its local update. F is ON exactly when the neighbor count is 1 or 4, or when it is 0 and c is ON. The existing reduction leaves

    ∀ t≥22, t%2=1 → C_t(1,0)=false → C_(t+2)(1,0)=true.

Persistence C_t(2,1)=true for t≥21 would suffice. No invariant establishing this for arbitrary t was found. No counterexample to the single-seed conjecture was found.

Kernel-checked results in salvage.lean:

- recurrence_prefix proves the stated recurrence for 33≤n≤100; support_prefix proves support persistence for 21≤t≤100. actual_support_167 and support_at_500 give further exact values.
- cell_line and a_eq_line encode a finite region in a natural-number bit string. They avoid exponential expansion of the recursive cell definition and require only arithmetic on shifts and bitwise operations.
- frame64_periodic proves C_(t+64)(t+64-d,j)=C_t(t-d,j) whenever t≥90 and d+|j|≤64. The base equality at times 90 and 154 is kernel checked; frame_advance proves causal closure of the moving triangle.
- front_dyadic_period proves that every moving depth r≤d has period 2^d after time 2^d-1. The proof uses g(g(g(b)))=g(b) for a Boolean self-map and induction on depth. At the central support cell the depth is t-2, so this transient bound does not apply for t≥5.
- translation16_counterexample gives C_34(13,1)=true and C_50(29,1)=false. translation32_counterexample gives C_54(24,2)=false and C_86(56,2)=true. These refute smaller uniform spatial-translation hypotheses, not the conjecture.
- finite_phase_consistent_countermodel constructs a finite, square-symmetric initial field agreeing with C_100 on |i|+|j|<20 and satisfying the alternating-phase identity forever, but losing the support after 67 updates. Flip the six symmetry orbits (16,5), (16,7), (18,3), (20,1), (20,5), (20,10), then normalize the inactive parity. perturbation_changes_future_support contrasts its OFF cell with the ON cell of the actual trajectory at time 167.

perturbation_preserves_fringe further proves agreement with the actual trajectory at every right-moving depth d≤78 for all future times. perturbation_agrees_diagonal proves that the entire initial main diagonal is unchanged. Thus this countermodel also preserves the depth-64 moving triangle whose periodicity was proved. finite_countermodel_same_fringe packages the finite support, initial central agreement, preserved fringe and later support disagreement.

All 115 named lemmas were audited with #print axioms after successful compilation; each uses only propext, Classical.choice and Quot.sound. The target file remains unproved; its check reports REJECTED because of the original sorry placeholder.

Finite experiments: the displayed OEIS terms agree through n=126, the recurrence was computed through n=2048, and support persistence was computed through time 100000. The last search uses a shrinking causal region and square symmetries; its implementation was compared against an independent full update at every time through 256. These experiments are not kernel proofs of an unbounded statement.

Failed invariant families include point values, spatial pairs, temporal pairs, diagonal pairs, and overlapping 2×2 patterns, with phase periods up to 120 and bands up to height 64. A period-120 value invariant in a square of radius 127 also loses the core. Explicit boundary traces obey every interior update, phase equality and dark-axis condition but switch off the support: radius 32 from C_100 at time 231; radius 64 from C_100 at time 515; radius 64 from C_1200 at time 1535. Each trace was independently replayed. They refute the corresponding finite-region robustness hypotheses only.

The unresolved step needs a property of the single-seed evolution that excludes such incoming disturbances. Neither finite-prefix verification nor fixed-depth eventual periodicity supplies that property. No implication to a specific well-known open problem was established.

**Logged details.**

- 2026-12-09T07:00:57Z · released · 146m

**Lean files.** [`Actual100.lean`](lean/Actual100.lean), [`Base.lean`](lean/Base.lean), [`Board.lean`](lean/Board.lean), [`BoardSafe.lean`](lean/BoardSafe.lean), [`BoolDriven.lean`](lean/unverified/BoolDriven.lean), [`Combined.lean`](lean/unverified/Combined.lean), [`Dyadic.lean`](lean/Dyadic.lean), [`Finite.lean`](lean/Finite.lean), [`Frame.lean`](lean/Frame.lean), [`FringeCounter.lean`](lean/unverified/FringeCounter.lean), [`GenericRows.lean`](lean/GenericRows.lean), [`Local.lean`](lean/Local.lean), [`Packed.lean`](lean/Packed.lean), [`Perturbation.lean`](lean/unverified/Perturbation.lean), [`PerturbationFull.lean`](lean/PerturbationFull.lean), [`Prefix.lean`](lean/Prefix.lean), [`Scratch.lean`](lean/unverified/Scratch.lean), [`external-h2.lean`](lean/unverified/external-h2.lean), [`reduction-r2.lean`](lean/reduction-r2.lean), [`salvage-audit-all.lean`](lean/salvage-audit-all.lean), [`salvage-before-diagonal.lean`](lean/salvage-before-diagonal.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Actual100.lean`](lean/Actual100.lean)

**verified.**

- `A284024Work.update_eq` · line 48 · verified · axioms `propext`

```lean
A284024Work.update_eq (c e w n s : Bool) :
  A284024Work.update c e w n s =
    (decide (e.toNat + w.toNat + n.toNat + s.toNat = 1) || decide (e.toNat + w.toNat + n.toNat + s.toNat = 4) ||
      c && decide (e.toNat + w.toNat + n.toNat + s.toNat = 0))
```

- `A284024Work.update_idempotent` · line 55 · verified · axioms `propext`

```lean
A284024Work.update_idempotent (c e w n s : Bool) :
  A284024Work.update (A284024Work.update c e w n s) e w n s = A284024Work.update c e w n s
```

- `A284024Work.update_isolated` · line 59 · verified · axioms `propext`

```lean
A284024Work.update_isolated (c : Bool) : A284024Work.update c false false false false = c
```

- `A284024Work.cell_step` · line 62 · verified · axioms `propext`

```lean
A284024Work.cell_step (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j =
    A284024Work.update (OMA.S_oeis_a284024.cell 782 t i j) (OMA.S_oeis_a284024.cell 782 t (i + 1) j)
      (OMA.S_oeis_a284024.cell 782 t (i - 1) j) (OMA.S_oeis_a284024.cell 782 t i (j + 1))
      (OMA.S_oeis_a284024.cell 782 t i (j - 1))
```

- `A284024Work.paired` · line 67 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.paired (t : ℕ) (i j : ℤ) (h : (↑t - i - j) % 2 = 0) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.inactive_on_count` · line 83 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_on_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hon : OMA.S_oeis_a284024.cell 782 t i j = true) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 1 ∨ s = 4
```

- `A284024Work.inactive_off_count` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_off_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hoff : OMA.S_oeis_a284024.cell 782 t i j = false) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 2 ∨ s = 3
```

- `A284024Work.coordinate_cases` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.coordinate_cases (i : ℤ) :
  i = 0 ∨ i = 1 ∨ i = -1 ∨ i % 2 = 0 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0 ∨ i % 2 = 1 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0
```

- `A284024Work.stalled_fixed` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_fixed (i j : ℤ) :
  A284024Work.update (A284024Work.stalled i j) (A284024Work.stalled (i + 1) j) (A284024Work.stalled (i - 1) j)
      (A284024Work.stalled i (j + 1)) (A284024Work.stalled i (j - 1)) =
    A284024Work.stalled i j
```

- `A284024Work.stalled_axis` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_axis (i : ℤ) : A284024Work.stalled i 0 = decide (i = 0)
```

- `A284024Work.stalled_support` · line 133 · verified · axioms none

```lean
A284024Work.stalled_support : A284024Work.stalled 2 1 = false
```

- `A284024Work.stalled_diagonal` · line 135 · verified · axioms none

```lean
A284024Work.stalled_diagonal : A284024Work.stalled 1 1 = true
```

- `A284024Work.stalled_swap` · line 137 · verified · axioms `propext`

```lean
A284024Work.stalled_swap (i j : ℤ) : A284024Work.stalled j i = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_i` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_i (i j : ℤ) : A284024Work.stalled (-i) j = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_j` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_j (i j : ℤ) : A284024Work.stalled i (-j) = A284024Work.stalled i j
```

- `A284024Work.stalled_evolve` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_evolve (t : ℕ) (i j : ℤ) : A284024Work.evolve A284024Work.stalled t i j = A284024Work.stalled i j
```

- `A284024Work.stationary_clock_countermodel` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stationary_clock_countermodel :
  (∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 0 0 = true) ∧
    (∀ (t : ℕ) (i : ℤ), i ≠ 0 → A284024Work.evolve A284024Work.stalled t i 0 = false) ∧
      ∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 2 1 = false
```

- `A284024Work.normalize_fixed` · line 176 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.normalize_fixed (f : ℤ → ℤ → Bool) (p i j : ℤ) (hp : (p - i - j) % 2 = 0) :
  A284024Work.fieldUpdate (A284024Work.normalize f p) i j = A284024Work.normalize f p i j
```

- `A284024Work.paired_of_fixed` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.paired_of_fixed (f : ℤ → ℤ → Bool) (p : ℤ)
  (hf : ∀ (i j : ℤ), (p - i - j) % 2 = 0 → A284024Work.fieldUpdate f i j = f i j) (t : ℕ) (i j : ℤ)
  (hp : (p + ↑t - i - j) % 2 = 0) : A284024Work.evolve f (t + 1) i j = A284024Work.evolve f t i j
```

- `A284024Work.normalize_paired` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_paired (f : ℤ → ℤ → Bool) (p : ℤ) (t : ℕ) (i j : ℤ) (hp : (p + ↑t - i - j) % 2 = 0) :
  A284024Work.evolve (A284024Work.normalize f p) (t + 1) i j = A284024Work.evolve (A284024Work.normalize f p) t i j
```

- `A284024Work.negLeft` · line 210 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negLeft (i : ℤ) : -i + 1 = -(i - 1)
```

- `A284024Work.negRight` · line 212 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negRight (i : ℤ) : -i - 1 = -(i + 1)
```

- `A284024Work.cell_neg_i` · line 215 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_i (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t (-i) j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_neg_j` · line 225 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_j (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t i (-j) = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_swap` · line 235 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_swap (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t j i = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_natAbs` · line 245 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_natAbs (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t ↑i.natAbs ↑j.natAbs
```

- `A284024Work.rowUpdate_bit` · line 262 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.rowUpdate_bit (c e w n s x : ℕ) :
  (A284024Work.rowUpdate c e w n s).testBit x =
    A284024Work.update (c.testBit x) (e.testBit x) (w.testBit x) (n.testBit x) (s.testBit x)
```

- `A284024Work.one_bit` · line 271 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.one_bit (x : ℕ) : Nat.testBit 1 x = decide (x = 0)
```

- `A284024Work.westRow_bit` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.westRow_bit (c x : ℕ) : (A284024Work.westRow c).testBit x = c.testBit (A284024Work.reflectedPred x)
```

- `A284024Work.packedStep_bit` · line 393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.packedStep_bit (t x y : ℕ) :
  (A284024Work.packedStep t y).testBit x =
    A284024Work.update ((A284024Work.packedRow t y).testBit x) ((A284024Work.packedRow t y).testBit (x + 1))
      ((A284024Work.packedRow t y).testBit (A284024Work.reflectedPred x)) ((A284024Work.packedRow t (y + 1)).testBit x)
      ((A284024Work.packedRow t (A284024Work.reflectedPred y)).testBit x)
```

- `A284024Work.packed_certificate` · line 402 · verified · axioms `propext`

```lean
A284024Work.packed_certificate (t : Fin 100) (y : Fin (202 - ↑t)) :
  A284024Work.packedStep ↑t ↑y = A284024Work.packedRow (↑t + 1) ↑y
```

- `A284024Work.packed_step_ok` · line 406 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.packed_step_ok (t y : ℕ) (ht : t < 100) (hy : t + y < 202) :
  A284024Work.packedStep t y = A284024Work.packedRow (t + 1) y
```

- `A284024Work.natAbs_pred` · line 410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.natAbs_pred (x : ℕ) : (↑x - 1).natAbs = A284024Work.reflectedPred x
```

- `A284024Work.initial_row` · line 413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.initial_row (y : ℕ) : A284024Work.packedRow 0 y = if y = 0 then 1 else 0
```

- `A284024Work.cell_packed` · line 416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.cell_packed (t : ℕ) (ht : t ≤ 100) (i j : ℤ) (hj : t + j.natAbs ≤ 202) :
  OMA.S_oeis_a284024.cell 782 t i j = (A284024Work.packedRow t j.natAbs).testBit i.natAbs
```

### [`Base.lean`](lean/Base.lean)

**verified.**

No named theorems or lemmas found.

### [`Board.lean`](lean/Board.lean)

**verified.**

- `A284024Work.update_eq` · line 48 · verified · axioms `propext`

```lean
A284024Work.update_eq (c e w n s : Bool) :
  A284024Work.update c e w n s =
    (decide (e.toNat + w.toNat + n.toNat + s.toNat = 1) || decide (e.toNat + w.toNat + n.toNat + s.toNat = 4) ||
      c && decide (e.toNat + w.toNat + n.toNat + s.toNat = 0))
```

- `A284024Work.update_idempotent` · line 55 · verified · axioms `propext`

```lean
A284024Work.update_idempotent (c e w n s : Bool) :
  A284024Work.update (A284024Work.update c e w n s) e w n s = A284024Work.update c e w n s
```

- `A284024Work.update_isolated` · line 59 · verified · axioms `propext`

```lean
A284024Work.update_isolated (c : Bool) : A284024Work.update c false false false false = c
```

- `A284024Work.cell_step` · line 62 · verified · axioms `propext`

```lean
A284024Work.cell_step (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j =
    A284024Work.update (OMA.S_oeis_a284024.cell 782 t i j) (OMA.S_oeis_a284024.cell 782 t (i + 1) j)
      (OMA.S_oeis_a284024.cell 782 t (i - 1) j) (OMA.S_oeis_a284024.cell 782 t i (j + 1))
      (OMA.S_oeis_a284024.cell 782 t i (j - 1))
```

- `A284024Work.paired` · line 67 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.paired (t : ℕ) (i j : ℤ) (h : (↑t - i - j) % 2 = 0) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.inactive_on_count` · line 83 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_on_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hon : OMA.S_oeis_a284024.cell 782 t i j = true) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 1 ∨ s = 4
```

- `A284024Work.inactive_off_count` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_off_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hoff : OMA.S_oeis_a284024.cell 782 t i j = false) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 2 ∨ s = 3
```

- `A284024Work.coordinate_cases` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.coordinate_cases (i : ℤ) :
  i = 0 ∨ i = 1 ∨ i = -1 ∨ i % 2 = 0 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0 ∨ i % 2 = 1 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0
```

- `A284024Work.stalled_fixed` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_fixed (i j : ℤ) :
  A284024Work.update (A284024Work.stalled i j) (A284024Work.stalled (i + 1) j) (A284024Work.stalled (i - 1) j)
      (A284024Work.stalled i (j + 1)) (A284024Work.stalled i (j - 1)) =
    A284024Work.stalled i j
```

- `A284024Work.stalled_axis` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_axis (i : ℤ) : A284024Work.stalled i 0 = decide (i = 0)
```

- `A284024Work.stalled_support` · line 133 · verified · axioms none

```lean
A284024Work.stalled_support : A284024Work.stalled 2 1 = false
```

- `A284024Work.stalled_diagonal` · line 135 · verified · axioms none

```lean
A284024Work.stalled_diagonal : A284024Work.stalled 1 1 = true
```

- `A284024Work.stalled_swap` · line 137 · verified · axioms `propext`

```lean
A284024Work.stalled_swap (i j : ℤ) : A284024Work.stalled j i = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_i` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_i (i j : ℤ) : A284024Work.stalled (-i) j = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_j` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_j (i j : ℤ) : A284024Work.stalled i (-j) = A284024Work.stalled i j
```

- `A284024Work.stalled_evolve` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_evolve (t : ℕ) (i j : ℤ) : A284024Work.evolve A284024Work.stalled t i j = A284024Work.stalled i j
```

- `A284024Work.stationary_clock_countermodel` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stationary_clock_countermodel :
  (∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 0 0 = true) ∧
    (∀ (t : ℕ) (i : ℤ), i ≠ 0 → A284024Work.evolve A284024Work.stalled t i 0 = false) ∧
      ∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 2 1 = false
```

- `A284024Work.normalize_fixed` · line 176 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.normalize_fixed (f : ℤ → ℤ → Bool) (p i j : ℤ) (hp : (p - i - j) % 2 = 0) :
  A284024Work.fieldUpdate (A284024Work.normalize f p) i j = A284024Work.normalize f p i j
```

- `A284024Work.paired_of_fixed` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.paired_of_fixed (f : ℤ → ℤ → Bool) (p : ℤ)
  (hf : ∀ (i j : ℤ), (p - i - j) % 2 = 0 → A284024Work.fieldUpdate f i j = f i j) (t : ℕ) (i j : ℤ)
  (hp : (p + ↑t - i - j) % 2 = 0) : A284024Work.evolve f (t + 1) i j = A284024Work.evolve f t i j
```

- `A284024Work.normalize_paired` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_paired (f : ℤ → ℤ → Bool) (p : ℤ) (t : ℕ) (i j : ℤ) (hp : (p + ↑t - i - j) % 2 = 0) :
  A284024Work.evolve (A284024Work.normalize f p) (t + 1) i j = A284024Work.evolve (A284024Work.normalize f p) t i j
```

- `A284024Work.negLeft` · line 210 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negLeft (i : ℤ) : -i + 1 = -(i - 1)
```

- `A284024Work.negRight` · line 212 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negRight (i : ℤ) : -i - 1 = -(i + 1)
```

- `A284024Work.cell_neg_i` · line 215 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_i (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t (-i) j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_neg_j` · line 225 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_j (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t i (-j) = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_swap` · line 235 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_swap (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t j i = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_natAbs` · line 245 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_natAbs (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t ↑i.natAbs ↑j.natAbs
```

- `A284024Work.rowUpdate_bit` · line 262 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.rowUpdate_bit (c e w n s x : ℕ) :
  (A284024Work.rowUpdate c e w n s).testBit x =
    A284024Work.update (c.testBit x) (e.testBit x) (w.testBit x) (n.testBit x) (s.testBit x)
```

- `A284024Work.one_bit` · line 271 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.one_bit (x : ℕ) : Nat.testBit 1 x = decide (x = 0)
```

- `A284024Work.westRow_bit` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.westRow_bit (c x : ℕ) : (A284024Work.westRow c).testBit x = c.testBit (A284024Work.reflectedPred x)
```

- `A284024Work.line_trial` · line 293 · verified · axioms `propext`

```lean
A284024Work.line_trial : (A284024Work.lineState 65 2112 30).testBit (2112 + 2 + 65) = true
```

- `A284024Work.line_trial_100` · line 298 · verified · axioms `propext`

```lean
A284024Work.line_trial_100 : (A284024Work.lineState 205 21012 100).testBit (21012 + 2 + 205) = true
```

- `A284024Work.embedZ_nonneg` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_nonneg (N S : ℕ) (i j : ℤ) (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) : 0 ≤ A284024Work.embedZ N S i j
```

- `A284024Work.embedZ_interior` · line 311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_interior (N S : ℕ) (i j : ℤ) (hi : i.natAbs < N) (hj : j.natAbs < N) :
  ↑S + 1 ≤ A284024Work.embedZ N S i j
```

- `A284024Work.embedZ_initial` · line 319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_initial (N S : ℕ) (hS : N < S) (i j : ℤ) (hi : i.natAbs ≤ N) :
  A284024Work.embedZ N S i j = ↑N * (↑S + 1) ↔ i = 0 ∧ j = 0
```

- `A284024Work.embed_steps` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embed_steps (N S : ℕ) (i j : ℤ) (hi : i.natAbs < N) (hj : j.natAbs < N) :
  A284024Work.embed N S (i + 1) j = A284024Work.embed N S i j + 1 ∧
    A284024Work.embed N S (i - 1) j = A284024Work.embed N S i j - 1 ∧
      A284024Work.embed N S i (j + 1) = A284024Work.embed N S i j + S ∧
        A284024Work.embed N S i (j - 1) = A284024Work.embed N S i j - S ∧
          S ≤ A284024Work.embed N S i j ∧ 1 ≤ A284024Work.embed N S i j
```

- `A284024Work.lineStep_bit` · line 356 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.lineStep_bit (S v k : ℕ) (hS : S ≤ k) (h1 : 1 ≤ k) :
  (A284024Work.lineStep S v).testBit k =
    A284024Work.update (v.testBit k) (v.testBit (k + 1)) (v.testBit (k - 1)) (v.testBit (k + S)) (v.testBit (k - S))
```

- `A284024Work.line_initial` · line 361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.line_initial (N S : ℕ) (hS : N < S) (i j : ℤ) (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) :
  OMA.S_oeis_a284024.cell 782 0 i j = (A284024Work.lineState S (N * (S + 1)) 0).testBit (A284024Work.embed N S i j)
```

- `A284024Work.cell_line` · line 373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.cell_line (N S : ℕ) (hS : N < S) (t : ℕ) (i j : ℤ) (hi : t + i.natAbs ≤ N) (hj : t + j.natAbs ≤ N) :
  OMA.S_oeis_a284024.cell 782 t i j = (A284024Work.lineState S (N * (S + 1)) t).testBit (A284024Work.embed N S i j)
```

- `A284024Work.line_trial_500` · line 387 · verified · axioms `propext`

```lean
A284024Work.line_trial_500 : (A284024Work.lineState 503 253008 500).testBit 253513 = true
```

- `A284024Work.support_at_500` · line 390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.support_at_500 : OMA.S_oeis_a284024.cell 782 500 2 1 = true
```

- `A284024Work.a_eq_line` · line 398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.a_eq_line (N S n : ℕ) (hS : N < S) (hN : 2 * n ≤ N) : OMA.S_oeis_a284024.a n = A284024Work.lineA N S n
```

- `A284024Work.line_support_500` · line 416 · verified · axioms `propext`

```lean
A284024Work.line_support_500 (t : Fin 501) : 21 ≤ ↑t → (A284024Work.lineState 503 253008 ↑t).testBit 253513 = true
```

- `A284024Work.support_prefix_500` · line 420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.support_prefix_500 (t : ℕ) (ht : 21 ≤ t) (hN : t ≤ 500) : OMA.S_oeis_a284024.cell 782 t 2 1 = true
```

- `A284024Work.line_recurrence_500` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.line_recurrence_500 (n : Fin 501) :
  33 ≤ ↑n →
    A284024Work.lineA 1000 1001 ↑n =
      A284024Work.lineA 1000 1001 (↑n - 1) - A284024Work.lineA 1000 1001 (↑n - 2) +
                A284024Work.lineA 1000 1001 (↑n - 3) +
              100000000 * A284024Work.lineA 1000 1001 (↑n - 8) -
            100000000 * A284024Work.lineA 1000 1001 (↑n - 9) +
          100000000 * A284024Work.lineA 1000 1001 (↑n - 10) -
        100000000 * A284024Work.lineA 1000 1001 (↑n - 11)
```

- `A284024Work.recurrence_prefix_500` · line 433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.recurrence_prefix_500 (n : ℕ) (hn : 33 ≤ n) (hN : n ≤ 500) :
  OMA.S_oeis_a284024.a n =
    OMA.S_oeis_a284024.a (n - 1) - OMA.S_oeis_a284024.a (n - 2) + OMA.S_oeis_a284024.a (n - 3) +
            100000000 * OMA.S_oeis_a284024.a (n - 8) -
          100000000 * OMA.S_oeis_a284024.a (n - 9) +
        100000000 * OMA.S_oeis_a284024.a (n - 10) -
      100000000 * OMA.S_oeis_a284024.a (n - 11)
```

### [`BoardSafe.lean`](lean/BoardSafe.lean)

**verified.**

- `A284024Work.update_eq` · line 48 · verified · axioms `propext`

```lean
A284024Work.update_eq (c e w n s : Bool) :
  A284024Work.update c e w n s =
    (decide (e.toNat + w.toNat + n.toNat + s.toNat = 1) || decide (e.toNat + w.toNat + n.toNat + s.toNat = 4) ||
      c && decide (e.toNat + w.toNat + n.toNat + s.toNat = 0))
```

- `A284024Work.update_idempotent` · line 55 · verified · axioms `propext`

```lean
A284024Work.update_idempotent (c e w n s : Bool) :
  A284024Work.update (A284024Work.update c e w n s) e w n s = A284024Work.update c e w n s
```

- `A284024Work.update_isolated` · line 59 · verified · axioms `propext`

```lean
A284024Work.update_isolated (c : Bool) : A284024Work.update c false false false false = c
```

- `A284024Work.cell_step` · line 62 · verified · axioms `propext`

```lean
A284024Work.cell_step (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j =
    A284024Work.update (OMA.S_oeis_a284024.cell 782 t i j) (OMA.S_oeis_a284024.cell 782 t (i + 1) j)
      (OMA.S_oeis_a284024.cell 782 t (i - 1) j) (OMA.S_oeis_a284024.cell 782 t i (j + 1))
      (OMA.S_oeis_a284024.cell 782 t i (j - 1))
```

- `A284024Work.paired` · line 67 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.paired (t : ℕ) (i j : ℤ) (h : (↑t - i - j) % 2 = 0) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.inactive_on_count` · line 83 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_on_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hon : OMA.S_oeis_a284024.cell 782 t i j = true) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 1 ∨ s = 4
```

- `A284024Work.inactive_off_count` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_off_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hoff : OMA.S_oeis_a284024.cell 782 t i j = false) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 2 ∨ s = 3
```

- `A284024Work.coordinate_cases` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.coordinate_cases (i : ℤ) :
  i = 0 ∨ i = 1 ∨ i = -1 ∨ i % 2 = 0 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0 ∨ i % 2 = 1 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0
```

- `A284024Work.stalled_fixed` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_fixed (i j : ℤ) :
  A284024Work.update (A284024Work.stalled i j) (A284024Work.stalled (i + 1) j) (A284024Work.stalled (i - 1) j)
      (A284024Work.stalled i (j + 1)) (A284024Work.stalled i (j - 1)) =
    A284024Work.stalled i j
```

- `A284024Work.stalled_axis` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_axis (i : ℤ) : A284024Work.stalled i 0 = decide (i = 0)
```

- `A284024Work.stalled_support` · line 133 · verified · axioms none

```lean
A284024Work.stalled_support : A284024Work.stalled 2 1 = false
```

- `A284024Work.stalled_diagonal` · line 135 · verified · axioms none

```lean
A284024Work.stalled_diagonal : A284024Work.stalled 1 1 = true
```

- `A284024Work.stalled_swap` · line 137 · verified · axioms `propext`

```lean
A284024Work.stalled_swap (i j : ℤ) : A284024Work.stalled j i = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_i` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_i (i j : ℤ) : A284024Work.stalled (-i) j = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_j` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_j (i j : ℤ) : A284024Work.stalled i (-j) = A284024Work.stalled i j
```

- `A284024Work.stalled_evolve` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_evolve (t : ℕ) (i j : ℤ) : A284024Work.evolve A284024Work.stalled t i j = A284024Work.stalled i j
```

- `A284024Work.stationary_clock_countermodel` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stationary_clock_countermodel :
  (∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 0 0 = true) ∧
    (∀ (t : ℕ) (i : ℤ), i ≠ 0 → A284024Work.evolve A284024Work.stalled t i 0 = false) ∧
      ∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 2 1 = false
```

- `A284024Work.normalize_fixed` · line 176 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.normalize_fixed (f : ℤ → ℤ → Bool) (p i j : ℤ) (hp : (p - i - j) % 2 = 0) :
  A284024Work.fieldUpdate (A284024Work.normalize f p) i j = A284024Work.normalize f p i j
```

- `A284024Work.paired_of_fixed` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.paired_of_fixed (f : ℤ → ℤ → Bool) (p : ℤ)
  (hf : ∀ (i j : ℤ), (p - i - j) % 2 = 0 → A284024Work.fieldUpdate f i j = f i j) (t : ℕ) (i j : ℤ)
  (hp : (p + ↑t - i - j) % 2 = 0) : A284024Work.evolve f (t + 1) i j = A284024Work.evolve f t i j
```

- `A284024Work.normalize_paired` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_paired (f : ℤ → ℤ → Bool) (p : ℤ) (t : ℕ) (i j : ℤ) (hp : (p + ↑t - i - j) % 2 = 0) :
  A284024Work.evolve (A284024Work.normalize f p) (t + 1) i j = A284024Work.evolve (A284024Work.normalize f p) t i j
```

- `A284024Work.negLeft` · line 210 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negLeft (i : ℤ) : -i + 1 = -(i - 1)
```

- `A284024Work.negRight` · line 212 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negRight (i : ℤ) : -i - 1 = -(i + 1)
```

- `A284024Work.cell_neg_i` · line 215 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_i (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t (-i) j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_neg_j` · line 225 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_j (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t i (-j) = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_swap` · line 235 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_swap (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t j i = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_natAbs` · line 245 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_natAbs (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t ↑i.natAbs ↑j.natAbs
```

- `A284024Work.rowUpdate_bit` · line 262 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.rowUpdate_bit (c e w n s x : ℕ) :
  (A284024Work.rowUpdate c e w n s).testBit x =
    A284024Work.update (c.testBit x) (e.testBit x) (w.testBit x) (n.testBit x) (s.testBit x)
```

- `A284024Work.one_bit` · line 271 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.one_bit (x : ℕ) : Nat.testBit 1 x = decide (x = 0)
```

- `A284024Work.westRow_bit` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.westRow_bit (c x : ℕ) : (A284024Work.westRow c).testBit x = c.testBit (A284024Work.reflectedPred x)
```

- `A284024Work.line_trial` · line 293 · verified · axioms `propext`

```lean
A284024Work.line_trial : (A284024Work.lineState 65 2112 30).testBit (2112 + 2 + 65) = true
```

- `A284024Work.line_trial_100` · line 298 · verified · axioms `propext`

```lean
A284024Work.line_trial_100 : (A284024Work.lineState 205 21012 100).testBit (21012 + 2 + 205) = true
```

- `A284024Work.embedZ_nonneg` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_nonneg (N S : ℕ) (i j : ℤ) (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) : 0 ≤ A284024Work.embedZ N S i j
```

- `A284024Work.embedZ_interior` · line 311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_interior (N S : ℕ) (i j : ℤ) (hi : i.natAbs < N) (hj : j.natAbs < N) :
  ↑S + 1 ≤ A284024Work.embedZ N S i j
```

- `A284024Work.embedZ_initial` · line 319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_initial (N S : ℕ) (hS : N < S) (i j : ℤ) (hi : i.natAbs ≤ N) :
  A284024Work.embedZ N S i j = ↑N * (↑S + 1) ↔ i = 0 ∧ j = 0
```

- `A284024Work.embed_steps` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embed_steps (N S : ℕ) (i j : ℤ) (hi : i.natAbs < N) (hj : j.natAbs < N) :
  A284024Work.embed N S (i + 1) j = A284024Work.embed N S i j + 1 ∧
    A284024Work.embed N S (i - 1) j = A284024Work.embed N S i j - 1 ∧
      A284024Work.embed N S i (j + 1) = A284024Work.embed N S i j + S ∧
        A284024Work.embed N S i (j - 1) = A284024Work.embed N S i j - S ∧
          S ≤ A284024Work.embed N S i j ∧ 1 ≤ A284024Work.embed N S i j
```

- `A284024Work.lineStep_bit` · line 356 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.lineStep_bit (S v k : ℕ) (hS : S ≤ k) (h1 : 1 ≤ k) :
  (A284024Work.lineStep S v).testBit k =
    A284024Work.update (v.testBit k) (v.testBit (k + 1)) (v.testBit (k - 1)) (v.testBit (k + S)) (v.testBit (k - S))
```

- `A284024Work.line_initial` · line 361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.line_initial (N S : ℕ) (hS : N < S) (i j : ℤ) (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) :
  OMA.S_oeis_a284024.cell 782 0 i j = (A284024Work.lineState S (N * (S + 1)) 0).testBit (A284024Work.embed N S i j)
```

- `A284024Work.cell_line` · line 373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.cell_line (N S : ℕ) (hS : N < S) (t : ℕ) (i j : ℤ) (hi : t + i.natAbs ≤ N) (hj : t + j.natAbs ≤ N) :
  OMA.S_oeis_a284024.cell 782 t i j = (A284024Work.lineState S (N * (S + 1)) t).testBit (A284024Work.embed N S i j)
```

- `A284024Work.line_trial_500` · line 387 · verified · axioms `propext`

```lean
A284024Work.line_trial_500 : (A284024Work.lineState 503 253008 500).testBit 253513 = true
```

- `A284024Work.support_at_500` · line 390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.support_at_500 : OMA.S_oeis_a284024.cell 782 500 2 1 = true
```

- `A284024Work.a_eq_line` · line 398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.a_eq_line (N S n : ℕ) (hS : N < S) (hN : 2 * n ≤ N) : OMA.S_oeis_a284024.a n = A284024Work.lineA N S n
```

### [`BoolDriven.lean`](lean/unverified/BoolDriven.lean)

**unverified — fails.**

First error

> unsolved goals
> case succ
> f : ℕ → Bool → Bool
> t m : ℕ
> b : Bool
> n : ℕ
> ih : drive f t (m + n) b = drive f (t + m) n (drive f t m b)
> ⊢ f (t + m.add n) (drive f t (m.add n) b) = f (t + (m + n)) (drive f (t + m) n (drive f t m b))

- `bool_map_cube` · line 4 · unverified · axioms unavailable

```lean
theorem bool_map_cube (f : Bool → Bool) (b : Bool) : f (f (f b)) = f b
```

- `drive_add` · line 11 · unverified · axioms unavailable

```lean
theorem drive_add (f : ℕ → Bool → Bool) (t m n : ℕ) (b : Bool) :
    drive f t (m+n) b = drive f (t+m) n (drive f t m b)
```

- `drive_periodic` · line 17 · unverified · axioms unavailable

```lean
theorem drive_periodic (f : ℕ → Bool → Bool) (T P : ℕ)
    (hf : ∀ t, T ≤ t → f (t+P) = f t) (t n : ℕ) (ht : T ≤ t) (b : Bool) :
    drive f (t+P) n b = drive f t n b
```

- `drive_sequence` · line 26 · unverified · axioms unavailable

```lean
theorem drive_sequence (f : ℕ → Bool → Bool) (x : ℕ → Bool)
    (hx : ∀ t, x (t+1) = f t (x t)) (t n : ℕ) : drive f t n (x t) = x (t+n)
```

- `driven_eventual_period` · line 32 · unverified · axioms unavailable

```lean
theorem driven_eventual_period (f : ℕ → Bool → Bool) (x : ℕ → Bool)
    (hx : ∀ t, x (t+1) = f t (x t)) (T P : ℕ)
    (hf : ∀ t, T ≤ t → f (t+P) = f t) (n : ℕ) (hn : T+P ≤ n) :
    x (n+2*P) = x n
```

### [`Combined.lean`](lean/unverified/Combined.lean)

**unverified — fails.**

First error

> unsolved goals
> case ha
> i j : ℤ
> h : 102 < max i.natAbs j.natAbs
> x : ℕ := ⋯
> y : ℕ := ⋯
> hx : 103 ≤ x
> ⊢ 1 ≤ 2

- `update_eq` · line 48 · unverified · axioms unavailable

```lean
theorem update_eq (c e w n s : Bool) :
    update c e w n s =
      (decide (e.toNat + w.toNat + n.toNat + s.toNat = 1) ||
       decide (e.toNat + w.toNat + n.toNat + s.toNat = 4) ||
       (c && decide (e.toNat + w.toNat + n.toNat + s.toNat = 0)))
```

- `update_idempotent` · line 55 · unverified · axioms unavailable

```lean
theorem update_idempotent (c e w n s : Bool) :
    update (update c e w n s) e w n s = update c e w n s
```

- `update_isolated` · line 59 · unverified · axioms unavailable

```lean
theorem update_isolated (c : Bool) : update c false false false false = c
```

- `cell_step` · line 62 · unverified · axioms unavailable

```lean
theorem cell_step (t : ℕ) (i j : ℤ) :
    cell 782 (t+1) i j = update (cell 782 t i j) (cell 782 t (i+1) j)
      (cell 782 t (i-1) j) (cell 782 t i (j+1)) (cell 782 t i (j-1))
```

- `paired` · line 67 · unverified · axioms unavailable

```lean
theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j
```

- `inactive_on_count` · line 84 · unverified · axioms unavailable

```lean
theorem inactive_on_count (t : ℕ) (i j : ℤ)
    (hphase : ((t : ℤ) - i - j) % 2 = 0)
    (hon : cell 782 t i j = true) :
    let s
```

- `inactive_off_count` · line 99 · unverified · axioms unavailable

```lean
theorem inactive_off_count (t : ℕ) (i j : ℤ)
    (hphase : ((t : ℤ) - i - j) % 2 = 0)
    (hoff : cell 782 t i j = false) :
    let s
```

- `coordinate_cases` · line 116 · unverified · axioms unavailable

```lean
private theorem coordinate_cases (i : ℤ) :
    i = 0 ∨ i = 1 ∨ i = -1 ∨
    (i % 2 = 0 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0) ∨
    (i % 2 = 1 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0)
```

- `stalled_fixed` · line 121 · unverified · axioms unavailable

```lean
theorem stalled_fixed (i j : ℤ) :
    update (stalled i j) (stalled (i+1) j) (stalled (i-1) j)
      (stalled i (j+1)) (stalled i (j-1)) = stalled i j
```

- `stalled_axis` · line 131 · unverified · axioms unavailable

```lean
theorem stalled_axis (i : ℤ) : stalled i 0 = decide (i = 0)
```

- `stalled_support` · line 133 · unverified · axioms unavailable

```lean
theorem stalled_support : stalled 2 1 = false
```

- `stalled_diagonal` · line 135 · unverified · axioms unavailable

```lean
theorem stalled_diagonal : stalled 1 1 = true
```

- `stalled_swap` · line 138 · unverified · axioms unavailable

```lean
theorem stalled_swap (i j : ℤ) : stalled j i = stalled i j
```

- `stalled_neg_i` · line 141 · unverified · axioms unavailable

```lean
theorem stalled_neg_i (i j : ℤ) : stalled (-i) j = stalled i j
```

- `stalled_neg_j` · line 149 · unverified · axioms unavailable

```lean
theorem stalled_neg_j (i j : ℤ) : stalled i (-j) = stalled i j
```

- `stalled_evolve` · line 158 · unverified · axioms unavailable

```lean
theorem stalled_evolve (t : ℕ) (i j : ℤ) : evolve stalled t i j = stalled i j
```

- `stationary_clock_countermodel` · line 164 · unverified · axioms unavailable

```lean
theorem stationary_clock_countermodel :
    (∀ t : ℕ, evolve stalled t 0 0 = true) ∧
    (∀ t : ℕ, ∀ i : ℤ, i ≠ 0 → evolve stalled t i 0 = false) ∧
    (∀ t : ℕ, evolve stalled t 2 1 = false)
```

- `normalize_fixed` · line 176 · unverified · axioms unavailable

```lean
theorem normalize_fixed (f : ℤ → ℤ → Bool) (p i j : ℤ)
    (hp : (p-i-j) % 2 = 0) :
    fieldUpdate (normalize f p) i j = normalize f p i j
```

- `paired_of_fixed` · line 186 · unverified · axioms unavailable

```lean
theorem paired_of_fixed (f : ℤ → ℤ → Bool) (p : ℤ)
    (hf : ∀ i j : ℤ, (p-i-j) % 2 = 0 → fieldUpdate f i j = f i j)
    (t : ℕ) (i j : ℤ) (hp : (p+(t:ℤ)-i-j) % 2 = 0) :
    evolve f (t+1) i j = evolve f t i j
```

- `normalize_paired` · line 204 · unverified · axioms unavailable

```lean
theorem normalize_paired (f : ℤ → ℤ → Bool) (p : ℤ) (t : ℕ) (i j : ℤ)
    (hp : (p+(t:ℤ)-i-j) % 2 = 0) :
    evolve (normalize f p) (t+1) i j = evolve (normalize f p) t i j
```

- `negLeft` · line 210 · unverified · axioms unavailable

```lean
lemma negLeft (i : ℤ) : -i + 1 = -(i - 1)
```

- `negRight` · line 212 · unverified · axioms unavailable

```lean
lemma negRight (i : ℤ) : -i - 1 = -(i + 1)
```

- `cell_neg_i` · line 215 · unverified · axioms unavailable

```lean
lemma cell_neg_i (t : ℕ) (i j : ℤ) : cell 782 t (-i) j = cell 782 t i j
```

- `cell_neg_j` · line 225 · unverified · axioms unavailable

```lean
lemma cell_neg_j (t : ℕ) (i j : ℤ) : cell 782 t i (-j) = cell 782 t i j
```

- `cell_swap` · line 235 · unverified · axioms unavailable

```lean
lemma cell_swap (t : ℕ) (i j : ℤ) : cell 782 t j i = cell 782 t i j
```

- `cell_natAbs` · line 245 · unverified · axioms unavailable

```lean
lemma cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t (i.natAbs : ℤ) (j.natAbs : ℤ)
```

- `rowUpdate_bit` · line 262 · unverified · axioms unavailable

```lean
theorem rowUpdate_bit (c e w n s x : ℕ) :
    (rowUpdate c e w n s).testBit x =
      update (c.testBit x) (e.testBit x) (w.testBit x) (n.testBit x) (s.testBit x)
```

- `one_bit` · line 271 · unverified · axioms unavailable

```lean
theorem one_bit (x : ℕ) : (1 : ℕ).testBit x = decide (x=0)
```

- `westRow_bit` · line 278 · unverified · axioms unavailable

```lean
theorem westRow_bit (c x : ℕ) : (westRow c).testBit x = c.testBit (reflectedPred x)
```

- `packedStep_bit` · line 393 · unverified · axioms unavailable

```lean
theorem packedStep_bit (t x y : ℕ) :
    (packedStep t y).testBit x =
    update ((packedRow t y).testBit x) ((packedRow t y).testBit (x+1))
      ((packedRow t y).testBit (reflectedPred x)) ((packedRow t (y+1)).testBit x)
      ((packedRow t (reflectedPred y)).testBit x)
```

- `packed_certificate` · line 402 · unverified · axioms unavailable

```lean
theorem packed_certificate : ∀ t : Fin 100, ∀ y : Fin (202-t.val),
    packedStep t.val y.val = packedRow (t.val+1) y.val
```

- `packed_step_ok` · line 406 · unverified · axioms unavailable

```lean
theorem packed_step_ok (t y : ℕ) (ht : t < 100) (hy : t+y < 202) :
    packedStep t y = packedRow (t+1) y
```

- `natAbs_pred` · line 410 · unverified · axioms unavailable

```lean
theorem natAbs_pred (x : ℕ) : ((x : ℤ)-1).natAbs = reflectedPred x
```

- `initial_row` · line 413 · unverified · axioms unavailable

```lean
theorem initial_row (y : ℕ) : packedRow 0 y = if y=0 then 1 else 0
```

- `cell_packed` · line 416 · unverified · axioms unavailable

```lean
theorem cell_packed (t : ℕ) (ht : t ≤ 100) (i j : ℤ) (hj : t+j.natAbs ≤ 202) :
    cell 782 t i j = (packedRow t j.natAbs).testBit i.natAbs
```

- `update_swap_ew` · line 439 · unverified · axioms unavailable

```lean
theorem update_swap_ew (c e w n s : Bool) : update c e w n s = update c w e n s
```

- `update_swap_ns` · line 444 · unverified · axioms unavailable

```lean
theorem update_swap_ns (c e w n s : Bool) : update c e w n s = update c e w s n
```

- `abs_neighbors` · line 452 · unverified · axioms unavailable

```lean
theorem abs_neighbors (i : ℤ) :
    ((i+1).natAbs = i.natAbs+1 ∧ (i-1).natAbs = reflectedPred i.natAbs) ∨
    ((i-1).natAbs = i.natAbs+1 ∧ (i+1).natAbs = reflectedPred i.natAbs)
```

- `rowStep_at_integer` · line 458 · unverified · axioms unavailable

```lean
theorem rowStep_at_integer (r : ℕ → ℕ) (i j : ℤ) :
    update ((r j.natAbs).testBit i.natAbs)
      ((r j.natAbs).testBit (i+1).natAbs) ((r j.natAbs).testBit (i-1).natAbs)
      ((r (j+1).natAbs).testBit i.natAbs) ((r (j-1).natAbs).testBit i.natAbs) =
    (rowStep r j.natAbs).testBit i.natAbs
```

- `finite_row_certificate_correct` · line 468 · unverified · axioms unavailable

```lean
theorem finite_row_certificate_correct (f : ℤ → ℤ → Bool) (r : ℕ → ℕ → ℕ) (N B : ℕ)
    (hzero : ∀ i j : ℤ, i.natAbs ≤ B → j.natAbs ≤ B →
      f i j = (r 0 j.natAbs).testBit i.natAbs)
    (hstep : ∀ t : ℕ, t < N → ∀ y : ℕ, t+y < B → rowStep (r t) y = r (t+1) y)
    (t : ℕ) (ht : t ≤ N) (i j : ℤ) (hi : t+i.natAbs ≤ B) (hj : t+j.natAbs ≤ B) :
    evolve f t i j = (r t j.natAbs).testBit i.natAbs
```

- `fieldUpdate_neg_i` · line 486 · unverified · axioms unavailable

```lean
theorem fieldUpdate_neg_i (f : ℤ → ℤ → Bool)
    (hf : ∀ i j, f (-i) j = f i j) (i j : ℤ) :
    fieldUpdate f (-i) j = fieldUpdate f i j
```

- `fieldUpdate_neg_j` · line 493 · unverified · axioms unavailable

```lean
theorem fieldUpdate_neg_j (f : ℤ → ℤ → Bool)
    (hf : ∀ i j, f i (-j) = f i j) (i j : ℤ) :
    fieldUpdate f i (-j) = fieldUpdate f i j
```

- `fieldUpdate_swap` · line 500 · unverified · axioms unavailable

```lean
theorem fieldUpdate_swap (f : ℤ → ℤ → Bool)
    (hf : ∀ i j, f j i = f i j) (i j : ℤ) :
    fieldUpdate f j i = fieldUpdate f i j
```

- `normalize_neg_i` · line 509 · unverified · axioms unavailable

```lean
theorem normalize_neg_i (f : ℤ → ℤ → Bool)
    (hf : ∀ i j, f (-i) j = f i j) (p i j : ℤ) :
    normalize f p (-i) j = normalize f p i j
```

- `normalize_neg_j` · line 516 · unverified · axioms unavailable

```lean
theorem normalize_neg_j (f : ℤ → ℤ → Bool)
    (hf : ∀ i j, f i (-j) = f i j) (p i j : ℤ) :
    normalize f p i (-j) = normalize f p i j
```

- `normalize_swap` · line 523 · unverified · axioms unavailable

```lean
theorem normalize_swap (f : ℤ → ℤ → Bool)
    (hf : ∀ i j, f j i = f i j) (p i j : ℤ) :
    normalize f p j i = normalize f p i j
```

- `field_natAbs` · line 530 · unverified · axioms unavailable

```lean
theorem field_natAbs (f : ℤ → ℤ → Bool)
    (hi : ∀ i j, f (-i) j = f i j) (hj : ∀ i j, f i (-j) = f i j)
    (i j : ℤ) : f i j = f (i.natAbs : ℤ) (j.natAbs : ℤ)
```

- `rawPerturbation_neg_i` · line 553 · unverified · axioms unavailable

```lean
theorem rawPerturbation_neg_i (i j : ℤ) : rawPerturbation (-i) j = rawPerturbation i j
```

- `rawPerturbation_neg_j` · line 556 · unverified · axioms unavailable

```lean
theorem rawPerturbation_neg_j (i j : ℤ) : rawPerturbation i (-j) = rawPerturbation i j
```

- `rawPerturbation_swap` · line 559 · unverified · axioms unavailable

```lean
theorem rawPerturbation_swap (i j : ℤ) : rawPerturbation j i = rawPerturbation i j
```

- `perturbation_neg_i` · line 562 · unverified · axioms unavailable

```lean
theorem perturbation_neg_i (i j : ℤ) : perturbation (-i) j = perturbation i j
```

- `perturbation_neg_j` · line 565 · unverified · axioms unavailable

```lean
theorem perturbation_neg_j (i j : ℤ) : perturbation i (-j) = perturbation i j
```

- `perturbation_swap` · line 568 · unverified · axioms unavailable

```lean
theorem perturbation_swap (i j : ℤ) : perturbation j i = perturbation i j
```

- `perturbation_natAbs` · line 571 · unverified · axioms unavailable

```lean
theorem perturbation_natAbs (i j : ℤ) :
    perturbation i j = perturbation (i.natAbs : ℤ) (j.natAbs : ℤ)
```

- `perturb_initial_certificate` · line 649 · unverified · axioms unavailable

```lean
theorem perturb_initial_certificate : ∀ x y : Fin 71,
    perturbation (x.val : ℤ) (y.val : ℤ) = (perturbRow 0 y.val).testBit x.val
```

- `perturb_step_certificate` · line 655 · unverified · axioms unavailable

```lean
theorem perturb_step_certificate : ∀ t : Fin 67, ∀ y : Fin (70-t.val),
    rowStep (perturbRow t.val) y.val = perturbRow (t.val+1) y.val
```

- `perturb_initial` · line 659 · unverified · axioms unavailable

```lean
theorem perturb_initial (i j : ℤ) (hi : i.natAbs ≤ 70) (hj : j.natAbs ≤ 70) :
    perturbation i j = (perturbRow 0 j.natAbs).testBit i.natAbs
```

- `perturb_step` · line 664 · unverified · axioms unavailable

```lean
theorem perturb_step (t : ℕ) (ht : t < 67) (y : ℕ) (hy : t+y < 70) :
    rowStep (perturbRow t) y = perturbRow (t+1) y
```

- `perturbation_loses_support` · line 668 · unverified · axioms unavailable

```lean
theorem perturbation_loses_support : evolve perturbation 67 2 1 = false
```

- `perturbation_close_certificate` · line 675 · unverified · axioms unavailable

```lean
theorem perturbation_close_certificate : ∀ x y : Fin 20, x.val+y.val < 20 →
    (perturbRow 0 y.val).testBit x.val = (packedRow 100 y.val).testBit x.val
```

- `perturbation_agrees_near_origin` · line 679 · unverified · axioms unavailable

```lean
theorem perturbation_agrees_near_origin (i j : ℤ) (h : i.natAbs+j.natAbs < 20) :
    perturbation i j = cell 782 100 i j
```

- `perturbation_remains_paired` · line 684 · unverified · axioms unavailable

```lean
theorem perturbation_remains_paired (t : ℕ) (i j : ℤ) (h : ((t:ℤ)-i-j)%2=0) :
    evolve perturbation (t+1) i j = evolve perturbation t i j
```

- `a_eq_packed` · line 692 · unverified · axioms unavailable

```lean
theorem a_eq_packed (n : ℕ) (hn : n ≤ 100) : a n = packedA n
```

- `packed_recurrence_prefix` · line 703 · unverified · axioms unavailable

```lean
theorem packed_recurrence_prefix : ∀ n : Fin 101, 33 ≤ n.val →
    packedA n.val = packedA (n.val-1) - packedA (n.val-2) + packedA (n.val-3) +
      100000000*packedA (n.val-8) - 100000000*packedA (n.val-9) +
      100000000*packedA (n.val-10) - 100000000*packedA (n.val-11)
```

- `recurrence_prefix` · line 709 · unverified · axioms unavailable

```lean
theorem recurrence_prefix (n : ℕ) (hn : 33 ≤ n) (hN : n ≤ 100) :
    a n = a (n-1) - a (n-2) + a (n-3) +
      100000000*a (n-8) - 100000000*a (n-9) +
      100000000*a (n-10) - 100000000*a (n-11)
```

- `packed_support_prefix` · line 720 · unverified · axioms unavailable

```lean
theorem packed_support_prefix : ∀ t : Fin 101, 21 ≤ t.val →
    (packedRow t.val 1).testBit 2 = true
```

- `support_prefix` · line 723 · unverified · axioms unavailable

```lean
theorem support_prefix (t : ℕ) (ht : 21 ≤ t) (hN : t ≤ 100) :
    cell 782 t 2 1 = true
```

- `line_trial` · line 737 · unverified · axioms unavailable

```lean
theorem line_trial : (lineState 65 2112 30).testBit (2112+2+65) = true
```

- `line_trial_100` · line 742 · unverified · axioms unavailable

```lean
theorem line_trial_100 : (lineState 205 21012 100).testBit (21012+2+205) = true
```

- `embedZ_nonneg` · line 747 · unverified · axioms unavailable

```lean
theorem embedZ_nonneg (N S : ℕ) (i j : ℤ)
    (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) : 0 ≤ embedZ N S i j
```

- `embedZ_interior` · line 755 · unverified · axioms unavailable

```lean
theorem embedZ_interior (N S : ℕ) (i j : ℤ)
    (hi : i.natAbs < N) (hj : j.natAbs < N) : (S : ℤ)+1 ≤ embedZ N S i j
```

- `embedZ_initial` · line 763 · unverified · axioms unavailable

```lean
theorem embedZ_initial (N S : ℕ) (hS : N < S) (i j : ℤ)
    (hi : i.natAbs ≤ N) : embedZ N S i j = (N : ℤ)*((S : ℤ)+1) ↔ i=0 ∧ j=0
```

- `embed_steps` · line 784 · unverified · axioms unavailable

```lean
theorem embed_steps (N S : ℕ) (i j : ℤ)
    (hi : i.natAbs < N) (hj : j.natAbs < N) :
    embed N S (i+1) j = embed N S i j + 1 ∧
    embed N S (i-1) j = embed N S i j - 1 ∧
    embed N S i (j+1) = embed N S i j + S ∧
    embed N S i (j-1) = embed N S i j - S ∧
    S ≤ embed N S i j ∧ 1 ≤ embed N S i j
```

- `lineStep_bit` · line 800 · unverified · axioms unavailable

```lean
theorem lineStep_bit (S v k : ℕ) (hS : S ≤ k) (h1 : 1 ≤ k) :
    (lineStep S v).testBit k = update (v.testBit k) (v.testBit (k+1))
      (v.testBit (k-1)) (v.testBit (k+S)) (v.testBit (k-S))
```

- `line_initial` · line 805 · unverified · axioms unavailable

```lean
theorem line_initial (N S : ℕ) (hS : N < S) (i j : ℤ)
    (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) :
    cell 782 0 i j = (lineState S (N*(S+1)) 0).testBit (embed N S i j)
```

- `cell_line` · line 817 · unverified · axioms unavailable

```lean
theorem cell_line (N S : ℕ) (hS : N < S) (t : ℕ) (i j : ℤ)
    (hi : t+i.natAbs ≤ N) (hj : t+j.natAbs ≤ N) :
    cell 782 t i j = (lineState S (N*(S+1)) t).testBit (embed N S i j)
```

- `line_trial_500` · line 831 · unverified · axioms unavailable

```lean
theorem line_trial_500 : (lineState 503 253008 500).testBit 253513 = true
```

- `support_at_500` · line 834 · unverified · axioms unavailable

```lean
theorem support_at_500 : cell 782 500 2 1 = true
```

- `a_eq_line` · line 842 · unverified · axioms unavailable

```lean
theorem a_eq_line (N S n : ℕ) (hS : N < S) (hN : 2*n ≤ N) : a n = lineA N S n
```

- `list_getD_le_fold_max` · line 859 · unverified · axioms unavailable

```lean
theorem list_getD_le_fold_max (l : List ℕ) (n : ℕ) :
    l.getD n 0 ≤ l.foldr max 0
```

- `packed_row_100_bound` · line 870 · unverified · axioms unavailable

```lean
theorem packed_row_100_bound (y : ℕ) : packedRow 100 y < 2^103
```

- `rawPerturbation_finite` · line 874 · unverified · axioms unavailable

```lean
theorem rawPerturbation_finite (i j : ℤ) (h : 102 < max i.natAbs j.natAbs) :
    rawPerturbation i j = false
```

- `perturbation_finite` · line 886 · unverified · axioms unavailable

```lean
theorem perturbation_finite (i j : ℤ) (h : 103 < max i.natAbs j.natAbs) :
    perturbation i j = false
```

- `finite_phase_consistent_countermodel` · line 899 · unverified · axioms unavailable

```lean
theorem finite_phase_consistent_countermodel :
    ∃ f : ℤ → ℤ → Bool,
      (∀ i j, 103 < max i.natAbs j.natAbs → f i j = false) ∧
      (∀ i j, f (-i) j = f i j) ∧ (∀ i j, f i (-j) = f i j) ∧
      (∀ i j, f j i = f i j) ∧
      (∀ i j, i.natAbs+j.natAbs < 20 → f i j = cell 782 100 i j) ∧
      (∀ t : ℕ, ∀ i j : ℤ, ((t : ℤ)-i-j)%2=0 → evolve f (t+1) i j = evolve f t i j) ∧
      evolve f 67 2 1 = false
```

- `translation16_counterexample` · line 911 · unverified · axioms unavailable

```lean
theorem translation16_counterexample :
    cell 782 34 13 1 = true ∧ cell 782 50 29 1 = false
```

- `translation32_counterexample` · line 916 · unverified · axioms unavailable

```lean
theorem translation32_counterexample :
    cell 782 54 24 2 = false ∧ cell 782 86 56 2 = true
```

### [`Dyadic.lean`](lean/Dyadic.lean)

**verified.**

- `A284024Work.update_eq` · line 48 · verified · axioms `propext`

```lean
A284024Work.update_eq (c e w n s : Bool) :
  A284024Work.update c e w n s =
    (decide (e.toNat + w.toNat + n.toNat + s.toNat = 1) || decide (e.toNat + w.toNat + n.toNat + s.toNat = 4) ||
      c && decide (e.toNat + w.toNat + n.toNat + s.toNat = 0))
```

- `A284024Work.update_idempotent` · line 55 · verified · axioms `propext`

```lean
A284024Work.update_idempotent (c e w n s : Bool) :
  A284024Work.update (A284024Work.update c e w n s) e w n s = A284024Work.update c e w n s
```

- `A284024Work.update_isolated` · line 59 · verified · axioms `propext`

```lean
A284024Work.update_isolated (c : Bool) : A284024Work.update c false false false false = c
```

- `A284024Work.cell_step` · line 62 · verified · axioms `propext`

```lean
A284024Work.cell_step (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j =
    A284024Work.update (OMA.S_oeis_a284024.cell 782 t i j) (OMA.S_oeis_a284024.cell 782 t (i + 1) j)
      (OMA.S_oeis_a284024.cell 782 t (i - 1) j) (OMA.S_oeis_a284024.cell 782 t i (j + 1))
      (OMA.S_oeis_a284024.cell 782 t i (j - 1))
```

- `A284024Work.paired` · line 67 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.paired (t : ℕ) (i j : ℤ) (h : (↑t - i - j) % 2 = 0) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.inactive_on_count` · line 83 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_on_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hon : OMA.S_oeis_a284024.cell 782 t i j = true) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 1 ∨ s = 4
```

- `A284024Work.inactive_off_count` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_off_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hoff : OMA.S_oeis_a284024.cell 782 t i j = false) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 2 ∨ s = 3
```

- `A284024Work.coordinate_cases` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.coordinate_cases (i : ℤ) :
  i = 0 ∨ i = 1 ∨ i = -1 ∨ i % 2 = 0 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0 ∨ i % 2 = 1 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0
```

- `A284024Work.stalled_fixed` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_fixed (i j : ℤ) :
  A284024Work.update (A284024Work.stalled i j) (A284024Work.stalled (i + 1) j) (A284024Work.stalled (i - 1) j)
      (A284024Work.stalled i (j + 1)) (A284024Work.stalled i (j - 1)) =
    A284024Work.stalled i j
```

- `A284024Work.stalled_axis` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_axis (i : ℤ) : A284024Work.stalled i 0 = decide (i = 0)
```

- `A284024Work.stalled_support` · line 133 · verified · axioms none

```lean
A284024Work.stalled_support : A284024Work.stalled 2 1 = false
```

- `A284024Work.stalled_diagonal` · line 135 · verified · axioms none

```lean
A284024Work.stalled_diagonal : A284024Work.stalled 1 1 = true
```

- `A284024Work.stalled_swap` · line 137 · verified · axioms `propext`

```lean
A284024Work.stalled_swap (i j : ℤ) : A284024Work.stalled j i = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_i` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_i (i j : ℤ) : A284024Work.stalled (-i) j = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_j` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_j (i j : ℤ) : A284024Work.stalled i (-j) = A284024Work.stalled i j
```

- `A284024Work.stalled_evolve` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_evolve (t : ℕ) (i j : ℤ) : A284024Work.evolve A284024Work.stalled t i j = A284024Work.stalled i j
```

- `A284024Work.stationary_clock_countermodel` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stationary_clock_countermodel :
  (∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 0 0 = true) ∧
    (∀ (t : ℕ) (i : ℤ), i ≠ 0 → A284024Work.evolve A284024Work.stalled t i 0 = false) ∧
      ∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 2 1 = false
```

- `A284024Work.normalize_fixed` · line 176 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.normalize_fixed (f : ℤ → ℤ → Bool) (p i j : ℤ) (hp : (p - i - j) % 2 = 0) :
  A284024Work.fieldUpdate (A284024Work.normalize f p) i j = A284024Work.normalize f p i j
```

- `A284024Work.paired_of_fixed` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.paired_of_fixed (f : ℤ → ℤ → Bool) (p : ℤ)
  (hf : ∀ (i j : ℤ), (p - i - j) % 2 = 0 → A284024Work.fieldUpdate f i j = f i j) (t : ℕ) (i j : ℤ)
  (hp : (p + ↑t - i - j) % 2 = 0) : A284024Work.evolve f (t + 1) i j = A284024Work.evolve f t i j
```

- `A284024Work.normalize_paired` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_paired (f : ℤ → ℤ → Bool) (p : ℤ) (t : ℕ) (i j : ℤ) (hp : (p + ↑t - i - j) % 2 = 0) :
  A284024Work.evolve (A284024Work.normalize f p) (t + 1) i j = A284024Work.evolve (A284024Work.normalize f p) t i j
```

- `A284024Work.negLeft` · line 210 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negLeft (i : ℤ) : -i + 1 = -(i - 1)
```

- `A284024Work.negRight` · line 212 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negRight (i : ℤ) : -i - 1 = -(i + 1)
```

- `A284024Work.cell_neg_i` · line 215 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_i (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t (-i) j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_neg_j` · line 225 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_j (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t i (-j) = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_swap` · line 235 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_swap (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t j i = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_natAbs` · line 245 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_natAbs (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t ↑i.natAbs ↑j.natAbs
```

- `A284024Work.rowUpdate_bit` · line 262 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.rowUpdate_bit (c e w n s x : ℕ) :
  (A284024Work.rowUpdate c e w n s).testBit x =
    A284024Work.update (c.testBit x) (e.testBit x) (w.testBit x) (n.testBit x) (s.testBit x)
```

- `A284024Work.one_bit` · line 271 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.one_bit (x : ℕ) : Nat.testBit 1 x = decide (x = 0)
```

- `A284024Work.westRow_bit` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.westRow_bit (c x : ℕ) : (A284024Work.westRow c).testBit x = c.testBit (A284024Work.reflectedPred x)
```

- `A284024Work.line_trial` · line 293 · verified · axioms `propext`

```lean
A284024Work.line_trial : (A284024Work.lineState 65 2112 30).testBit (2112 + 2 + 65) = true
```

- `A284024Work.line_trial_100` · line 298 · verified · axioms `propext`

```lean
A284024Work.line_trial_100 : (A284024Work.lineState 205 21012 100).testBit (21012 + 2 + 205) = true
```

- `A284024Work.embedZ_nonneg` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_nonneg (N S : ℕ) (i j : ℤ) (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) : 0 ≤ A284024Work.embedZ N S i j
```

- `A284024Work.embedZ_interior` · line 311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_interior (N S : ℕ) (i j : ℤ) (hi : i.natAbs < N) (hj : j.natAbs < N) :
  ↑S + 1 ≤ A284024Work.embedZ N S i j
```

- `A284024Work.embedZ_initial` · line 319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_initial (N S : ℕ) (hS : N < S) (i j : ℤ) (hi : i.natAbs ≤ N) :
  A284024Work.embedZ N S i j = ↑N * (↑S + 1) ↔ i = 0 ∧ j = 0
```

- `A284024Work.embed_steps` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embed_steps (N S : ℕ) (i j : ℤ) (hi : i.natAbs < N) (hj : j.natAbs < N) :
  A284024Work.embed N S (i + 1) j = A284024Work.embed N S i j + 1 ∧
    A284024Work.embed N S (i - 1) j = A284024Work.embed N S i j - 1 ∧
      A284024Work.embed N S i (j + 1) = A284024Work.embed N S i j + S ∧
        A284024Work.embed N S i (j - 1) = A284024Work.embed N S i j - S ∧
          S ≤ A284024Work.embed N S i j ∧ 1 ≤ A284024Work.embed N S i j
```

- `A284024Work.lineStep_bit` · line 356 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.lineStep_bit (S v k : ℕ) (hS : S ≤ k) (h1 : 1 ≤ k) :
  (A284024Work.lineStep S v).testBit k =
    A284024Work.update (v.testBit k) (v.testBit (k + 1)) (v.testBit (k - 1)) (v.testBit (k + S)) (v.testBit (k - S))
```

- `A284024Work.line_initial` · line 361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.line_initial (N S : ℕ) (hS : N < S) (i j : ℤ) (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) :
  OMA.S_oeis_a284024.cell 782 0 i j = (A284024Work.lineState S (N * (S + 1)) 0).testBit (A284024Work.embed N S i j)
```

- `A284024Work.cell_line` · line 373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.cell_line (N S : ℕ) (hS : N < S) (t : ℕ) (i j : ℤ) (hi : t + i.natAbs ≤ N) (hj : t + j.natAbs ≤ N) :
  OMA.S_oeis_a284024.cell 782 t i j = (A284024Work.lineState S (N * (S + 1)) t).testBit (A284024Work.embed N S i j)
```

- `A284024Work.line_trial_500` · line 387 · verified · axioms `propext`

```lean
A284024Work.line_trial_500 : (A284024Work.lineState 503 253008 500).testBit 253513 = true
```

- `A284024Work.support_at_500` · line 390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.support_at_500 : OMA.S_oeis_a284024.cell 782 500 2 1 = true
```

- `A284024Work.a_eq_line` · line 398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.a_eq_line (N S n : ℕ) (hS : N < S) (hN : 2 * n ≤ N) : OMA.S_oeis_a284024.a n = A284024Work.lineA N S n
```

- `A284024Work.east_outside` · line 416 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.east_outside (t : ℕ) (i j : ℤ) (h : ↑t < i) : OMA.S_oeis_a284024.cell 782 t i j = false
```

- `A284024Work.frame_advance` · line 427 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.frame_advance (T P L : ℕ) (h : A284024Work.FrameEq T P L) : A284024Work.FrameEq (T + 1) P L
```

- `A284024Work.frame_forever` · line 437 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.frame_forever (T P L : ℕ) (h : A284024Work.FrameEq T P L) (k : ℕ) : A284024Work.FrameEq (T + k) P L
```

- `A284024Work.cell_abs_j` · line 442 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_abs_j (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t i ↑j.natAbs
```

- `A284024Work.frame64_certificate` · line 451 · verified · axioms `propext`

```lean
A284024Work.frame64_certificate (d y : Fin 65) :
  ↑d + ↑y ≤ 64 →
    (A284024Work.lineState 309 (308 * 310) 154).testBit (A284024Work.embed 308 309 (154 - ↑↑d) ↑↑y) =
      (A284024Work.lineState 309 (308 * 310) 90).testBit (A284024Work.embed 308 309 (90 - ↑↑d) ↑↑y)
```

- `A284024Work.frame64_initial` · line 456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.frame64_initial : A284024Work.FrameEq 90 64 64
```

- `A284024Work.frame64_periodic` · line 469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.frame64_periodic (t : ℕ) (ht : 90 ≤ t) (d j : ℤ) (hd : d + ↑j.natAbs ≤ 64) :
  OMA.S_oeis_a284024.cell 782 (t + 64) (↑(t + 64) - d) j = OMA.S_oeis_a284024.cell 782 t (↑t - d) j
```

- `A284024Work.sheared_translation64` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.sheared_translation64 (k x y : ℕ) (hdepth : 2 * k + 2 * y ≤ 64) (ht : 90 ≤ 2 * k + x + y) :
  OMA.S_oeis_a284024.cell 782 (2 * k + x + y + 64) ↑(x + 64) ↑y = OMA.S_oeis_a284024.cell 782 (2 * k + x + y) ↑x ↑y
```

- `A284024Work.bool_map_cube` · line 482 · verified · axioms `propext`

```lean
A284024Work.bool_map_cube (f : Bool → Bool) (b : Bool) : f (f (f b)) = f b
```

- `A284024Work.drive_add` · line 489 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.drive_add (f : ℕ → Bool → Bool) (t m n : ℕ) (b : Bool) :
  A284024Work.drive f t (m + n) b = A284024Work.drive f (t + m) n (A284024Work.drive f t m b)
```

- `A284024Work.drive_periodic` · line 499 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.drive_periodic (f : ℕ → Bool → Bool) (T P : ℕ) (hf : ∀ (t : ℕ), T ≤ t → f (t + P) = f t) (t n : ℕ)
  (ht : T ≤ t) (b : Bool) : A284024Work.drive f (t + P) n b = A284024Work.drive f t n b
```

- `A284024Work.drive_sequence` · line 508 · verified · axioms `propext`

```lean
A284024Work.drive_sequence (f : ℕ → Bool → Bool) (x : ℕ → Bool) (hx : ∀ (t : ℕ), x (t + 1) = f t (x t)) (t n : ℕ) :
  A284024Work.drive f t n (x t) = x (t + n)
```

- `A284024Work.driven_eventual_period` · line 514 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.driven_eventual_period (f : ℕ → Bool → Bool) (x : ℕ → Bool) (hx : ∀ (t : ℕ), x (t + 1) = f t (x t))
  (T P : ℕ) (hf : ∀ (t : ℕ), T ≤ t → f (t + P) = f t) (n : ℕ) (hn : T + P ≤ n) : x (n + 2 * P) = x n
```

- `A284024Work.front_step` · line 538 · verified · axioms `propext`

```lean
A284024Work.front_step (t : ℕ) (d j : ℤ) :
  A284024Work.front (t + 1) d j =
    A284024Work.update (A284024Work.front t (d - 1) j) (A284024Work.front t (d - 2) j) (A284024Work.front t d j)
      (A284024Work.front t (d - 1) (j + 1)) (A284024Work.front t (d - 1) (j - 1))
```

- `A284024Work.front_negative` · line 545 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.front_negative (t : ℕ) (d j : ℤ) (hd : d < 0) : A284024Work.front t d j = false
```

- `A284024Work.front_zero_step` · line 548 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.front_zero_step (t : ℕ) (j : ℤ) : A284024Work.front (t + 1) 0 j = A284024Work.front t 0 j
```

- `A284024Work.front_dyadic_period` · line 555 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.front_dyadic_period (d t : ℕ) (ht : 2 ^ d - 1 ≤ t) (r j : ℤ) (hr : r ≤ ↑d) :
  A284024Work.front (t + 2 ^ d) r j = A284024Work.front t r j
```

### [`Finite.lean`](lean/Finite.lean)

**verified.**

- `A284024Work.update_eq` · line 48 · verified · axioms `propext`

```lean
A284024Work.update_eq (c e w n s : Bool) :
  A284024Work.update c e w n s =
    (decide (e.toNat + w.toNat + n.toNat + s.toNat = 1) || decide (e.toNat + w.toNat + n.toNat + s.toNat = 4) ||
      c && decide (e.toNat + w.toNat + n.toNat + s.toNat = 0))
```

- `A284024Work.update_idempotent` · line 55 · verified · axioms `propext`

```lean
A284024Work.update_idempotent (c e w n s : Bool) :
  A284024Work.update (A284024Work.update c e w n s) e w n s = A284024Work.update c e w n s
```

- `A284024Work.update_isolated` · line 59 · verified · axioms `propext`

```lean
A284024Work.update_isolated (c : Bool) : A284024Work.update c false false false false = c
```

- `A284024Work.cell_step` · line 62 · verified · axioms `propext`

```lean
A284024Work.cell_step (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j =
    A284024Work.update (OMA.S_oeis_a284024.cell 782 t i j) (OMA.S_oeis_a284024.cell 782 t (i + 1) j)
      (OMA.S_oeis_a284024.cell 782 t (i - 1) j) (OMA.S_oeis_a284024.cell 782 t i (j + 1))
      (OMA.S_oeis_a284024.cell 782 t i (j - 1))
```

- `A284024Work.paired` · line 67 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.paired (t : ℕ) (i j : ℤ) (h : (↑t - i - j) % 2 = 0) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.inactive_on_count` · line 83 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_on_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hon : OMA.S_oeis_a284024.cell 782 t i j = true) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 1 ∨ s = 4
```

- `A284024Work.inactive_off_count` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_off_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hoff : OMA.S_oeis_a284024.cell 782 t i j = false) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 2 ∨ s = 3
```

- `A284024Work.coordinate_cases` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.coordinate_cases (i : ℤ) :
  i = 0 ∨ i = 1 ∨ i = -1 ∨ i % 2 = 0 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0 ∨ i % 2 = 1 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0
```

- `A284024Work.stalled_fixed` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_fixed (i j : ℤ) :
  A284024Work.update (A284024Work.stalled i j) (A284024Work.stalled (i + 1) j) (A284024Work.stalled (i - 1) j)
      (A284024Work.stalled i (j + 1)) (A284024Work.stalled i (j - 1)) =
    A284024Work.stalled i j
```

- `A284024Work.stalled_axis` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_axis (i : ℤ) : A284024Work.stalled i 0 = decide (i = 0)
```

- `A284024Work.stalled_support` · line 132 · verified · axioms none

```lean
A284024Work.stalled_support : A284024Work.stalled 2 1 = false
```

- `A284024Work.stalled_diagonal` · line 134 · verified · axioms none

```lean
A284024Work.stalled_diagonal : A284024Work.stalled 1 1 = true
```

- `A284024Work.stalled_swap` · line 136 · verified · axioms `propext`

```lean
A284024Work.stalled_swap (i j : ℤ) : A284024Work.stalled j i = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_i` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_i (i j : ℤ) : A284024Work.stalled (-i) j = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_j` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_j (i j : ℤ) : A284024Work.stalled i (-j) = A284024Work.stalled i j
```

- `A284024Work.stalled_evolve` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_evolve (t : ℕ) (i j : ℤ) : A284024Work.evolve A284024Work.stalled t i j = A284024Work.stalled i j
```

- `A284024Work.stationary_clock_countermodel` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stationary_clock_countermodel :
  (∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 0 0 = true) ∧
    (∀ (t : ℕ) (i : ℤ), i ≠ 0 → A284024Work.evolve A284024Work.stalled t i 0 = false) ∧
      ∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 2 1 = false
```

- `A284024Work.normalize_fixed` · line 175 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.normalize_fixed (f : ℤ → ℤ → Bool) (p i j : ℤ) (hp : (p - i - j) % 2 = 0) :
  A284024Work.fieldUpdate (A284024Work.normalize f p) i j = A284024Work.normalize f p i j
```

- `A284024Work.paired_of_fixed` · line 185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.paired_of_fixed (f : ℤ → ℤ → Bool) (p : ℤ)
  (hf : ∀ (i j : ℤ), (p - i - j) % 2 = 0 → A284024Work.fieldUpdate f i j = f i j) (t : ℕ) (i j : ℤ)
  (hp : (p + ↑t - i - j) % 2 = 0) : A284024Work.evolve f (t + 1) i j = A284024Work.evolve f t i j
```

- `A284024Work.normalize_paired` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_paired (f : ℤ → ℤ → Bool) (p : ℤ) (t : ℕ) (i j : ℤ) (hp : (p + ↑t - i - j) % 2 = 0) :
  A284024Work.evolve (A284024Work.normalize f p) (t + 1) i j = A284024Work.evolve (A284024Work.normalize f p) t i j
```

- `A284024Work.negLeft` · line 209 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negLeft (i : ℤ) : -i + 1 = -(i - 1)
```

- `A284024Work.negRight` · line 211 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negRight (i : ℤ) : -i - 1 = -(i + 1)
```

- `A284024Work.cell_neg_i` · line 214 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_i (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t (-i) j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_neg_j` · line 224 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_j (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t i (-j) = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_swap` · line 234 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_swap (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t j i = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_natAbs` · line 244 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_natAbs (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t ↑i.natAbs ↑j.natAbs
```

- `A284024Work.cell_outside` · line 256 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) : OMA.S_oeis_a284024.cell 782 t i j = false
```

- `A284024Work.finite_certificate` · line 370 · verified · axioms `propext`

```lean
A284024Work.finite_certificate (t : Fin 86) (x : Fin (↑t + 2)) (y : Fin (↑t + 2 - ↑x)) :
  A284024Work.gridStep ↑t ↑x ↑y = A284024Work.finiteGrid (↑t + 1) ↑x ↑y
```

- `A284024Work.grid_step_ok` · line 375 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.grid_step_ok (t x y : ℕ) (ht : t < 86) (hxy : x + y ≤ t + 1) :
  A284024Work.gridStep t x y = A284024Work.finiteGrid (t + 1) x y
```

- `A284024Work.natAbs_pred` · line 379 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.natAbs_pred (x : ℕ) : (↑x - 1).natAbs = A284024Work.reflectedPred x
```

- `A284024Work.finiteGrid_eq` · line 382 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.finiteGrid_eq (t : ℕ) (ht : t ≤ 86) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 t i j = A284024Work.finiteGrid t i.natAbs j.natAbs
```

### [`Frame.lean`](lean/Frame.lean)

**verified.**

- `A284024Work.update_eq` · line 48 · verified · axioms `propext`

```lean
A284024Work.update_eq (c e w n s : Bool) :
  A284024Work.update c e w n s =
    (decide (e.toNat + w.toNat + n.toNat + s.toNat = 1) || decide (e.toNat + w.toNat + n.toNat + s.toNat = 4) ||
      c && decide (e.toNat + w.toNat + n.toNat + s.toNat = 0))
```

- `A284024Work.update_idempotent` · line 55 · verified · axioms `propext`

```lean
A284024Work.update_idempotent (c e w n s : Bool) :
  A284024Work.update (A284024Work.update c e w n s) e w n s = A284024Work.update c e w n s
```

- `A284024Work.update_isolated` · line 59 · verified · axioms `propext`

```lean
A284024Work.update_isolated (c : Bool) : A284024Work.update c false false false false = c
```

- `A284024Work.cell_step` · line 62 · verified · axioms `propext`

```lean
A284024Work.cell_step (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j =
    A284024Work.update (OMA.S_oeis_a284024.cell 782 t i j) (OMA.S_oeis_a284024.cell 782 t (i + 1) j)
      (OMA.S_oeis_a284024.cell 782 t (i - 1) j) (OMA.S_oeis_a284024.cell 782 t i (j + 1))
      (OMA.S_oeis_a284024.cell 782 t i (j - 1))
```

- `A284024Work.paired` · line 67 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.paired (t : ℕ) (i j : ℤ) (h : (↑t - i - j) % 2 = 0) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.inactive_on_count` · line 83 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_on_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hon : OMA.S_oeis_a284024.cell 782 t i j = true) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 1 ∨ s = 4
```

- `A284024Work.inactive_off_count` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_off_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hoff : OMA.S_oeis_a284024.cell 782 t i j = false) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 2 ∨ s = 3
```

- `A284024Work.coordinate_cases` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.coordinate_cases (i : ℤ) :
  i = 0 ∨ i = 1 ∨ i = -1 ∨ i % 2 = 0 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0 ∨ i % 2 = 1 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0
```

- `A284024Work.stalled_fixed` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_fixed (i j : ℤ) :
  A284024Work.update (A284024Work.stalled i j) (A284024Work.stalled (i + 1) j) (A284024Work.stalled (i - 1) j)
      (A284024Work.stalled i (j + 1)) (A284024Work.stalled i (j - 1)) =
    A284024Work.stalled i j
```

- `A284024Work.stalled_axis` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_axis (i : ℤ) : A284024Work.stalled i 0 = decide (i = 0)
```

- `A284024Work.stalled_support` · line 133 · verified · axioms none

```lean
A284024Work.stalled_support : A284024Work.stalled 2 1 = false
```

- `A284024Work.stalled_diagonal` · line 135 · verified · axioms none

```lean
A284024Work.stalled_diagonal : A284024Work.stalled 1 1 = true
```

- `A284024Work.stalled_swap` · line 137 · verified · axioms `propext`

```lean
A284024Work.stalled_swap (i j : ℤ) : A284024Work.stalled j i = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_i` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_i (i j : ℤ) : A284024Work.stalled (-i) j = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_j` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_j (i j : ℤ) : A284024Work.stalled i (-j) = A284024Work.stalled i j
```

- `A284024Work.stalled_evolve` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_evolve (t : ℕ) (i j : ℤ) : A284024Work.evolve A284024Work.stalled t i j = A284024Work.stalled i j
```

- `A284024Work.stationary_clock_countermodel` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stationary_clock_countermodel :
  (∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 0 0 = true) ∧
    (∀ (t : ℕ) (i : ℤ), i ≠ 0 → A284024Work.evolve A284024Work.stalled t i 0 = false) ∧
      ∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 2 1 = false
```

- `A284024Work.normalize_fixed` · line 176 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.normalize_fixed (f : ℤ → ℤ → Bool) (p i j : ℤ) (hp : (p - i - j) % 2 = 0) :
  A284024Work.fieldUpdate (A284024Work.normalize f p) i j = A284024Work.normalize f p i j
```

- `A284024Work.paired_of_fixed` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.paired_of_fixed (f : ℤ → ℤ → Bool) (p : ℤ)
  (hf : ∀ (i j : ℤ), (p - i - j) % 2 = 0 → A284024Work.fieldUpdate f i j = f i j) (t : ℕ) (i j : ℤ)
  (hp : (p + ↑t - i - j) % 2 = 0) : A284024Work.evolve f (t + 1) i j = A284024Work.evolve f t i j
```

- `A284024Work.normalize_paired` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_paired (f : ℤ → ℤ → Bool) (p : ℤ) (t : ℕ) (i j : ℤ) (hp : (p + ↑t - i - j) % 2 = 0) :
  A284024Work.evolve (A284024Work.normalize f p) (t + 1) i j = A284024Work.evolve (A284024Work.normalize f p) t i j
```

- `A284024Work.negLeft` · line 210 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negLeft (i : ℤ) : -i + 1 = -(i - 1)
```

- `A284024Work.negRight` · line 212 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negRight (i : ℤ) : -i - 1 = -(i + 1)
```

- `A284024Work.cell_neg_i` · line 215 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_i (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t (-i) j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_neg_j` · line 225 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_j (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t i (-j) = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_swap` · line 235 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_swap (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t j i = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_natAbs` · line 245 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_natAbs (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t ↑i.natAbs ↑j.natAbs
```

- `A284024Work.rowUpdate_bit` · line 262 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.rowUpdate_bit (c e w n s x : ℕ) :
  (A284024Work.rowUpdate c e w n s).testBit x =
    A284024Work.update (c.testBit x) (e.testBit x) (w.testBit x) (n.testBit x) (s.testBit x)
```

- `A284024Work.one_bit` · line 271 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.one_bit (x : ℕ) : Nat.testBit 1 x = decide (x = 0)
```

- `A284024Work.westRow_bit` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.westRow_bit (c x : ℕ) : (A284024Work.westRow c).testBit x = c.testBit (A284024Work.reflectedPred x)
```

- `A284024Work.line_trial` · line 293 · verified · axioms `propext`

```lean
A284024Work.line_trial : (A284024Work.lineState 65 2112 30).testBit (2112 + 2 + 65) = true
```

- `A284024Work.line_trial_100` · line 298 · verified · axioms `propext`

```lean
A284024Work.line_trial_100 : (A284024Work.lineState 205 21012 100).testBit (21012 + 2 + 205) = true
```

- `A284024Work.embedZ_nonneg` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_nonneg (N S : ℕ) (i j : ℤ) (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) : 0 ≤ A284024Work.embedZ N S i j
```

- `A284024Work.embedZ_interior` · line 311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_interior (N S : ℕ) (i j : ℤ) (hi : i.natAbs < N) (hj : j.natAbs < N) :
  ↑S + 1 ≤ A284024Work.embedZ N S i j
```

- `A284024Work.embedZ_initial` · line 319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_initial (N S : ℕ) (hS : N < S) (i j : ℤ) (hi : i.natAbs ≤ N) :
  A284024Work.embedZ N S i j = ↑N * (↑S + 1) ↔ i = 0 ∧ j = 0
```

- `A284024Work.embed_steps` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embed_steps (N S : ℕ) (i j : ℤ) (hi : i.natAbs < N) (hj : j.natAbs < N) :
  A284024Work.embed N S (i + 1) j = A284024Work.embed N S i j + 1 ∧
    A284024Work.embed N S (i - 1) j = A284024Work.embed N S i j - 1 ∧
      A284024Work.embed N S i (j + 1) = A284024Work.embed N S i j + S ∧
        A284024Work.embed N S i (j - 1) = A284024Work.embed N S i j - S ∧
          S ≤ A284024Work.embed N S i j ∧ 1 ≤ A284024Work.embed N S i j
```

- `A284024Work.lineStep_bit` · line 356 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.lineStep_bit (S v k : ℕ) (hS : S ≤ k) (h1 : 1 ≤ k) :
  (A284024Work.lineStep S v).testBit k =
    A284024Work.update (v.testBit k) (v.testBit (k + 1)) (v.testBit (k - 1)) (v.testBit (k + S)) (v.testBit (k - S))
```

- `A284024Work.line_initial` · line 361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.line_initial (N S : ℕ) (hS : N < S) (i j : ℤ) (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) :
  OMA.S_oeis_a284024.cell 782 0 i j = (A284024Work.lineState S (N * (S + 1)) 0).testBit (A284024Work.embed N S i j)
```

- `A284024Work.cell_line` · line 373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.cell_line (N S : ℕ) (hS : N < S) (t : ℕ) (i j : ℤ) (hi : t + i.natAbs ≤ N) (hj : t + j.natAbs ≤ N) :
  OMA.S_oeis_a284024.cell 782 t i j = (A284024Work.lineState S (N * (S + 1)) t).testBit (A284024Work.embed N S i j)
```

- `A284024Work.line_trial_500` · line 387 · verified · axioms `propext`

```lean
A284024Work.line_trial_500 : (A284024Work.lineState 503 253008 500).testBit 253513 = true
```

- `A284024Work.support_at_500` · line 390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.support_at_500 : OMA.S_oeis_a284024.cell 782 500 2 1 = true
```

- `A284024Work.a_eq_line` · line 398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.a_eq_line (N S n : ℕ) (hS : N < S) (hN : 2 * n ≤ N) : OMA.S_oeis_a284024.a n = A284024Work.lineA N S n
```

- `A284024Work.east_outside` · line 416 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.east_outside (t : ℕ) (i j : ℤ) (h : ↑t < i) : OMA.S_oeis_a284024.cell 782 t i j = false
```

- `A284024Work.frame_advance` · line 427 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.frame_advance (T P L : ℕ) (h : A284024Work.FrameEq T P L) : A284024Work.FrameEq (T + 1) P L
```

- `A284024Work.frame_forever` · line 437 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.frame_forever (T P L : ℕ) (h : A284024Work.FrameEq T P L) (k : ℕ) : A284024Work.FrameEq (T + k) P L
```

- `A284024Work.cell_abs_j` · line 442 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_abs_j (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t i ↑j.natAbs
```

- `A284024Work.frame64_certificate` · line 451 · verified · axioms `propext`

```lean
A284024Work.frame64_certificate (d y : Fin 65) :
  ↑d + ↑y ≤ 64 →
    (A284024Work.lineState 309 (308 * 310) 154).testBit (A284024Work.embed 308 309 (154 - ↑↑d) ↑↑y) =
      (A284024Work.lineState 309 (308 * 310) 90).testBit (A284024Work.embed 308 309 (90 - ↑↑d) ↑↑y)
```

- `A284024Work.frame64_initial` · line 456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.frame64_initial : A284024Work.FrameEq 90 64 64
```

- `A284024Work.frame64_periodic` · line 469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.frame64_periodic (t : ℕ) (ht : 90 ≤ t) (d j : ℤ) (hd : d + ↑j.natAbs ≤ 64) :
  OMA.S_oeis_a284024.cell 782 (t + 64) (↑(t + 64) - d) j = OMA.S_oeis_a284024.cell 782 t (↑t - d) j
```

- `A284024Work.sheared_translation64` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.sheared_translation64 (k x y : ℕ) (hdepth : 2 * k + 2 * y ≤ 64) (ht : 90 ≤ 2 * k + x + y) :
  OMA.S_oeis_a284024.cell 782 (2 * k + x + y + 64) ↑(x + 64) ↑y = OMA.S_oeis_a284024.cell 782 (2 * k + x + y) ↑x ↑y
```

### [`FringeCounter.lean`](lean/unverified/FringeCounter.lean)

**unverified — fails.**

First error

> Tactic `rewrite` failed: Did not find an occurrence of the pattern
>   flipSite (max i.natAbs j.natAbs) (min i.natAbs j.natAbs)
> in the target expression
>   (have x := max i.natAbs j.natAbs;
>     have y := min i.natAbs j.natAbs;
>     if flipSite x y = true then !(packedRow 100 y).testBit x else (packedRow 100 y).testBit x) =
>     cell 782 100 i j
> 
> i j : ℤ
> h : 20 < max i.natAbs j.natAbs
> hf : flipSite (max i.natAbs j.natAbs) (min i.natAbs j.natAbs) = false
> ⊢ (have x := max i.natAbs j.natAbs;
>     have y := min i.natAbs j.natAbs;
>     if flipSite x y = true then !(packedRow 100 y).testBit x else (packedRow 100 y).testBit x) =
>     cell 782 100 i j

- `update_eq` · line 36 · unverified · axioms unavailable

```lean
theorem update_eq (c e w n s : Bool) :
    update c e w n s =
      (decide (e.toNat + w.toNat + n.toNat + s.toNat = 1) ||
       decide (e.toNat + w.toNat + n.toNat + s.toNat = 4) ||
       (c && decide (e.toNat + w.toNat + n.toNat + s.toNat = 0)))
```

- `update_idempotent` · line 43 · unverified · axioms unavailable

```lean
theorem update_idempotent (c e w n s : Bool) :
    update (update c e w n s) e w n s = update c e w n s
```

- `update_isolated` · line 47 · unverified · axioms unavailable

```lean
theorem update_isolated (c : Bool) : update c false false false false = c
```

- `cell_step` · line 50 · unverified · axioms unavailable

```lean
theorem cell_step (t : ℕ) (i j : ℤ) :
    cell 782 (t+1) i j = update (cell 782 t i j) (cell 782 t (i+1) j)
      (cell 782 t (i-1) j) (cell 782 t i (j+1)) (cell 782 t i (j-1))
```

- `paired` · line 55 · unverified · axioms unavailable

```lean
theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j
```

- `inactive_on_count` · line 72 · unverified · axioms unavailable

```lean
theorem inactive_on_count (t : ℕ) (i j : ℤ)
    (hphase : ((t : ℤ) - i - j) % 2 = 0)
    (hon : cell 782 t i j = true) :
    let s
```

- `inactive_off_count` · line 87 · unverified · axioms unavailable

```lean
theorem inactive_off_count (t : ℕ) (i j : ℤ)
    (hphase : ((t : ℤ) - i - j) % 2 = 0)
    (hoff : cell 782 t i j = false) :
    let s
```

- `coordinate_cases` · line 104 · unverified · axioms unavailable

```lean
private theorem coordinate_cases (i : ℤ) :
    i = 0 ∨ i = 1 ∨ i = -1 ∨
    (i % 2 = 0 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0) ∨
    (i % 2 = 1 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0)
```

- `stalled_fixed` · line 109 · unverified · axioms unavailable

```lean
theorem stalled_fixed (i j : ℤ) :
    update (stalled i j) (stalled (i+1) j) (stalled (i-1) j)
      (stalled i (j+1)) (stalled i (j-1)) = stalled i j
```

- `stalled_axis` · line 119 · unverified · axioms unavailable

```lean
theorem stalled_axis (i : ℤ) : stalled i 0 = decide (i = 0)
```

- `stalled_support` · line 121 · unverified · axioms unavailable

```lean
theorem stalled_support : stalled 2 1 = false
```

- `stalled_diagonal` · line 123 · unverified · axioms unavailable

```lean
theorem stalled_diagonal : stalled 1 1 = true
```

- `stalled_swap` · line 126 · unverified · axioms unavailable

```lean
theorem stalled_swap (i j : ℤ) : stalled j i = stalled i j
```

- `stalled_neg_i` · line 129 · unverified · axioms unavailable

```lean
theorem stalled_neg_i (i j : ℤ) : stalled (-i) j = stalled i j
```

- `stalled_neg_j` · line 137 · unverified · axioms unavailable

```lean
theorem stalled_neg_j (i j : ℤ) : stalled i (-j) = stalled i j
```

- `stalled_evolve` · line 146 · unverified · axioms unavailable

```lean
theorem stalled_evolve (t : ℕ) (i j : ℤ) : evolve stalled t i j = stalled i j
```

- `stationary_clock_countermodel` · line 152 · unverified · axioms unavailable

```lean
theorem stationary_clock_countermodel :
    (∀ t : ℕ, evolve stalled t 0 0 = true) ∧
    (∀ t : ℕ, ∀ i : ℤ, i ≠ 0 → evolve stalled t i 0 = false) ∧
    (∀ t : ℕ, evolve stalled t 2 1 = false)
```

- `normalize_fixed` · line 164 · unverified · axioms unavailable

```lean
theorem normalize_fixed (f : ℤ → ℤ → Bool) (p i j : ℤ)
    (hp : (p-i-j) % 2 = 0) :
    fieldUpdate (normalize f p) i j = normalize f p i j
```

- `paired_of_fixed` · line 174 · unverified · axioms unavailable

```lean
theorem paired_of_fixed (f : ℤ → ℤ → Bool) (p : ℤ)
    (hf : ∀ i j : ℤ, (p-i-j) % 2 = 0 → fieldUpdate f i j = f i j)
    (t : ℕ) (i j : ℤ) (hp : (p+(t:ℤ)-i-j) % 2 = 0) :
    evolve f (t+1) i j = evolve f t i j
```

- `normalize_paired` · line 192 · unverified · axioms unavailable

```lean
theorem normalize_paired (f : ℤ → ℤ → Bool) (p : ℤ) (t : ℕ) (i j : ℤ)
    (hp : (p+(t:ℤ)-i-j) % 2 = 0) :
    evolve (normalize f p) (t+1) i j = evolve (normalize f p) t i j
```

- `negLeft` · line 198 · unverified · axioms unavailable

```lean
lemma negLeft (i : ℤ) : -i + 1 = -(i - 1)
```

- `negRight` · line 200 · unverified · axioms unavailable

```lean
lemma negRight (i : ℤ) : -i - 1 = -(i + 1)
```

- `cell_neg_i` · line 203 · unverified · axioms unavailable

```lean
lemma cell_neg_i (t : ℕ) (i j : ℤ) : cell 782 t (-i) j = cell 782 t i j
```

- `cell_neg_j` · line 213 · unverified · axioms unavailable

```lean
lemma cell_neg_j (t : ℕ) (i j : ℤ) : cell 782 t i (-j) = cell 782 t i j
```

- `cell_swap` · line 223 · unverified · axioms unavailable

```lean
lemma cell_swap (t : ℕ) (i j : ℤ) : cell 782 t j i = cell 782 t i j
```

- `cell_natAbs` · line 233 · unverified · axioms unavailable

```lean
lemma cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t (i.natAbs : ℤ) (j.natAbs : ℤ)
```

- `rowUpdate_bit` · line 250 · unverified · axioms unavailable

```lean
theorem rowUpdate_bit (c e w n s x : ℕ) :
    (rowUpdate c e w n s).testBit x =
      update (c.testBit x) (e.testBit x) (w.testBit x) (n.testBit x) (s.testBit x)
```

- `one_bit` · line 259 · unverified · axioms unavailable

```lean
theorem one_bit (x : ℕ) : (1 : ℕ).testBit x = decide (x=0)
```

- `westRow_bit` · line 266 · unverified · axioms unavailable

```lean
theorem westRow_bit (c x : ℕ) : (westRow c).testBit x = c.testBit (reflectedPred x)
```

- `packedStep_bit` · line 381 · unverified · axioms unavailable

```lean
theorem packedStep_bit (t x y : ℕ) :
    (packedStep t y).testBit x =
    update ((packedRow t y).testBit x) ((packedRow t y).testBit (x+1))
      ((packedRow t y).testBit (reflectedPred x)) ((packedRow t (y+1)).testBit x)
      ((packedRow t (reflectedPred y)).testBit x)
```

- `packed_certificate` · line 390 · unverified · axioms unavailable

```lean
theorem packed_certificate : ∀ t : Fin 100, ∀ y : Fin (202-t.val),
    packedStep t.val y.val = packedRow (t.val+1) y.val
```

- `packed_step_ok` · line 394 · unverified · axioms unavailable

```lean
theorem packed_step_ok (t y : ℕ) (ht : t < 100) (hy : t+y < 202) :
    packedStep t y = packedRow (t+1) y
```

- `natAbs_pred` · line 398 · unverified · axioms unavailable

```lean
theorem natAbs_pred (x : ℕ) : ((x : ℤ)-1).natAbs = reflectedPred x
```

- `initial_row` · line 401 · unverified · axioms unavailable

```lean
theorem initial_row (y : ℕ) : packedRow 0 y = if y=0 then 1 else 0
```

- `cell_packed` · line 404 · unverified · axioms unavailable

```lean
theorem cell_packed (t : ℕ) (ht : t ≤ 100) (i j : ℤ) (hj : t+j.natAbs ≤ 202) :
    cell 782 t i j = (packedRow t j.natAbs).testBit i.natAbs
```

- `update_swap_ew` · line 427 · unverified · axioms unavailable

```lean
theorem update_swap_ew (c e w n s : Bool) : update c e w n s = update c w e n s
```

- `update_swap_ns` · line 432 · unverified · axioms unavailable

```lean
theorem update_swap_ns (c e w n s : Bool) : update c e w n s = update c e w s n
```

- `abs_neighbors` · line 440 · unverified · axioms unavailable

```lean
theorem abs_neighbors (i : ℤ) :
    ((i+1).natAbs = i.natAbs+1 ∧ (i-1).natAbs = reflectedPred i.natAbs) ∨
    ((i-1).natAbs = i.natAbs+1 ∧ (i+1).natAbs = reflectedPred i.natAbs)
```

- `rowStep_at_integer` · line 446 · unverified · axioms unavailable

```lean
theorem rowStep_at_integer (r : ℕ → ℕ) (i j : ℤ) :
    update ((r j.natAbs).testBit i.natAbs)
      ((r j.natAbs).testBit (i+1).natAbs) ((r j.natAbs).testBit (i-1).natAbs)
      ((r (j+1).natAbs).testBit i.natAbs) ((r (j-1).natAbs).testBit i.natAbs) =
    (rowStep r j.natAbs).testBit i.natAbs
```

- `finite_row_certificate_correct` · line 456 · unverified · axioms unavailable

```lean
theorem finite_row_certificate_correct (f : ℤ → ℤ → Bool) (r : ℕ → ℕ → ℕ) (N B : ℕ)
    (hzero : ∀ i j : ℤ, i.natAbs ≤ B → j.natAbs ≤ B →
      f i j = (r 0 j.natAbs).testBit i.natAbs)
    (hstep : ∀ t : ℕ, t < N → ∀ y : ℕ, t+y < B → rowStep (r t) y = r (t+1) y)
    (t : ℕ) (ht : t ≤ N) (i j : ℤ) (hi : t+i.natAbs ≤ B) (hj : t+j.natAbs ≤ B) :
    evolve f t i j = (r t j.natAbs).testBit i.natAbs
```

- `fieldUpdate_neg_i` · line 474 · unverified · axioms unavailable

```lean
theorem fieldUpdate_neg_i (f : ℤ → ℤ → Bool)
    (hf : ∀ i j, f (-i) j = f i j) (i j : ℤ) :
    fieldUpdate f (-i) j = fieldUpdate f i j
```

- `fieldUpdate_neg_j` · line 481 · unverified · axioms unavailable

```lean
theorem fieldUpdate_neg_j (f : ℤ → ℤ → Bool)
    (hf : ∀ i j, f i (-j) = f i j) (i j : ℤ) :
    fieldUpdate f i (-j) = fieldUpdate f i j
```

- `fieldUpdate_swap` · line 488 · unverified · axioms unavailable

```lean
theorem fieldUpdate_swap (f : ℤ → ℤ → Bool)
    (hf : ∀ i j, f j i = f i j) (i j : ℤ) :
    fieldUpdate f j i = fieldUpdate f i j
```

- `normalize_neg_i` · line 497 · unverified · axioms unavailable

```lean
theorem normalize_neg_i (f : ℤ → ℤ → Bool)
    (hf : ∀ i j, f (-i) j = f i j) (p i j : ℤ) :
    normalize f p (-i) j = normalize f p i j
```

- `normalize_neg_j` · line 504 · unverified · axioms unavailable

```lean
theorem normalize_neg_j (f : ℤ → ℤ → Bool)
    (hf : ∀ i j, f i (-j) = f i j) (p i j : ℤ) :
    normalize f p i (-j) = normalize f p i j
```

- `normalize_swap` · line 511 · unverified · axioms unavailable

```lean
theorem normalize_swap (f : ℤ → ℤ → Bool)
    (hf : ∀ i j, f j i = f i j) (p i j : ℤ) :
    normalize f p j i = normalize f p i j
```

- `field_natAbs` · line 518 · unverified · axioms unavailable

```lean
theorem field_natAbs (f : ℤ → ℤ → Bool)
    (hi : ∀ i j, f (-i) j = f i j) (hj : ∀ i j, f i (-j) = f i j)
    (i j : ℤ) : f i j = f (i.natAbs : ℤ) (j.natAbs : ℤ)
```

- `rawPerturbation_neg_i` · line 541 · unverified · axioms unavailable

```lean
theorem rawPerturbation_neg_i (i j : ℤ) : rawPerturbation (-i) j = rawPerturbation i j
```

- `rawPerturbation_neg_j` · line 544 · unverified · axioms unavailable

```lean
theorem rawPerturbation_neg_j (i j : ℤ) : rawPerturbation i (-j) = rawPerturbation i j
```

- `rawPerturbation_swap` · line 547 · unverified · axioms unavailable

```lean
theorem rawPerturbation_swap (i j : ℤ) : rawPerturbation j i = rawPerturbation i j
```

- `perturbation_neg_i` · line 550 · unverified · axioms unavailable

```lean
theorem perturbation_neg_i (i j : ℤ) : perturbation (-i) j = perturbation i j
```

- `perturbation_neg_j` · line 553 · unverified · axioms unavailable

```lean
theorem perturbation_neg_j (i j : ℤ) : perturbation i (-j) = perturbation i j
```

- `perturbation_swap` · line 556 · unverified · axioms unavailable

```lean
theorem perturbation_swap (i j : ℤ) : perturbation j i = perturbation i j
```

- `perturbation_natAbs` · line 559 · unverified · axioms unavailable

```lean
theorem perturbation_natAbs (i j : ℤ) :
    perturbation i j = perturbation (i.natAbs : ℤ) (j.natAbs : ℤ)
```

- `perturb_initial_certificate` · line 637 · unverified · axioms unavailable

```lean
theorem perturb_initial_certificate : ∀ x y : Fin 71,
    perturbation (x.val : ℤ) (y.val : ℤ) = (perturbRow 0 y.val).testBit x.val
```

- `perturb_step_certificate` · line 643 · unverified · axioms unavailable

```lean
theorem perturb_step_certificate : ∀ t : Fin 67, ∀ y : Fin (70-t.val),
    rowStep (perturbRow t.val) y.val = perturbRow (t.val+1) y.val
```

- `perturb_initial` · line 647 · unverified · axioms unavailable

```lean
theorem perturb_initial (i j : ℤ) (hi : i.natAbs ≤ 70) (hj : j.natAbs ≤ 70) :
    perturbation i j = (perturbRow 0 j.natAbs).testBit i.natAbs
```

- `perturb_step` · line 652 · unverified · axioms unavailable

```lean
theorem perturb_step (t : ℕ) (ht : t < 67) (y : ℕ) (hy : t+y < 70) :
    rowStep (perturbRow t) y = perturbRow (t+1) y
```

- `perturbation_loses_support` · line 656 · unverified · axioms unavailable

```lean
theorem perturbation_loses_support : evolve perturbation 67 2 1 = false
```

- `perturbation_close_certificate` · line 663 · unverified · axioms unavailable

```lean
theorem perturbation_close_certificate : ∀ x y : Fin 20, x.val+y.val < 20 →
    (perturbRow 0 y.val).testBit x.val = (packedRow 100 y.val).testBit x.val
```

- `perturbation_agrees_near_origin` · line 667 · unverified · axioms unavailable

```lean
theorem perturbation_agrees_near_origin (i j : ℤ) (h : i.natAbs+j.natAbs < 20) :
    perturbation i j = cell 782 100 i j
```

- `perturbation_remains_paired` · line 672 · unverified · axioms unavailable

```lean
theorem perturbation_remains_paired (t : ℕ) (i j : ℤ) (h : ((t:ℤ)-i-j)%2=0) :
    evolve perturbation (t+1) i j = evolve perturbation t i j
```

- `a_eq_packed` · line 680 · unverified · axioms unavailable

```lean
theorem a_eq_packed (n : ℕ) (hn : n ≤ 100) : a n = packedA n
```

- `packed_recurrence_prefix` · line 691 · unverified · axioms unavailable

```lean
theorem packed_recurrence_prefix : ∀ n : Fin 101, 33 ≤ n.val →
    packedA n.val = packedA (n.val-1) - packedA (n.val-2) + packedA (n.val-3) +
      100000000*packedA (n.val-8) - 100000000*packedA (n.val-9) +
      100000000*packedA (n.val-10) - 100000000*packedA (n.val-11)
```

- `recurrence_prefix` · line 697 · unverified · axioms unavailable

```lean
theorem recurrence_prefix (n : ℕ) (hn : 33 ≤ n) (hN : n ≤ 100) :
    a n = a (n-1) - a (n-2) + a (n-3) +
      100000000*a (n-8) - 100000000*a (n-9) +
      100000000*a (n-10) - 100000000*a (n-11)
```

- `packed_support_prefix` · line 708 · unverified · axioms unavailable

```lean
theorem packed_support_prefix : ∀ t : Fin 101, 21 ≤ t.val →
    (packedRow t.val 1).testBit 2 = true
```

- `support_prefix` · line 711 · unverified · axioms unavailable

```lean
theorem support_prefix (t : ℕ) (ht : 21 ≤ t) (hN : t ≤ 100) :
    cell 782 t 2 1 = true
```

- `line_trial` · line 725 · unverified · axioms unavailable

```lean
theorem line_trial : (lineState 65 2112 30).testBit (2112+2+65) = true
```

- `line_trial_100` · line 730 · unverified · axioms unavailable

```lean
theorem line_trial_100 : (lineState 205 21012 100).testBit (21012+2+205) = true
```

- `embedZ_nonneg` · line 735 · unverified · axioms unavailable

```lean
theorem embedZ_nonneg (N S : ℕ) (i j : ℤ)
    (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) : 0 ≤ embedZ N S i j
```

- `embedZ_interior` · line 743 · unverified · axioms unavailable

```lean
theorem embedZ_interior (N S : ℕ) (i j : ℤ)
    (hi : i.natAbs < N) (hj : j.natAbs < N) : (S : ℤ)+1 ≤ embedZ N S i j
```

- `embedZ_initial` · line 751 · unverified · axioms unavailable

```lean
theorem embedZ_initial (N S : ℕ) (hS : N < S) (i j : ℤ)
    (hi : i.natAbs ≤ N) : embedZ N S i j = (N : ℤ)*((S : ℤ)+1) ↔ i=0 ∧ j=0
```

- `embed_steps` · line 772 · unverified · axioms unavailable

```lean
theorem embed_steps (N S : ℕ) (i j : ℤ)
    (hi : i.natAbs < N) (hj : j.natAbs < N) :
    embed N S (i+1) j = embed N S i j + 1 ∧
    embed N S (i-1) j = embed N S i j - 1 ∧
    embed N S i (j+1) = embed N S i j + S ∧
    embed N S i (j-1) = embed N S i j - S ∧
    S ≤ embed N S i j ∧ 1 ≤ embed N S i j
```

- `lineStep_bit` · line 788 · unverified · axioms unavailable

```lean
theorem lineStep_bit (S v k : ℕ) (hS : S ≤ k) (h1 : 1 ≤ k) :
    (lineStep S v).testBit k = update (v.testBit k) (v.testBit (k+1))
      (v.testBit (k-1)) (v.testBit (k+S)) (v.testBit (k-S))
```

- `line_initial` · line 793 · unverified · axioms unavailable

```lean
theorem line_initial (N S : ℕ) (hS : N < S) (i j : ℤ)
    (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) :
    cell 782 0 i j = (lineState S (N*(S+1)) 0).testBit (embed N S i j)
```

- `cell_line` · line 805 · unverified · axioms unavailable

```lean
theorem cell_line (N S : ℕ) (hS : N < S) (t : ℕ) (i j : ℤ)
    (hi : t+i.natAbs ≤ N) (hj : t+j.natAbs ≤ N) :
    cell 782 t i j = (lineState S (N*(S+1)) t).testBit (embed N S i j)
```

- `line_trial_500` · line 819 · unverified · axioms unavailable

```lean
theorem line_trial_500 : (lineState 503 253008 500).testBit 253513 = true
```

- `support_at_500` · line 822 · unverified · axioms unavailable

```lean
theorem support_at_500 : cell 782 500 2 1 = true
```

- `a_eq_line` · line 830 · unverified · axioms unavailable

```lean
theorem a_eq_line (N S n : ℕ) (hS : N < S) (hN : 2*n ≤ N) : a n = lineA N S n
```

- `list_getD_le_fold_max` · line 847 · unverified · axioms unavailable

```lean
theorem list_getD_le_fold_max (l : List ℕ) (n : ℕ) :
    l.getD n 0 ≤ l.foldr max 0
```

- `packed_row_100_bound` · line 858 · unverified · axioms unavailable

```lean
theorem packed_row_100_bound (y : ℕ) : packedRow 100 y < 2^103
```

- `rawPerturbation_finite` · line 862 · unverified · axioms unavailable

```lean
theorem rawPerturbation_finite (i j : ℤ) (h : 102 < max i.natAbs j.natAbs) :
    rawPerturbation i j = false
```

- `perturbation_finite` · line 874 · unverified · axioms unavailable

```lean
theorem perturbation_finite (i j : ℤ) (h : 103 < max i.natAbs j.natAbs) :
    perturbation i j = false
```

- `finite_phase_consistent_countermodel` · line 887 · unverified · axioms unavailable

```lean
theorem finite_phase_consistent_countermodel :
    ∃ f : ℤ → ℤ → Bool,
      (∀ i j, 103 < max i.natAbs j.natAbs → f i j = false) ∧
      (∀ i j, f (-i) j = f i j) ∧ (∀ i j, f i (-j) = f i j) ∧
      (∀ i j, f j i = f i j) ∧
      (∀ i j, i.natAbs+j.natAbs < 20 → f i j = cell 782 100 i j) ∧
      (∀ t : ℕ, ∀ i j : ℤ, ((t : ℤ)-i-j)%2=0 → evolve f (t+1) i j = evolve f t i j) ∧
      evolve f 67 2 1 = false
```

- `evolve_cell` · line 899 · unverified · axioms unavailable

```lean
theorem evolve_cell (u t : ℕ) (i j : ℤ) :
    evolve (cell 782 u) t i j = cell 782 (u+t) i j
```

- `actual_support_167` · line 908 · unverified · axioms unavailable

```lean
theorem actual_support_167 : cell 782 167 2 1 = true
```

- `perturbation_changes_future_support` · line 912 · unverified · axioms unavailable

```lean
theorem perturbation_changes_future_support :
    evolve perturbation 67 2 1 = false ∧ evolve (cell 782 100) 67 2 1 = true
```

- `translation16_counterexample` · line 919 · unverified · axioms unavailable

```lean
theorem translation16_counterexample :
    cell 782 34 13 1 = true ∧ cell 782 50 29 1 = false
```

- `translation32_counterexample` · line 924 · unverified · axioms unavailable

```lean
theorem translation32_counterexample :
    cell 782 54 24 2 = false ∧ cell 782 86 56 2 = true
```

- `east_outside` · line 930 · unverified · axioms unavailable

```lean
theorem east_outside (t : ℕ) (i j : ℤ) (h : (t : ℤ) < i) : cell 782 t i j = false
```

- `frame_advance` · line 941 · unverified · axioms unavailable

```lean
theorem frame_advance (T P L : ℕ) (h : FrameEq T P L) : FrameEq (T+1) P L
```

- `frame_forever` · line 951 · unverified · axioms unavailable

```lean
theorem frame_forever (T P L : ℕ) (h : FrameEq T P L) (k : ℕ) : FrameEq (T+k) P L
```

- `cell_abs_j` · line 956 · unverified · axioms unavailable

```lean
theorem cell_abs_j (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t i (j.natAbs : ℤ)
```

- `frame64_certificate` · line 965 · unverified · axioms unavailable

```lean
theorem frame64_certificate : ∀ d y : Fin 65, d.val+y.val ≤ 64 →
    (lineState 309 (308*310) 154).testBit (embed 308 309 ((154 : ℤ)-d.val) y.val) =
    (lineState 309 (308*310) 90).testBit (embed 308 309 ((90 : ℤ)-d.val) y.val)
```

- `frame64_initial` · line 970 · unverified · axioms unavailable

```lean
theorem frame64_initial : FrameEq 90 64 64
```

- `frame64_periodic` · line 983 · unverified · axioms unavailable

```lean
theorem frame64_periodic (t : ℕ) (ht : 90 ≤ t) (d j : ℤ)
    (hd : d+j.natAbs ≤ 64) :
    cell 782 (t+64) ((t+64 : ℕ)-d) j = cell 782 t ((t : ℤ)-d) j
```

- `sheared_translation64` · line 989 · unverified · axioms unavailable

```lean
theorem sheared_translation64 (k x y : ℕ) (hdepth : 2*k+2*y ≤ 64)
    (ht : 90 ≤ 2*k+x+y) :
    cell 782 (2*k+x+y+64) (x+64 : ℕ) y = cell 782 (2*k+x+y) x y
```

- `bool_map_cube` · line 995 · unverified · axioms unavailable

```lean
theorem bool_map_cube (f : Bool → Bool) (b : Bool) : f (f (f b)) = f b
```

- `drive_add` · line 1002 · unverified · axioms unavailable

```lean
theorem drive_add (f : ℕ → Bool → Bool) (t m n : ℕ) (b : Bool) :
    drive f t (m+n) b = drive f (t+m) n (drive f t m b)
```

- `drive_periodic` · line 1012 · unverified · axioms unavailable

```lean
theorem drive_periodic (f : ℕ → Bool → Bool) (T P : ℕ)
    (hf : ∀ t, T ≤ t → f (t+P) = f t) (t n : ℕ) (ht : T ≤ t) (b : Bool) :
    drive f (t+P) n b = drive f t n b
```

- `drive_sequence` · line 1021 · unverified · axioms unavailable

```lean
theorem drive_sequence (f : ℕ → Bool → Bool) (x : ℕ → Bool)
    (hx : ∀ t, x (t+1) = f t (x t)) (t n : ℕ) : drive f t n (x t) = x (t+n)
```

- `driven_eventual_period` · line 1027 · unverified · axioms unavailable

```lean
theorem driven_eventual_period (f : ℕ → Bool → Bool) (x : ℕ → Bool)
    (hx : ∀ t, x (t+1) = f t (x t)) (T P : ℕ)
    (hf : ∀ t, T ≤ t → f (t+P) = f t) (n : ℕ) (hn : T+P ≤ n) :
    x (n+2*P) = x n
```

- `front_step` · line 1051 · unverified · axioms unavailable

```lean
theorem front_step (t : ℕ) (d j : ℤ) :
    front (t+1) d j = update (front t (d-1) j) (front t (d-2) j)
      (front t d j) (front t (d-1) (j+1)) (front t (d-1) (j-1))
```

- `front_negative` · line 1058 · unverified · axioms unavailable

```lean
theorem front_negative (t : ℕ) (d j : ℤ) (hd : d < 0) : front t d j = false
```

- `front_zero_step` · line 1061 · unverified · axioms unavailable

```lean
theorem front_zero_step (t : ℕ) (j : ℤ) : front (t+1) 0 j = front t 0 j
```

- `front_dyadic_period` · line 1068 · unverified · axioms unavailable

```lean
theorem front_dyadic_period (d t : ℕ) (ht : 2^d-1 ≤ t) (r j : ℤ) (hr : r ≤ (d : ℤ)) :
    front (t+2^d) r j = front t r j
```

- `frame_dyadic_period` · line 1104 · unverified · axioms unavailable

```lean
theorem frame_dyadic_period (L t : ℕ) (ht : 2^L-1 ≤ t) : FrameEq t (2^L) L
```

- `cell_packed_100_all` · line 1109 · unverified · axioms unavailable

```lean
theorem cell_packed_100_all (x y : ℕ) : cell 782 100 x y = (packedRow 100 y).testBit x
```

- `cell_sorted_abs` · line 1117 · unverified · axioms unavailable

```lean
theorem cell_sorted_abs (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t (max i.natAbs j.natAbs : ℕ) (min i.natAbs j.natAbs : ℕ)
```

- `rawPerturbation_agrees_outside` · line 1125 · unverified · axioms unavailable

```lean
theorem rawPerturbation_agrees_outside (i j : ℤ) (h : 20 < max i.natAbs j.natAbs) :
    rawPerturbation i j = cell 782 100 i j
```

- `perturbation_agrees_right` · line 1136 · unverified · axioms unavailable

```lean
theorem perturbation_agrees_right (i j : ℤ) (hi : 22 ≤ i) :
    perturbation i j = cell 782 100 i j
```

- `evolve_halfplane_agreement` · line 1149 · unverified · axioms unavailable

```lean
theorem evolve_halfplane_agreement (f g : ℤ → ℤ → Bool) (B : ℤ)
    (h : ∀ i j, B ≤ i → f i j = g i j) (t : ℕ) (i j : ℤ) (hi : B+(t : ℤ) ≤ i) :
    evolve f t i j = evolve g t i j
```

- `perturbation_preserves_fringe` · line 1159 · unverified · axioms unavailable

```lean
theorem perturbation_preserves_fringe (t : ℕ) (d j : ℤ) (hd : d ≤ 78) :
    evolve perturbation t ((100+t : ℕ)-d) j = cell 782 (100+t) ((100+t : ℕ)-d) j
```

### [`GenericRows.lean`](lean/GenericRows.lean)

**verified.**

- `A284024Work.update_eq` · line 48 · verified · axioms `propext`

```lean
A284024Work.update_eq (c e w n s : Bool) :
  A284024Work.update c e w n s =
    (decide (e.toNat + w.toNat + n.toNat + s.toNat = 1) || decide (e.toNat + w.toNat + n.toNat + s.toNat = 4) ||
      c && decide (e.toNat + w.toNat + n.toNat + s.toNat = 0))
```

- `A284024Work.update_idempotent` · line 55 · verified · axioms `propext`

```lean
A284024Work.update_idempotent (c e w n s : Bool) :
  A284024Work.update (A284024Work.update c e w n s) e w n s = A284024Work.update c e w n s
```

- `A284024Work.update_isolated` · line 59 · verified · axioms `propext`

```lean
A284024Work.update_isolated (c : Bool) : A284024Work.update c false false false false = c
```

- `A284024Work.cell_step` · line 62 · verified · axioms `propext`

```lean
A284024Work.cell_step (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j =
    A284024Work.update (OMA.S_oeis_a284024.cell 782 t i j) (OMA.S_oeis_a284024.cell 782 t (i + 1) j)
      (OMA.S_oeis_a284024.cell 782 t (i - 1) j) (OMA.S_oeis_a284024.cell 782 t i (j + 1))
      (OMA.S_oeis_a284024.cell 782 t i (j - 1))
```

- `A284024Work.paired` · line 67 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.paired (t : ℕ) (i j : ℤ) (h : (↑t - i - j) % 2 = 0) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.inactive_on_count` · line 83 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_on_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hon : OMA.S_oeis_a284024.cell 782 t i j = true) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 1 ∨ s = 4
```

- `A284024Work.inactive_off_count` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_off_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hoff : OMA.S_oeis_a284024.cell 782 t i j = false) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 2 ∨ s = 3
```

- `A284024Work.coordinate_cases` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.coordinate_cases (i : ℤ) :
  i = 0 ∨ i = 1 ∨ i = -1 ∨ i % 2 = 0 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0 ∨ i % 2 = 1 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0
```

- `A284024Work.stalled_fixed` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_fixed (i j : ℤ) :
  A284024Work.update (A284024Work.stalled i j) (A284024Work.stalled (i + 1) j) (A284024Work.stalled (i - 1) j)
      (A284024Work.stalled i (j + 1)) (A284024Work.stalled i (j - 1)) =
    A284024Work.stalled i j
```

- `A284024Work.stalled_axis` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_axis (i : ℤ) : A284024Work.stalled i 0 = decide (i = 0)
```

- `A284024Work.stalled_support` · line 133 · verified · axioms none

```lean
A284024Work.stalled_support : A284024Work.stalled 2 1 = false
```

- `A284024Work.stalled_diagonal` · line 135 · verified · axioms none

```lean
A284024Work.stalled_diagonal : A284024Work.stalled 1 1 = true
```

- `A284024Work.stalled_swap` · line 137 · verified · axioms `propext`

```lean
A284024Work.stalled_swap (i j : ℤ) : A284024Work.stalled j i = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_i` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_i (i j : ℤ) : A284024Work.stalled (-i) j = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_j` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_j (i j : ℤ) : A284024Work.stalled i (-j) = A284024Work.stalled i j
```

- `A284024Work.stalled_evolve` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_evolve (t : ℕ) (i j : ℤ) : A284024Work.evolve A284024Work.stalled t i j = A284024Work.stalled i j
```

- `A284024Work.stationary_clock_countermodel` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stationary_clock_countermodel :
  (∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 0 0 = true) ∧
    (∀ (t : ℕ) (i : ℤ), i ≠ 0 → A284024Work.evolve A284024Work.stalled t i 0 = false) ∧
      ∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 2 1 = false
```

- `A284024Work.normalize_fixed` · line 176 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.normalize_fixed (f : ℤ → ℤ → Bool) (p i j : ℤ) (hp : (p - i - j) % 2 = 0) :
  A284024Work.fieldUpdate (A284024Work.normalize f p) i j = A284024Work.normalize f p i j
```

- `A284024Work.paired_of_fixed` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.paired_of_fixed (f : ℤ → ℤ → Bool) (p : ℤ)
  (hf : ∀ (i j : ℤ), (p - i - j) % 2 = 0 → A284024Work.fieldUpdate f i j = f i j) (t : ℕ) (i j : ℤ)
  (hp : (p + ↑t - i - j) % 2 = 0) : A284024Work.evolve f (t + 1) i j = A284024Work.evolve f t i j
```

- `A284024Work.normalize_paired` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_paired (f : ℤ → ℤ → Bool) (p : ℤ) (t : ℕ) (i j : ℤ) (hp : (p + ↑t - i - j) % 2 = 0) :
  A284024Work.evolve (A284024Work.normalize f p) (t + 1) i j = A284024Work.evolve (A284024Work.normalize f p) t i j
```

- `A284024Work.negLeft` · line 210 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negLeft (i : ℤ) : -i + 1 = -(i - 1)
```

- `A284024Work.negRight` · line 212 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negRight (i : ℤ) : -i - 1 = -(i + 1)
```

- `A284024Work.cell_neg_i` · line 215 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_i (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t (-i) j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_neg_j` · line 225 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_j (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t i (-j) = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_swap` · line 235 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_swap (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t j i = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_natAbs` · line 245 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_natAbs (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t ↑i.natAbs ↑j.natAbs
```

- `A284024Work.rowUpdate_bit` · line 262 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.rowUpdate_bit (c e w n s x : ℕ) :
  (A284024Work.rowUpdate c e w n s).testBit x =
    A284024Work.update (c.testBit x) (e.testBit x) (w.testBit x) (n.testBit x) (s.testBit x)
```

- `A284024Work.one_bit` · line 271 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.one_bit (x : ℕ) : Nat.testBit 1 x = decide (x = 0)
```

- `A284024Work.westRow_bit` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.westRow_bit (c x : ℕ) : (A284024Work.westRow c).testBit x = c.testBit (A284024Work.reflectedPred x)
```

- `A284024Work.packedStep_bit` · line 379 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.packedStep_bit (t x y : ℕ) :
  (A284024Work.packedStep t y).testBit x =
    A284024Work.update ((A284024Work.packedRow t y).testBit x) ((A284024Work.packedRow t y).testBit (x + 1))
      ((A284024Work.packedRow t y).testBit (A284024Work.reflectedPred x)) ((A284024Work.packedRow t (y + 1)).testBit x)
      ((A284024Work.packedRow t (A284024Work.reflectedPred y)).testBit x)
```

- `A284024Work.packed_certificate` · line 388 · verified · axioms `propext`

```lean
A284024Work.packed_certificate (t : Fin 86) (y : Fin (88 - ↑t)) :
  A284024Work.packedStep ↑t ↑y = A284024Work.packedRow (↑t + 1) ↑y
```

- `A284024Work.packed_step_ok` · line 392 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.packed_step_ok (t y : ℕ) (ht : t < 86) (hy : t + y < 88) :
  A284024Work.packedStep t y = A284024Work.packedRow (t + 1) y
```

- `A284024Work.natAbs_pred` · line 396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.natAbs_pred (x : ℕ) : (↑x - 1).natAbs = A284024Work.reflectedPred x
```

- `A284024Work.initial_row` · line 399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.initial_row (y : ℕ) : A284024Work.packedRow 0 y = if y = 0 then 1 else 0
```

- `A284024Work.cell_packed` · line 402 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.cell_packed (t : ℕ) (ht : t ≤ 86) (i j : ℤ) (hj : t + j.natAbs ≤ 88) :
  OMA.S_oeis_a284024.cell 782 t i j = (A284024Work.packedRow t j.natAbs).testBit i.natAbs
```

- `A284024Work.update_swap_ew` · line 425 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.update_swap_ew (c e w n s : Bool) : A284024Work.update c e w n s = A284024Work.update c w e n s
```

- `A284024Work.update_swap_ns` · line 430 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.update_swap_ns (c e w n s : Bool) : A284024Work.update c e w n s = A284024Work.update c e w s n
```

- `A284024Work.abs_neighbors` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.abs_neighbors (i : ℤ) :
  (i + 1).natAbs = i.natAbs + 1 ∧ (i - 1).natAbs = A284024Work.reflectedPred i.natAbs ∨
    (i - 1).natAbs = i.natAbs + 1 ∧ (i + 1).natAbs = A284024Work.reflectedPred i.natAbs
```

- `A284024Work.rowStep_at_integer` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.rowStep_at_integer (r : ℕ → ℕ) (i j : ℤ) :
  A284024Work.update ((r j.natAbs).testBit i.natAbs) ((r j.natAbs).testBit (i + 1).natAbs)
      ((r j.natAbs).testBit (i - 1).natAbs) ((r (j + 1).natAbs).testBit i.natAbs)
      ((r (j - 1).natAbs).testBit i.natAbs) =
    (A284024Work.rowStep r j.natAbs).testBit i.natAbs
```

- `A284024Work.finite_row_certificate_correct` · line 454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.finite_row_certificate_correct (f : ℤ → ℤ → Bool) (r : ℕ → ℕ → ℕ) (N B : ℕ)
  (hzero : ∀ (i j : ℤ), i.natAbs ≤ B → j.natAbs ≤ B → f i j = (r 0 j.natAbs).testBit i.natAbs)
  (hstep : ∀ t < N, ∀ (y : ℕ), t + y < B → A284024Work.rowStep (r t) y = r (t + 1) y) (t : ℕ) (ht : t ≤ N) (i j : ℤ)
  (hi : t + i.natAbs ≤ B) (hj : t + j.natAbs ≤ B) : A284024Work.evolve f t i j = (r t j.natAbs).testBit i.natAbs
```

### [`Local.lean`](lean/Local.lean)

**verified.**

- `A284024Work.update_eq` · line 48 · verified · axioms `propext`

```lean
A284024Work.update_eq (c e w n s : Bool) :
  A284024Work.update c e w n s =
    (decide (e.toNat + w.toNat + n.toNat + s.toNat = 1) || decide (e.toNat + w.toNat + n.toNat + s.toNat = 4) ||
      c && decide (e.toNat + w.toNat + n.toNat + s.toNat = 0))
```

- `A284024Work.update_idempotent` · line 55 · verified · axioms `propext`

```lean
A284024Work.update_idempotent (c e w n s : Bool) :
  A284024Work.update (A284024Work.update c e w n s) e w n s = A284024Work.update c e w n s
```

- `A284024Work.update_isolated` · line 59 · verified · axioms `propext`

```lean
A284024Work.update_isolated (c : Bool) : A284024Work.update c false false false false = c
```

- `A284024Work.cell_step` · line 62 · verified · axioms `propext`

```lean
A284024Work.cell_step (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j =
    A284024Work.update (OMA.S_oeis_a284024.cell 782 t i j) (OMA.S_oeis_a284024.cell 782 t (i + 1) j)
      (OMA.S_oeis_a284024.cell 782 t (i - 1) j) (OMA.S_oeis_a284024.cell 782 t i (j + 1))
      (OMA.S_oeis_a284024.cell 782 t i (j - 1))
```

- `A284024Work.paired` · line 67 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.paired (t : ℕ) (i j : ℤ) (h : (↑t - i - j) % 2 = 0) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.inactive_on_count` · line 83 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_on_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hon : OMA.S_oeis_a284024.cell 782 t i j = true) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 1 ∨ s = 4
```

- `A284024Work.inactive_off_count` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_off_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hoff : OMA.S_oeis_a284024.cell 782 t i j = false) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 2 ∨ s = 3
```

- `A284024Work.coordinate_cases` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.coordinate_cases (i : ℤ) :
  i = 0 ∨ i = 1 ∨ i = -1 ∨ i % 2 = 0 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0 ∨ i % 2 = 1 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0
```

- `A284024Work.stalled_fixed` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_fixed (i j : ℤ) :
  A284024Work.update (A284024Work.stalled i j) (A284024Work.stalled (i + 1) j) (A284024Work.stalled (i - 1) j)
      (A284024Work.stalled i (j + 1)) (A284024Work.stalled i (j - 1)) =
    A284024Work.stalled i j
```

- `A284024Work.stalled_axis` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_axis (i : ℤ) : A284024Work.stalled i 0 = decide (i = 0)
```

- `A284024Work.stalled_support` · line 133 · verified · axioms none

```lean
A284024Work.stalled_support : A284024Work.stalled 2 1 = false
```

- `A284024Work.stalled_diagonal` · line 135 · verified · axioms none

```lean
A284024Work.stalled_diagonal : A284024Work.stalled 1 1 = true
```

- `A284024Work.stalled_swap` · line 137 · verified · axioms `propext`

```lean
A284024Work.stalled_swap (i j : ℤ) : A284024Work.stalled j i = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_i` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_i (i j : ℤ) : A284024Work.stalled (-i) j = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_j` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_j (i j : ℤ) : A284024Work.stalled i (-j) = A284024Work.stalled i j
```

- `A284024Work.stalled_evolve` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_evolve (t : ℕ) (i j : ℤ) : A284024Work.evolve A284024Work.stalled t i j = A284024Work.stalled i j
```

- `A284024Work.stationary_clock_countermodel` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stationary_clock_countermodel :
  (∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 0 0 = true) ∧
    (∀ (t : ℕ) (i : ℤ), i ≠ 0 → A284024Work.evolve A284024Work.stalled t i 0 = false) ∧
      ∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 2 1 = false
```

- `A284024Work.normalize_fixed` · line 176 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.normalize_fixed (f : ℤ → ℤ → Bool) (p i j : ℤ) (hp : (p - i - j) % 2 = 0) :
  A284024Work.fieldUpdate (A284024Work.normalize f p) i j = A284024Work.normalize f p i j
```

- `A284024Work.paired_of_fixed` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.paired_of_fixed (f : ℤ → ℤ → Bool) (p : ℤ)
  (hf : ∀ (i j : ℤ), (p - i - j) % 2 = 0 → A284024Work.fieldUpdate f i j = f i j) (t : ℕ) (i j : ℤ)
  (hp : (p + ↑t - i - j) % 2 = 0) : A284024Work.evolve f (t + 1) i j = A284024Work.evolve f t i j
```

- `A284024Work.normalize_paired` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_paired (f : ℤ → ℤ → Bool) (p : ℤ) (t : ℕ) (i j : ℤ) (hp : (p + ↑t - i - j) % 2 = 0) :
  A284024Work.evolve (A284024Work.normalize f p) (t + 1) i j = A284024Work.evolve (A284024Work.normalize f p) t i j
```

### [`Packed.lean`](lean/Packed.lean)

**verified.**

- `A284024Work.update_eq` · line 48 · verified · axioms `propext`

```lean
A284024Work.update_eq (c e w n s : Bool) :
  A284024Work.update c e w n s =
    (decide (e.toNat + w.toNat + n.toNat + s.toNat = 1) || decide (e.toNat + w.toNat + n.toNat + s.toNat = 4) ||
      c && decide (e.toNat + w.toNat + n.toNat + s.toNat = 0))
```

- `A284024Work.update_idempotent` · line 55 · verified · axioms `propext`

```lean
A284024Work.update_idempotent (c e w n s : Bool) :
  A284024Work.update (A284024Work.update c e w n s) e w n s = A284024Work.update c e w n s
```

- `A284024Work.update_isolated` · line 59 · verified · axioms `propext`

```lean
A284024Work.update_isolated (c : Bool) : A284024Work.update c false false false false = c
```

- `A284024Work.cell_step` · line 62 · verified · axioms `propext`

```lean
A284024Work.cell_step (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j =
    A284024Work.update (OMA.S_oeis_a284024.cell 782 t i j) (OMA.S_oeis_a284024.cell 782 t (i + 1) j)
      (OMA.S_oeis_a284024.cell 782 t (i - 1) j) (OMA.S_oeis_a284024.cell 782 t i (j + 1))
      (OMA.S_oeis_a284024.cell 782 t i (j - 1))
```

- `A284024Work.paired` · line 67 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.paired (t : ℕ) (i j : ℤ) (h : (↑t - i - j) % 2 = 0) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.inactive_on_count` · line 83 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_on_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hon : OMA.S_oeis_a284024.cell 782 t i j = true) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 1 ∨ s = 4
```

- `A284024Work.inactive_off_count` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_off_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hoff : OMA.S_oeis_a284024.cell 782 t i j = false) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 2 ∨ s = 3
```

- `A284024Work.coordinate_cases` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.coordinate_cases (i : ℤ) :
  i = 0 ∨ i = 1 ∨ i = -1 ∨ i % 2 = 0 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0 ∨ i % 2 = 1 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0
```

- `A284024Work.stalled_fixed` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_fixed (i j : ℤ) :
  A284024Work.update (A284024Work.stalled i j) (A284024Work.stalled (i + 1) j) (A284024Work.stalled (i - 1) j)
      (A284024Work.stalled i (j + 1)) (A284024Work.stalled i (j - 1)) =
    A284024Work.stalled i j
```

- `A284024Work.stalled_axis` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_axis (i : ℤ) : A284024Work.stalled i 0 = decide (i = 0)
```

- `A284024Work.stalled_support` · line 133 · verified · axioms none

```lean
A284024Work.stalled_support : A284024Work.stalled 2 1 = false
```

- `A284024Work.stalled_diagonal` · line 135 · verified · axioms none

```lean
A284024Work.stalled_diagonal : A284024Work.stalled 1 1 = true
```

- `A284024Work.stalled_swap` · line 137 · verified · axioms `propext`

```lean
A284024Work.stalled_swap (i j : ℤ) : A284024Work.stalled j i = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_i` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_i (i j : ℤ) : A284024Work.stalled (-i) j = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_j` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_j (i j : ℤ) : A284024Work.stalled i (-j) = A284024Work.stalled i j
```

- `A284024Work.stalled_evolve` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_evolve (t : ℕ) (i j : ℤ) : A284024Work.evolve A284024Work.stalled t i j = A284024Work.stalled i j
```

- `A284024Work.stationary_clock_countermodel` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stationary_clock_countermodel :
  (∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 0 0 = true) ∧
    (∀ (t : ℕ) (i : ℤ), i ≠ 0 → A284024Work.evolve A284024Work.stalled t i 0 = false) ∧
      ∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 2 1 = false
```

- `A284024Work.normalize_fixed` · line 176 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.normalize_fixed (f : ℤ → ℤ → Bool) (p i j : ℤ) (hp : (p - i - j) % 2 = 0) :
  A284024Work.fieldUpdate (A284024Work.normalize f p) i j = A284024Work.normalize f p i j
```

- `A284024Work.paired_of_fixed` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.paired_of_fixed (f : ℤ → ℤ → Bool) (p : ℤ)
  (hf : ∀ (i j : ℤ), (p - i - j) % 2 = 0 → A284024Work.fieldUpdate f i j = f i j) (t : ℕ) (i j : ℤ)
  (hp : (p + ↑t - i - j) % 2 = 0) : A284024Work.evolve f (t + 1) i j = A284024Work.evolve f t i j
```

- `A284024Work.normalize_paired` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_paired (f : ℤ → ℤ → Bool) (p : ℤ) (t : ℕ) (i j : ℤ) (hp : (p + ↑t - i - j) % 2 = 0) :
  A284024Work.evolve (A284024Work.normalize f p) (t + 1) i j = A284024Work.evolve (A284024Work.normalize f p) t i j
```

- `A284024Work.negLeft` · line 210 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negLeft (i : ℤ) : -i + 1 = -(i - 1)
```

- `A284024Work.negRight` · line 212 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negRight (i : ℤ) : -i - 1 = -(i + 1)
```

- `A284024Work.cell_neg_i` · line 215 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_i (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t (-i) j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_neg_j` · line 225 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_j (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t i (-j) = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_swap` · line 235 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_swap (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t j i = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_natAbs` · line 245 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_natAbs (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t ↑i.natAbs ↑j.natAbs
```

- `A284024Work.rowUpdate_bit` · line 262 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.rowUpdate_bit (c e w n s x : ℕ) :
  (A284024Work.rowUpdate c e w n s).testBit x =
    A284024Work.update (c.testBit x) (e.testBit x) (w.testBit x) (n.testBit x) (s.testBit x)
```

- `A284024Work.one_bit` · line 271 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.one_bit (x : ℕ) : Nat.testBit 1 x = decide (x = 0)
```

- `A284024Work.westRow_bit` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.westRow_bit (c x : ℕ) : (A284024Work.westRow c).testBit x = c.testBit (A284024Work.reflectedPred x)
```

- `A284024Work.packedStep_bit` · line 379 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.packedStep_bit (t x y : ℕ) :
  (A284024Work.packedStep t y).testBit x =
    A284024Work.update ((A284024Work.packedRow t y).testBit x) ((A284024Work.packedRow t y).testBit (x + 1))
      ((A284024Work.packedRow t y).testBit (A284024Work.reflectedPred x)) ((A284024Work.packedRow t (y + 1)).testBit x)
      ((A284024Work.packedRow t (A284024Work.reflectedPred y)).testBit x)
```

- `A284024Work.packed_certificate` · line 388 · verified · axioms `propext`

```lean
A284024Work.packed_certificate (t : Fin 86) (y : Fin (88 - ↑t)) :
  A284024Work.packedStep ↑t ↑y = A284024Work.packedRow (↑t + 1) ↑y
```

- `A284024Work.packed_step_ok` · line 392 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.packed_step_ok (t y : ℕ) (ht : t < 86) (hy : t + y < 88) :
  A284024Work.packedStep t y = A284024Work.packedRow (t + 1) y
```

- `A284024Work.natAbs_pred` · line 396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.natAbs_pred (x : ℕ) : (↑x - 1).natAbs = A284024Work.reflectedPred x
```

- `A284024Work.initial_row` · line 399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.initial_row (y : ℕ) : A284024Work.packedRow 0 y = if y = 0 then 1 else 0
```

- `A284024Work.cell_packed` · line 402 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.cell_packed (t : ℕ) (ht : t ≤ 86) (i j : ℤ) (hj : t + j.natAbs ≤ 88) :
  OMA.S_oeis_a284024.cell 782 t i j = (A284024Work.packedRow t j.natAbs).testBit i.natAbs
```

- `A284024Work.translation16_counterexample` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.translation16_counterexample :
  OMA.S_oeis_a284024.cell 782 34 13 1 = true ∧ OMA.S_oeis_a284024.cell 782 50 29 1 = false
```

- `A284024Work.translation32_counterexample` · line 428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.translation32_counterexample :
  OMA.S_oeis_a284024.cell 782 54 24 2 = false ∧ OMA.S_oeis_a284024.cell 782 86 56 2 = true
```

### [`Perturbation.lean`](lean/unverified/Perturbation.lean)

**unverified — fails.**

First error

> Tactic `rewrite` failed: motive is not type correct:
>   fun _a => (if _a then fieldUpdate f (-i) j else f (-i) j) = if (p - i - j) % 2 = 0 then fieldUpdate f i j else f i j
> Error: Application type mismatch: The argument
>   ((p - -i - j) % 2).instDecidableEq 0
> has type
>   Decidable ((p - -i - j) % 2 = 0)
> but is expected to have type
>   Decidable _a
> in the application
>   @ite Bool _a (((p - -i - j) % 2).instDecidableEq 0)
> 
> Explanation: The rewrite tactic rewrites an expression 'e' using an equality 'a = b' by the following process. First, it looks for all 'a' in 'e'. Second, it tries to abstract these occurrences of 'a' to create a function 'm := fun _a => ...', called the *motive*, with the property that 'm a' is definitionally equal to 'e'. Third, we observe that 'congrArg' implies that 'm a = m b', which can be used with lemmas such as 'Eq.mpr' to change the goal. However, if 'e' depends on 

- `update_eq` · line 48 · unverified · axioms unavailable

```lean
theorem update_eq (c e w n s : Bool) :
    update c e w n s =
      (decide (e.toNat + w.toNat + n.toNat + s.toNat = 1) ||
       decide (e.toNat + w.toNat + n.toNat + s.toNat = 4) ||
       (c && decide (e.toNat + w.toNat + n.toNat + s.toNat = 0)))
```

- `update_idempotent` · line 55 · unverified · axioms unavailable

```lean
theorem update_idempotent (c e w n s : Bool) :
    update (update c e w n s) e w n s = update c e w n s
```

- `update_isolated` · line 59 · unverified · axioms unavailable

```lean
theorem update_isolated (c : Bool) : update c false false false false = c
```

- `cell_step` · line 62 · unverified · axioms unavailable

```lean
theorem cell_step (t : ℕ) (i j : ℤ) :
    cell 782 (t+1) i j = update (cell 782 t i j) (cell 782 t (i+1) j)
      (cell 782 t (i-1) j) (cell 782 t i (j+1)) (cell 782 t i (j-1))
```

- `paired` · line 67 · unverified · axioms unavailable

```lean
theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j
```

- `inactive_on_count` · line 84 · unverified · axioms unavailable

```lean
theorem inactive_on_count (t : ℕ) (i j : ℤ)
    (hphase : ((t : ℤ) - i - j) % 2 = 0)
    (hon : cell 782 t i j = true) :
    let s
```

- `inactive_off_count` · line 99 · unverified · axioms unavailable

```lean
theorem inactive_off_count (t : ℕ) (i j : ℤ)
    (hphase : ((t : ℤ) - i - j) % 2 = 0)
    (hoff : cell 782 t i j = false) :
    let s
```

- `coordinate_cases` · line 116 · unverified · axioms unavailable

```lean
private theorem coordinate_cases (i : ℤ) :
    i = 0 ∨ i = 1 ∨ i = -1 ∨
    (i % 2 = 0 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0) ∨
    (i % 2 = 1 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0)
```

- `stalled_fixed` · line 121 · unverified · axioms unavailable

```lean
theorem stalled_fixed (i j : ℤ) :
    update (stalled i j) (stalled (i+1) j) (stalled (i-1) j)
      (stalled i (j+1)) (stalled i (j-1)) = stalled i j
```

- `stalled_axis` · line 131 · unverified · axioms unavailable

```lean
theorem stalled_axis (i : ℤ) : stalled i 0 = decide (i = 0)
```

- `stalled_support` · line 133 · unverified · axioms unavailable

```lean
theorem stalled_support : stalled 2 1 = false
```

- `stalled_diagonal` · line 135 · unverified · axioms unavailable

```lean
theorem stalled_diagonal : stalled 1 1 = true
```

- `stalled_swap` · line 138 · unverified · axioms unavailable

```lean
theorem stalled_swap (i j : ℤ) : stalled j i = stalled i j
```

- `stalled_neg_i` · line 141 · unverified · axioms unavailable

```lean
theorem stalled_neg_i (i j : ℤ) : stalled (-i) j = stalled i j
```

- `stalled_neg_j` · line 149 · unverified · axioms unavailable

```lean
theorem stalled_neg_j (i j : ℤ) : stalled i (-j) = stalled i j
```

- `stalled_evolve` · line 158 · unverified · axioms unavailable

```lean
theorem stalled_evolve (t : ℕ) (i j : ℤ) : evolve stalled t i j = stalled i j
```

- `stationary_clock_countermodel` · line 164 · unverified · axioms unavailable

```lean
theorem stationary_clock_countermodel :
    (∀ t : ℕ, evolve stalled t 0 0 = true) ∧
    (∀ t : ℕ, ∀ i : ℤ, i ≠ 0 → evolve stalled t i 0 = false) ∧
    (∀ t : ℕ, evolve stalled t 2 1 = false)
```

- `normalize_fixed` · line 176 · unverified · axioms unavailable

```lean
theorem normalize_fixed (f : ℤ → ℤ → Bool) (p i j : ℤ)
    (hp : (p-i-j) % 2 = 0) :
    fieldUpdate (normalize f p) i j = normalize f p i j
```

- `paired_of_fixed` · line 186 · unverified · axioms unavailable

```lean
theorem paired_of_fixed (f : ℤ → ℤ → Bool) (p : ℤ)
    (hf : ∀ i j : ℤ, (p-i-j) % 2 = 0 → fieldUpdate f i j = f i j)
    (t : ℕ) (i j : ℤ) (hp : (p+(t:ℤ)-i-j) % 2 = 0) :
    evolve f (t+1) i j = evolve f t i j
```

- `normalize_paired` · line 204 · unverified · axioms unavailable

```lean
theorem normalize_paired (f : ℤ → ℤ → Bool) (p : ℤ) (t : ℕ) (i j : ℤ)
    (hp : (p+(t:ℤ)-i-j) % 2 = 0) :
    evolve (normalize f p) (t+1) i j = evolve (normalize f p) t i j
```

- `negLeft` · line 210 · unverified · axioms unavailable

```lean
lemma negLeft (i : ℤ) : -i + 1 = -(i - 1)
```

- `negRight` · line 212 · unverified · axioms unavailable

```lean
lemma negRight (i : ℤ) : -i - 1 = -(i + 1)
```

- `cell_neg_i` · line 215 · unverified · axioms unavailable

```lean
lemma cell_neg_i (t : ℕ) (i j : ℤ) : cell 782 t (-i) j = cell 782 t i j
```

- `cell_neg_j` · line 225 · unverified · axioms unavailable

```lean
lemma cell_neg_j (t : ℕ) (i j : ℤ) : cell 782 t i (-j) = cell 782 t i j
```

- `cell_swap` · line 235 · unverified · axioms unavailable

```lean
lemma cell_swap (t : ℕ) (i j : ℤ) : cell 782 t j i = cell 782 t i j
```

- `cell_natAbs` · line 245 · unverified · axioms unavailable

```lean
lemma cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t (i.natAbs : ℤ) (j.natAbs : ℤ)
```

- `rowUpdate_bit` · line 262 · unverified · axioms unavailable

```lean
theorem rowUpdate_bit (c e w n s x : ℕ) :
    (rowUpdate c e w n s).testBit x =
      update (c.testBit x) (e.testBit x) (w.testBit x) (n.testBit x) (s.testBit x)
```

- `one_bit` · line 271 · unverified · axioms unavailable

```lean
theorem one_bit (x : ℕ) : (1 : ℕ).testBit x = decide (x=0)
```

- `westRow_bit` · line 278 · unverified · axioms unavailable

```lean
theorem westRow_bit (c x : ℕ) : (westRow c).testBit x = c.testBit (reflectedPred x)
```

- `packedStep_bit` · line 393 · unverified · axioms unavailable

```lean
theorem packedStep_bit (t x y : ℕ) :
    (packedStep t y).testBit x =
    update ((packedRow t y).testBit x) ((packedRow t y).testBit (x+1))
      ((packedRow t y).testBit (reflectedPred x)) ((packedRow t (y+1)).testBit x)
      ((packedRow t (reflectedPred y)).testBit x)
```

- `packed_certificate` · line 402 · unverified · axioms unavailable

```lean
theorem packed_certificate : ∀ t : Fin 100, ∀ y : Fin (202-t.val),
    packedStep t.val y.val = packedRow (t.val+1) y.val
```

- `packed_step_ok` · line 406 · unverified · axioms unavailable

```lean
theorem packed_step_ok (t y : ℕ) (ht : t < 100) (hy : t+y < 202) :
    packedStep t y = packedRow (t+1) y
```

- `natAbs_pred` · line 410 · unverified · axioms unavailable

```lean
theorem natAbs_pred (x : ℕ) : ((x : ℤ)-1).natAbs = reflectedPred x
```

- `initial_row` · line 413 · unverified · axioms unavailable

```lean
theorem initial_row (y : ℕ) : packedRow 0 y = if y=0 then 1 else 0
```

- `cell_packed` · line 416 · unverified · axioms unavailable

```lean
theorem cell_packed (t : ℕ) (ht : t ≤ 100) (i j : ℤ) (hj : t+j.natAbs ≤ 202) :
    cell 782 t i j = (packedRow t j.natAbs).testBit i.natAbs
```

- `update_swap_ew` · line 439 · unverified · axioms unavailable

```lean
theorem update_swap_ew (c e w n s : Bool) : update c e w n s = update c w e n s
```

- `update_swap_ns` · line 444 · unverified · axioms unavailable

```lean
theorem update_swap_ns (c e w n s : Bool) : update c e w n s = update c e w s n
```

- `abs_neighbors` · line 452 · unverified · axioms unavailable

```lean
theorem abs_neighbors (i : ℤ) :
    ((i+1).natAbs = i.natAbs+1 ∧ (i-1).natAbs = reflectedPred i.natAbs) ∨
    ((i-1).natAbs = i.natAbs+1 ∧ (i+1).natAbs = reflectedPred i.natAbs)
```

- `rowStep_at_integer` · line 458 · unverified · axioms unavailable

```lean
theorem rowStep_at_integer (r : ℕ → ℕ) (i j : ℤ) :
    update ((r j.natAbs).testBit i.natAbs)
      ((r j.natAbs).testBit (i+1).natAbs) ((r j.natAbs).testBit (i-1).natAbs)
      ((r (j+1).natAbs).testBit i.natAbs) ((r (j-1).natAbs).testBit i.natAbs) =
    (rowStep r j.natAbs).testBit i.natAbs
```

- `finite_row_certificate_correct` · line 468 · unverified · axioms unavailable

```lean
theorem finite_row_certificate_correct (f : ℤ → ℤ → Bool) (r : ℕ → ℕ → ℕ) (N B : ℕ)
    (hzero : ∀ i j : ℤ, i.natAbs ≤ B → j.natAbs ≤ B →
      f i j = (r 0 j.natAbs).testBit i.natAbs)
    (hstep : ∀ t : ℕ, t < N → ∀ y : ℕ, t+y < B → rowStep (r t) y = r (t+1) y)
    (t : ℕ) (ht : t ≤ N) (i j : ℤ) (hi : t+i.natAbs ≤ B) (hj : t+j.natAbs ≤ B) :
    evolve f t i j = (r t j.natAbs).testBit i.natAbs
```

- `fieldUpdate_neg_i` · line 486 · unverified · axioms unavailable

```lean
theorem fieldUpdate_neg_i (f : ℤ → ℤ → Bool)
    (hf : ∀ i j, f (-i) j = f i j) (i j : ℤ) :
    fieldUpdate f (-i) j = fieldUpdate f i j
```

- `fieldUpdate_neg_j` · line 493 · unverified · axioms unavailable

```lean
theorem fieldUpdate_neg_j (f : ℤ → ℤ → Bool)
    (hf : ∀ i j, f i (-j) = f i j) (i j : ℤ) :
    fieldUpdate f i (-j) = fieldUpdate f i j
```

- `fieldUpdate_swap` · line 500 · unverified · axioms unavailable

```lean
theorem fieldUpdate_swap (f : ℤ → ℤ → Bool)
    (hf : ∀ i j, f j i = f i j) (i j : ℤ) :
    fieldUpdate f j i = fieldUpdate f i j
```

- `normalize_neg_i` · line 509 · unverified · axioms unavailable

```lean
theorem normalize_neg_i (f : ℤ → ℤ → Bool)
    (hf : ∀ i j, f (-i) j = f i j) (p i j : ℤ) :
    normalize f p (-i) j = normalize f p i j
```

- `normalize_neg_j` · line 516 · unverified · axioms unavailable

```lean
theorem normalize_neg_j (f : ℤ → ℤ → Bool)
    (hf : ∀ i j, f i (-j) = f i j) (p i j : ℤ) :
    normalize f p i (-j) = normalize f p i j
```

- `normalize_swap` · line 523 · unverified · axioms unavailable

```lean
theorem normalize_swap (f : ℤ → ℤ → Bool)
    (hf : ∀ i j, f j i = f i j) (p i j : ℤ) :
    normalize f p j i = normalize f p i j
```

- `field_natAbs` · line 530 · unverified · axioms unavailable

```lean
theorem field_natAbs (f : ℤ → ℤ → Bool)
    (hi : ∀ i j, f (-i) j = f i j) (hj : ∀ i j, f i (-j) = f i j)
    (i j : ℤ) : f i j = f (i.natAbs : ℤ) (j.natAbs : ℤ)
```

- `rawPerturbation_neg_i` · line 553 · unverified · axioms unavailable

```lean
theorem rawPerturbation_neg_i (i j : ℤ) : rawPerturbation (-i) j = rawPerturbation i j
```

- `rawPerturbation_neg_j` · line 556 · unverified · axioms unavailable

```lean
theorem rawPerturbation_neg_j (i j : ℤ) : rawPerturbation i (-j) = rawPerturbation i j
```

- `rawPerturbation_swap` · line 559 · unverified · axioms unavailable

```lean
theorem rawPerturbation_swap (i j : ℤ) : rawPerturbation j i = rawPerturbation i j
```

- `perturbation_neg_i` · line 562 · unverified · axioms unavailable

```lean
theorem perturbation_neg_i (i j : ℤ) : perturbation (-i) j = perturbation i j
```

- `perturbation_neg_j` · line 565 · unverified · axioms unavailable

```lean
theorem perturbation_neg_j (i j : ℤ) : perturbation i (-j) = perturbation i j
```

- `perturbation_swap` · line 568 · unverified · axioms unavailable

```lean
theorem perturbation_swap (i j : ℤ) : perturbation j i = perturbation i j
```

- `perturbation_natAbs` · line 571 · unverified · axioms unavailable

```lean
theorem perturbation_natAbs (i j : ℤ) :
    perturbation i j = perturbation (i.natAbs : ℤ) (j.natAbs : ℤ)
```

### [`PerturbationFull.lean`](lean/PerturbationFull.lean)

**verified.**

- `A284024Work.update_eq` · line 48 · verified · axioms `propext`

```lean
A284024Work.update_eq (c e w n s : Bool) :
  A284024Work.update c e w n s =
    (decide (e.toNat + w.toNat + n.toNat + s.toNat = 1) || decide (e.toNat + w.toNat + n.toNat + s.toNat = 4) ||
      c && decide (e.toNat + w.toNat + n.toNat + s.toNat = 0))
```

- `A284024Work.update_idempotent` · line 55 · verified · axioms `propext`

```lean
A284024Work.update_idempotent (c e w n s : Bool) :
  A284024Work.update (A284024Work.update c e w n s) e w n s = A284024Work.update c e w n s
```

- `A284024Work.update_isolated` · line 59 · verified · axioms `propext`

```lean
A284024Work.update_isolated (c : Bool) : A284024Work.update c false false false false = c
```

- `A284024Work.cell_step` · line 62 · verified · axioms `propext`

```lean
A284024Work.cell_step (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j =
    A284024Work.update (OMA.S_oeis_a284024.cell 782 t i j) (OMA.S_oeis_a284024.cell 782 t (i + 1) j)
      (OMA.S_oeis_a284024.cell 782 t (i - 1) j) (OMA.S_oeis_a284024.cell 782 t i (j + 1))
      (OMA.S_oeis_a284024.cell 782 t i (j - 1))
```

- `A284024Work.paired` · line 67 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.paired (t : ℕ) (i j : ℤ) (h : (↑t - i - j) % 2 = 0) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.inactive_on_count` · line 83 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_on_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hon : OMA.S_oeis_a284024.cell 782 t i j = true) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 1 ∨ s = 4
```

- `A284024Work.inactive_off_count` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_off_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hoff : OMA.S_oeis_a284024.cell 782 t i j = false) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 2 ∨ s = 3
```

- `A284024Work.coordinate_cases` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.coordinate_cases (i : ℤ) :
  i = 0 ∨ i = 1 ∨ i = -1 ∨ i % 2 = 0 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0 ∨ i % 2 = 1 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0
```

- `A284024Work.stalled_fixed` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_fixed (i j : ℤ) :
  A284024Work.update (A284024Work.stalled i j) (A284024Work.stalled (i + 1) j) (A284024Work.stalled (i - 1) j)
      (A284024Work.stalled i (j + 1)) (A284024Work.stalled i (j - 1)) =
    A284024Work.stalled i j
```

- `A284024Work.stalled_axis` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_axis (i : ℤ) : A284024Work.stalled i 0 = decide (i = 0)
```

- `A284024Work.stalled_support` · line 133 · verified · axioms none

```lean
A284024Work.stalled_support : A284024Work.stalled 2 1 = false
```

- `A284024Work.stalled_diagonal` · line 135 · verified · axioms none

```lean
A284024Work.stalled_diagonal : A284024Work.stalled 1 1 = true
```

- `A284024Work.stalled_swap` · line 137 · verified · axioms `propext`

```lean
A284024Work.stalled_swap (i j : ℤ) : A284024Work.stalled j i = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_i` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_i (i j : ℤ) : A284024Work.stalled (-i) j = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_j` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_j (i j : ℤ) : A284024Work.stalled i (-j) = A284024Work.stalled i j
```

- `A284024Work.stalled_evolve` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_evolve (t : ℕ) (i j : ℤ) : A284024Work.evolve A284024Work.stalled t i j = A284024Work.stalled i j
```

- `A284024Work.stationary_clock_countermodel` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stationary_clock_countermodel :
  (∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 0 0 = true) ∧
    (∀ (t : ℕ) (i : ℤ), i ≠ 0 → A284024Work.evolve A284024Work.stalled t i 0 = false) ∧
      ∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 2 1 = false
```

- `A284024Work.normalize_fixed` · line 176 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.normalize_fixed (f : ℤ → ℤ → Bool) (p i j : ℤ) (hp : (p - i - j) % 2 = 0) :
  A284024Work.fieldUpdate (A284024Work.normalize f p) i j = A284024Work.normalize f p i j
```

- `A284024Work.paired_of_fixed` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.paired_of_fixed (f : ℤ → ℤ → Bool) (p : ℤ)
  (hf : ∀ (i j : ℤ), (p - i - j) % 2 = 0 → A284024Work.fieldUpdate f i j = f i j) (t : ℕ) (i j : ℤ)
  (hp : (p + ↑t - i - j) % 2 = 0) : A284024Work.evolve f (t + 1) i j = A284024Work.evolve f t i j
```

- `A284024Work.normalize_paired` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_paired (f : ℤ → ℤ → Bool) (p : ℤ) (t : ℕ) (i j : ℤ) (hp : (p + ↑t - i - j) % 2 = 0) :
  A284024Work.evolve (A284024Work.normalize f p) (t + 1) i j = A284024Work.evolve (A284024Work.normalize f p) t i j
```

- `A284024Work.negLeft` · line 210 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negLeft (i : ℤ) : -i + 1 = -(i - 1)
```

- `A284024Work.negRight` · line 212 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negRight (i : ℤ) : -i - 1 = -(i + 1)
```

- `A284024Work.cell_neg_i` · line 215 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_i (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t (-i) j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_neg_j` · line 225 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_j (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t i (-j) = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_swap` · line 235 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_swap (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t j i = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_natAbs` · line 245 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_natAbs (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t ↑i.natAbs ↑j.natAbs
```

- `A284024Work.rowUpdate_bit` · line 262 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.rowUpdate_bit (c e w n s x : ℕ) :
  (A284024Work.rowUpdate c e w n s).testBit x =
    A284024Work.update (c.testBit x) (e.testBit x) (w.testBit x) (n.testBit x) (s.testBit x)
```

- `A284024Work.one_bit` · line 271 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.one_bit (x : ℕ) : Nat.testBit 1 x = decide (x = 0)
```

- `A284024Work.westRow_bit` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.westRow_bit (c x : ℕ) : (A284024Work.westRow c).testBit x = c.testBit (A284024Work.reflectedPred x)
```

- `A284024Work.packedStep_bit` · line 393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.packedStep_bit (t x y : ℕ) :
  (A284024Work.packedStep t y).testBit x =
    A284024Work.update ((A284024Work.packedRow t y).testBit x) ((A284024Work.packedRow t y).testBit (x + 1))
      ((A284024Work.packedRow t y).testBit (A284024Work.reflectedPred x)) ((A284024Work.packedRow t (y + 1)).testBit x)
      ((A284024Work.packedRow t (A284024Work.reflectedPred y)).testBit x)
```

- `A284024Work.packed_certificate` · line 402 · verified · axioms `propext`

```lean
A284024Work.packed_certificate (t : Fin 100) (y : Fin (202 - ↑t)) :
  A284024Work.packedStep ↑t ↑y = A284024Work.packedRow (↑t + 1) ↑y
```

- `A284024Work.packed_step_ok` · line 406 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.packed_step_ok (t y : ℕ) (ht : t < 100) (hy : t + y < 202) :
  A284024Work.packedStep t y = A284024Work.packedRow (t + 1) y
```

- `A284024Work.natAbs_pred` · line 410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.natAbs_pred (x : ℕ) : (↑x - 1).natAbs = A284024Work.reflectedPred x
```

- `A284024Work.initial_row` · line 413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.initial_row (y : ℕ) : A284024Work.packedRow 0 y = if y = 0 then 1 else 0
```

- `A284024Work.cell_packed` · line 416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.cell_packed (t : ℕ) (ht : t ≤ 100) (i j : ℤ) (hj : t + j.natAbs ≤ 202) :
  OMA.S_oeis_a284024.cell 782 t i j = (A284024Work.packedRow t j.natAbs).testBit i.natAbs
```

- `A284024Work.update_swap_ew` · line 439 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.update_swap_ew (c e w n s : Bool) : A284024Work.update c e w n s = A284024Work.update c w e n s
```

- `A284024Work.update_swap_ns` · line 444 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.update_swap_ns (c e w n s : Bool) : A284024Work.update c e w n s = A284024Work.update c e w s n
```

- `A284024Work.abs_neighbors` · line 452 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.abs_neighbors (i : ℤ) :
  (i + 1).natAbs = i.natAbs + 1 ∧ (i - 1).natAbs = A284024Work.reflectedPred i.natAbs ∨
    (i - 1).natAbs = i.natAbs + 1 ∧ (i + 1).natAbs = A284024Work.reflectedPred i.natAbs
```

- `A284024Work.rowStep_at_integer` · line 458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.rowStep_at_integer (r : ℕ → ℕ) (i j : ℤ) :
  A284024Work.update ((r j.natAbs).testBit i.natAbs) ((r j.natAbs).testBit (i + 1).natAbs)
      ((r j.natAbs).testBit (i - 1).natAbs) ((r (j + 1).natAbs).testBit i.natAbs)
      ((r (j - 1).natAbs).testBit i.natAbs) =
    (A284024Work.rowStep r j.natAbs).testBit i.natAbs
```

- `A284024Work.finite_row_certificate_correct` · line 468 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.finite_row_certificate_correct (f : ℤ → ℤ → Bool) (r : ℕ → ℕ → ℕ) (N B : ℕ)
  (hzero : ∀ (i j : ℤ), i.natAbs ≤ B → j.natAbs ≤ B → f i j = (r 0 j.natAbs).testBit i.natAbs)
  (hstep : ∀ t < N, ∀ (y : ℕ), t + y < B → A284024Work.rowStep (r t) y = r (t + 1) y) (t : ℕ) (ht : t ≤ N) (i j : ℤ)
  (hi : t + i.natAbs ≤ B) (hj : t + j.natAbs ≤ B) : A284024Work.evolve f t i j = (r t j.natAbs).testBit i.natAbs
```

- `A284024Work.fieldUpdate_neg_i` · line 486 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.fieldUpdate_neg_i (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f (-i) j = f i j) (i j : ℤ) :
  A284024Work.fieldUpdate f (-i) j = A284024Work.fieldUpdate f i j
```

- `A284024Work.fieldUpdate_neg_j` · line 493 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.fieldUpdate_neg_j (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f i (-j) = f i j) (i j : ℤ) :
  A284024Work.fieldUpdate f i (-j) = A284024Work.fieldUpdate f i j
```

- `A284024Work.fieldUpdate_swap` · line 500 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.fieldUpdate_swap (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f j i = f i j) (i j : ℤ) :
  A284024Work.fieldUpdate f j i = A284024Work.fieldUpdate f i j
```

- `A284024Work.normalize_neg_i` · line 509 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_neg_i (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f (-i) j = f i j) (p i j : ℤ) :
  A284024Work.normalize f p (-i) j = A284024Work.normalize f p i j
```

- `A284024Work.normalize_neg_j` · line 516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_neg_j (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f i (-j) = f i j) (p i j : ℤ) :
  A284024Work.normalize f p i (-j) = A284024Work.normalize f p i j
```

- `A284024Work.normalize_swap` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_swap (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f j i = f i j) (p i j : ℤ) :
  A284024Work.normalize f p j i = A284024Work.normalize f p i j
```

- `A284024Work.field_natAbs` · line 530 · verified · axioms none

```lean
A284024Work.field_natAbs (f : ℤ → ℤ → Bool) (hi : ∀ (i j : ℤ), f (-i) j = f i j) (hj : ∀ (i j : ℤ), f i (-j) = f i j)
  (i j : ℤ) : f i j = f ↑i.natAbs ↑j.natAbs
```

- `A284024Work.rawPerturbation_neg_i` · line 553 · verified · axioms `propext`

```lean
A284024Work.rawPerturbation_neg_i (i j : ℤ) : A284024Work.rawPerturbation (-i) j = A284024Work.rawPerturbation i j
```

- `A284024Work.rawPerturbation_neg_j` · line 556 · verified · axioms `propext`

```lean
A284024Work.rawPerturbation_neg_j (i j : ℤ) : A284024Work.rawPerturbation i (-j) = A284024Work.rawPerturbation i j
```

- `A284024Work.rawPerturbation_swap` · line 559 · verified · axioms `propext`

```lean
A284024Work.rawPerturbation_swap (i j : ℤ) : A284024Work.rawPerturbation j i = A284024Work.rawPerturbation i j
```

- `A284024Work.perturbation_neg_i` · line 562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_neg_i (i j : ℤ) : A284024Work.perturbation (-i) j = A284024Work.perturbation i j
```

- `A284024Work.perturbation_neg_j` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_neg_j (i j : ℤ) : A284024Work.perturbation i (-j) = A284024Work.perturbation i j
```

- `A284024Work.perturbation_swap` · line 568 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_swap (i j : ℤ) : A284024Work.perturbation j i = A284024Work.perturbation i j
```

- `A284024Work.perturbation_natAbs` · line 571 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_natAbs (i j : ℤ) : A284024Work.perturbation i j = A284024Work.perturbation ↑i.natAbs ↑j.natAbs
```

- `A284024Work.perturb_initial_certificate` · line 649 · verified · axioms `propext`

```lean
A284024Work.perturb_initial_certificate (x y : Fin 71) :
  A284024Work.perturbation ↑↑x ↑↑y = (A284024Work.perturbRow 0 ↑y).testBit ↑x
```

- `A284024Work.perturb_step_certificate` · line 655 · verified · axioms `propext`

```lean
A284024Work.perturb_step_certificate (t : Fin 67) (y : Fin (70 - ↑t)) :
  A284024Work.rowStep (A284024Work.perturbRow ↑t) ↑y = A284024Work.perturbRow (↑t + 1) ↑y
```

- `A284024Work.perturb_initial` · line 659 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturb_initial (i j : ℤ) (hi : i.natAbs ≤ 70) (hj : j.natAbs ≤ 70) :
  A284024Work.perturbation i j = (A284024Work.perturbRow 0 j.natAbs).testBit i.natAbs
```

- `A284024Work.perturb_step` · line 664 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.perturb_step (t : ℕ) (ht : t < 67) (y : ℕ) (hy : t + y < 70) :
  A284024Work.rowStep (A284024Work.perturbRow t) y = A284024Work.perturbRow (t + 1) y
```

- `A284024Work.perturbation_loses_support` · line 668 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_loses_support : A284024Work.evolve A284024Work.perturbation 67 2 1 = false
```

- `A284024Work.perturbation_close_certificate` · line 675 · verified · axioms `propext`

```lean
A284024Work.perturbation_close_certificate (x y : Fin 20) :
  ↑x + ↑y < 20 → (A284024Work.perturbRow 0 ↑y).testBit ↑x = (A284024Work.packedRow 100 ↑y).testBit ↑x
```

- `A284024Work.perturbation_agrees_near_origin` · line 679 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_agrees_near_origin (i j : ℤ) (h : i.natAbs + j.natAbs < 20) :
  A284024Work.perturbation i j = OMA.S_oeis_a284024.cell 782 100 i j
```

- `A284024Work.perturbation_remains_paired` · line 684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_remains_paired (t : ℕ) (i j : ℤ) (h : (↑t - i - j) % 2 = 0) :
  A284024Work.evolve A284024Work.perturbation (t + 1) i j = A284024Work.evolve A284024Work.perturbation t i j
```

### [`Prefix.lean`](lean/Prefix.lean)

**verified.**

- `A284024Work.update_eq` · line 48 · verified · axioms `propext`

```lean
A284024Work.update_eq (c e w n s : Bool) :
  A284024Work.update c e w n s =
    (decide (e.toNat + w.toNat + n.toNat + s.toNat = 1) || decide (e.toNat + w.toNat + n.toNat + s.toNat = 4) ||
      c && decide (e.toNat + w.toNat + n.toNat + s.toNat = 0))
```

- `A284024Work.update_idempotent` · line 55 · verified · axioms `propext`

```lean
A284024Work.update_idempotent (c e w n s : Bool) :
  A284024Work.update (A284024Work.update c e w n s) e w n s = A284024Work.update c e w n s
```

- `A284024Work.update_isolated` · line 59 · verified · axioms `propext`

```lean
A284024Work.update_isolated (c : Bool) : A284024Work.update c false false false false = c
```

- `A284024Work.cell_step` · line 62 · verified · axioms `propext`

```lean
A284024Work.cell_step (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j =
    A284024Work.update (OMA.S_oeis_a284024.cell 782 t i j) (OMA.S_oeis_a284024.cell 782 t (i + 1) j)
      (OMA.S_oeis_a284024.cell 782 t (i - 1) j) (OMA.S_oeis_a284024.cell 782 t i (j + 1))
      (OMA.S_oeis_a284024.cell 782 t i (j - 1))
```

- `A284024Work.paired` · line 67 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.paired (t : ℕ) (i j : ℤ) (h : (↑t - i - j) % 2 = 0) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.inactive_on_count` · line 83 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_on_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hon : OMA.S_oeis_a284024.cell 782 t i j = true) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 1 ∨ s = 4
```

- `A284024Work.inactive_off_count` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_off_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hoff : OMA.S_oeis_a284024.cell 782 t i j = false) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 2 ∨ s = 3
```

- `A284024Work.coordinate_cases` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.coordinate_cases (i : ℤ) :
  i = 0 ∨ i = 1 ∨ i = -1 ∨ i % 2 = 0 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0 ∨ i % 2 = 1 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0
```

- `A284024Work.stalled_fixed` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_fixed (i j : ℤ) :
  A284024Work.update (A284024Work.stalled i j) (A284024Work.stalled (i + 1) j) (A284024Work.stalled (i - 1) j)
      (A284024Work.stalled i (j + 1)) (A284024Work.stalled i (j - 1)) =
    A284024Work.stalled i j
```

- `A284024Work.stalled_axis` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_axis (i : ℤ) : A284024Work.stalled i 0 = decide (i = 0)
```

- `A284024Work.stalled_support` · line 133 · verified · axioms none

```lean
A284024Work.stalled_support : A284024Work.stalled 2 1 = false
```

- `A284024Work.stalled_diagonal` · line 135 · verified · axioms none

```lean
A284024Work.stalled_diagonal : A284024Work.stalled 1 1 = true
```

- `A284024Work.stalled_swap` · line 137 · verified · axioms `propext`

```lean
A284024Work.stalled_swap (i j : ℤ) : A284024Work.stalled j i = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_i` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_i (i j : ℤ) : A284024Work.stalled (-i) j = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_j` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_j (i j : ℤ) : A284024Work.stalled i (-j) = A284024Work.stalled i j
```

- `A284024Work.stalled_evolve` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_evolve (t : ℕ) (i j : ℤ) : A284024Work.evolve A284024Work.stalled t i j = A284024Work.stalled i j
```

- `A284024Work.stationary_clock_countermodel` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stationary_clock_countermodel :
  (∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 0 0 = true) ∧
    (∀ (t : ℕ) (i : ℤ), i ≠ 0 → A284024Work.evolve A284024Work.stalled t i 0 = false) ∧
      ∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 2 1 = false
```

- `A284024Work.normalize_fixed` · line 176 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.normalize_fixed (f : ℤ → ℤ → Bool) (p i j : ℤ) (hp : (p - i - j) % 2 = 0) :
  A284024Work.fieldUpdate (A284024Work.normalize f p) i j = A284024Work.normalize f p i j
```

- `A284024Work.paired_of_fixed` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.paired_of_fixed (f : ℤ → ℤ → Bool) (p : ℤ)
  (hf : ∀ (i j : ℤ), (p - i - j) % 2 = 0 → A284024Work.fieldUpdate f i j = f i j) (t : ℕ) (i j : ℤ)
  (hp : (p + ↑t - i - j) % 2 = 0) : A284024Work.evolve f (t + 1) i j = A284024Work.evolve f t i j
```

- `A284024Work.normalize_paired` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_paired (f : ℤ → ℤ → Bool) (p : ℤ) (t : ℕ) (i j : ℤ) (hp : (p + ↑t - i - j) % 2 = 0) :
  A284024Work.evolve (A284024Work.normalize f p) (t + 1) i j = A284024Work.evolve (A284024Work.normalize f p) t i j
```

- `A284024Work.negLeft` · line 210 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negLeft (i : ℤ) : -i + 1 = -(i - 1)
```

- `A284024Work.negRight` · line 212 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negRight (i : ℤ) : -i - 1 = -(i + 1)
```

- `A284024Work.cell_neg_i` · line 215 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_i (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t (-i) j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_neg_j` · line 225 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_j (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t i (-j) = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_swap` · line 235 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_swap (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t j i = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_natAbs` · line 245 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_natAbs (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t ↑i.natAbs ↑j.natAbs
```

- `A284024Work.rowUpdate_bit` · line 262 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.rowUpdate_bit (c e w n s x : ℕ) :
  (A284024Work.rowUpdate c e w n s).testBit x =
    A284024Work.update (c.testBit x) (e.testBit x) (w.testBit x) (n.testBit x) (s.testBit x)
```

- `A284024Work.one_bit` · line 271 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.one_bit (x : ℕ) : Nat.testBit 1 x = decide (x = 0)
```

- `A284024Work.westRow_bit` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.westRow_bit (c x : ℕ) : (A284024Work.westRow c).testBit x = c.testBit (A284024Work.reflectedPred x)
```

- `A284024Work.packedStep_bit` · line 393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.packedStep_bit (t x y : ℕ) :
  (A284024Work.packedStep t y).testBit x =
    A284024Work.update ((A284024Work.packedRow t y).testBit x) ((A284024Work.packedRow t y).testBit (x + 1))
      ((A284024Work.packedRow t y).testBit (A284024Work.reflectedPred x)) ((A284024Work.packedRow t (y + 1)).testBit x)
      ((A284024Work.packedRow t (A284024Work.reflectedPred y)).testBit x)
```

- `A284024Work.packed_certificate` · line 402 · verified · axioms `propext`

```lean
A284024Work.packed_certificate (t : Fin 100) (y : Fin (202 - ↑t)) :
  A284024Work.packedStep ↑t ↑y = A284024Work.packedRow (↑t + 1) ↑y
```

- `A284024Work.packed_step_ok` · line 406 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.packed_step_ok (t y : ℕ) (ht : t < 100) (hy : t + y < 202) :
  A284024Work.packedStep t y = A284024Work.packedRow (t + 1) y
```

- `A284024Work.natAbs_pred` · line 410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.natAbs_pred (x : ℕ) : (↑x - 1).natAbs = A284024Work.reflectedPred x
```

- `A284024Work.initial_row` · line 413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.initial_row (y : ℕ) : A284024Work.packedRow 0 y = if y = 0 then 1 else 0
```

- `A284024Work.cell_packed` · line 416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.cell_packed (t : ℕ) (ht : t ≤ 100) (i j : ℤ) (hj : t + j.natAbs ≤ 202) :
  OMA.S_oeis_a284024.cell 782 t i j = (A284024Work.packedRow t j.natAbs).testBit i.natAbs
```

- `A284024Work.a_eq_packed` · line 441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.a_eq_packed (n : ℕ) (hn : n ≤ 100) : OMA.S_oeis_a284024.a n = A284024Work.packedA n
```

- `A284024Work.packed_recurrence_prefix` · line 452 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.packed_recurrence_prefix (n : Fin 101) :
  33 ≤ ↑n →
    A284024Work.packedA ↑n =
      A284024Work.packedA (↑n - 1) - A284024Work.packedA (↑n - 2) + A284024Work.packedA (↑n - 3) +
              100000000 * A284024Work.packedA (↑n - 8) -
            100000000 * A284024Work.packedA (↑n - 9) +
          100000000 * A284024Work.packedA (↑n - 10) -
        100000000 * A284024Work.packedA (↑n - 11)
```

- `A284024Work.recurrence_prefix` · line 458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.recurrence_prefix (n : ℕ) (hn : 33 ≤ n) (hN : n ≤ 100) :
  OMA.S_oeis_a284024.a n =
    OMA.S_oeis_a284024.a (n - 1) - OMA.S_oeis_a284024.a (n - 2) + OMA.S_oeis_a284024.a (n - 3) +
            100000000 * OMA.S_oeis_a284024.a (n - 8) -
          100000000 * OMA.S_oeis_a284024.a (n - 9) +
        100000000 * OMA.S_oeis_a284024.a (n - 10) -
      100000000 * OMA.S_oeis_a284024.a (n - 11)
```

- `A284024Work.packed_support_prefix` · line 469 · verified · axioms `propext`

```lean
A284024Work.packed_support_prefix (t : Fin 101) : 21 ≤ ↑t → (A284024Work.packedRow (↑t) 1).testBit 2 = true
```

- `A284024Work.support_prefix` · line 472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.support_prefix (t : ℕ) (ht : 21 ≤ t) (hN : t ≤ 100) : OMA.S_oeis_a284024.cell 782 t 2 1 = true
```

### [`Scratch.lean`](lean/unverified/Scratch.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.testBit_toNat`

No named theorems or lemmas found.

### [`external-h2.lean`](lean/unverified/external-h2.lean)

**unverified — fails.**

First error

> Details omitted by the publication scan.

No named theorems or lemmas found.

### [`reduction-r2.lean`](lean/reduction-r2.lean)

**verified.**

- `OMA.R_oeis_a284024_R1_H2_R2.finite_core` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a284024_R1_H2_R2.finite_core :
  (∀ (t : ℕ), 22 ≤ t → t < 30 → OMA.S_oeis_a284024.cell 782 t 2 1 = true) ∧
    ∀ (i j : ℤ),
      i.natAbs ≤ 12 →
        j.natAbs ≤ 12 →
          OMA.S_oeis_a284024.cell 782 30 i j =
            (#[3, 863574, 1364640, 535184, 304240, 70272, 1297728, 1511424, 2073856, 1561088, 1280000, 65536, 507904,
                        65536, 65536][min i.natAbs j.natAbs]?.getD
                  0).testBit
              (max i.natAbs j.natAbs)
```

- `OMA.R_oeis_a284024_R1_H2_R2.main` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a284024_R1_H2_R2.main :
  OMA.R_oeis_a284024_R1_H2_R2.H1 → OMA.R_oeis_a284024_R1_H2_R2.H2 → OMA.R_oeis_a284024_R1.H2
```

### [`salvage-audit-all.lean`](lean/salvage-audit-all.lean)

**verified.**

- `A284024Work.update_eq` · line 36 · verified · axioms `propext`

```lean
A284024Work.update_eq (c e w n s : Bool) :
  A284024Work.update c e w n s =
    (decide (e.toNat + w.toNat + n.toNat + s.toNat = 1) || decide (e.toNat + w.toNat + n.toNat + s.toNat = 4) ||
      c && decide (e.toNat + w.toNat + n.toNat + s.toNat = 0))
```

- `A284024Work.update_idempotent` · line 43 · verified · axioms `propext`

```lean
A284024Work.update_idempotent (c e w n s : Bool) :
  A284024Work.update (A284024Work.update c e w n s) e w n s = A284024Work.update c e w n s
```

- `A284024Work.update_isolated` · line 47 · verified · axioms `propext`

```lean
A284024Work.update_isolated (c : Bool) : A284024Work.update c false false false false = c
```

- `A284024Work.cell_step` · line 50 · verified · axioms `propext`

```lean
A284024Work.cell_step (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j =
    A284024Work.update (OMA.S_oeis_a284024.cell 782 t i j) (OMA.S_oeis_a284024.cell 782 t (i + 1) j)
      (OMA.S_oeis_a284024.cell 782 t (i - 1) j) (OMA.S_oeis_a284024.cell 782 t i (j + 1))
      (OMA.S_oeis_a284024.cell 782 t i (j - 1))
```

- `A284024Work.paired` · line 55 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.paired (t : ℕ) (i j : ℤ) (h : (↑t - i - j) % 2 = 0) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.inactive_on_count` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_on_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hon : OMA.S_oeis_a284024.cell 782 t i j = true) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 1 ∨ s = 4
```

- `A284024Work.inactive_off_count` · line 86 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_off_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hoff : OMA.S_oeis_a284024.cell 782 t i j = false) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 2 ∨ s = 3
```

- `A284024Work.coordinate_cases` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.coordinate_cases (i : ℤ) :
  i = 0 ∨ i = 1 ∨ i = -1 ∨ i % 2 = 0 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0 ∨ i % 2 = 1 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0
```

- `A284024Work.stalled_fixed` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_fixed (i j : ℤ) :
  A284024Work.update (A284024Work.stalled i j) (A284024Work.stalled (i + 1) j) (A284024Work.stalled (i - 1) j)
      (A284024Work.stalled i (j + 1)) (A284024Work.stalled i (j - 1)) =
    A284024Work.stalled i j
```

- `A284024Work.stalled_axis` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_axis (i : ℤ) : A284024Work.stalled i 0 = decide (i = 0)
```

- `A284024Work.stalled_support` · line 121 · verified · axioms none

```lean
A284024Work.stalled_support : A284024Work.stalled 2 1 = false
```

- `A284024Work.stalled_diagonal` · line 123 · verified · axioms none

```lean
A284024Work.stalled_diagonal : A284024Work.stalled 1 1 = true
```

- `A284024Work.stalled_swap` · line 125 · verified · axioms `propext`

```lean
A284024Work.stalled_swap (i j : ℤ) : A284024Work.stalled j i = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_i` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_i (i j : ℤ) : A284024Work.stalled (-i) j = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_j` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_j (i j : ℤ) : A284024Work.stalled i (-j) = A284024Work.stalled i j
```

- `A284024Work.stalled_evolve` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_evolve (t : ℕ) (i j : ℤ) : A284024Work.evolve A284024Work.stalled t i j = A284024Work.stalled i j
```

- `A284024Work.stationary_clock_countermodel` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stationary_clock_countermodel :
  (∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 0 0 = true) ∧
    (∀ (t : ℕ) (i : ℤ), i ≠ 0 → A284024Work.evolve A284024Work.stalled t i 0 = false) ∧
      ∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 2 1 = false
```

- `A284024Work.normalize_fixed` · line 164 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.normalize_fixed (f : ℤ → ℤ → Bool) (p i j : ℤ) (hp : (p - i - j) % 2 = 0) :
  A284024Work.fieldUpdate (A284024Work.normalize f p) i j = A284024Work.normalize f p i j
```

- `A284024Work.paired_of_fixed` · line 174 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.paired_of_fixed (f : ℤ → ℤ → Bool) (p : ℤ)
  (hf : ∀ (i j : ℤ), (p - i - j) % 2 = 0 → A284024Work.fieldUpdate f i j = f i j) (t : ℕ) (i j : ℤ)
  (hp : (p + ↑t - i - j) % 2 = 0) : A284024Work.evolve f (t + 1) i j = A284024Work.evolve f t i j
```

- `A284024Work.normalize_paired` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_paired (f : ℤ → ℤ → Bool) (p : ℤ) (t : ℕ) (i j : ℤ) (hp : (p + ↑t - i - j) % 2 = 0) :
  A284024Work.evolve (A284024Work.normalize f p) (t + 1) i j = A284024Work.evolve (A284024Work.normalize f p) t i j
```

- `A284024Work.negLeft` · line 198 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negLeft (i : ℤ) : -i + 1 = -(i - 1)
```

- `A284024Work.negRight` · line 200 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negRight (i : ℤ) : -i - 1 = -(i + 1)
```

- `A284024Work.cell_neg_i` · line 203 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_i (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t (-i) j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_neg_j` · line 213 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_j (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t i (-j) = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_swap` · line 223 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_swap (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t j i = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_natAbs` · line 233 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_natAbs (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t ↑i.natAbs ↑j.natAbs
```

- `A284024Work.rowUpdate_bit` · line 250 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.rowUpdate_bit (c e w n s x : ℕ) :
  (A284024Work.rowUpdate c e w n s).testBit x =
    A284024Work.update (c.testBit x) (e.testBit x) (w.testBit x) (n.testBit x) (s.testBit x)
```

- `A284024Work.one_bit` · line 259 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.one_bit (x : ℕ) : Nat.testBit 1 x = decide (x = 0)
```

- `A284024Work.westRow_bit` · line 266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.westRow_bit (c x : ℕ) : (A284024Work.westRow c).testBit x = c.testBit (A284024Work.reflectedPred x)
```

- `A284024Work.packedStep_bit` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.packedStep_bit (t x y : ℕ) :
  (A284024Work.packedStep t y).testBit x =
    A284024Work.update ((A284024Work.packedRow t y).testBit x) ((A284024Work.packedRow t y).testBit (x + 1))
      ((A284024Work.packedRow t y).testBit (A284024Work.reflectedPred x)) ((A284024Work.packedRow t (y + 1)).testBit x)
      ((A284024Work.packedRow t (A284024Work.reflectedPred y)).testBit x)
```

- `A284024Work.packed_certificate` · line 390 · verified · axioms `propext`

```lean
A284024Work.packed_certificate (t : Fin 100) (y : Fin (202 - ↑t)) :
  A284024Work.packedStep ↑t ↑y = A284024Work.packedRow (↑t + 1) ↑y
```

- `A284024Work.packed_step_ok` · line 394 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.packed_step_ok (t y : ℕ) (ht : t < 100) (hy : t + y < 202) :
  A284024Work.packedStep t y = A284024Work.packedRow (t + 1) y
```

- `A284024Work.natAbs_pred` · line 398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.natAbs_pred (x : ℕ) : (↑x - 1).natAbs = A284024Work.reflectedPred x
```

- `A284024Work.initial_row` · line 401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.initial_row (y : ℕ) : A284024Work.packedRow 0 y = if y = 0 then 1 else 0
```

- `A284024Work.cell_packed` · line 404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.cell_packed (t : ℕ) (ht : t ≤ 100) (i j : ℤ) (hj : t + j.natAbs ≤ 202) :
  OMA.S_oeis_a284024.cell 782 t i j = (A284024Work.packedRow t j.natAbs).testBit i.natAbs
```

- `A284024Work.update_swap_ew` · line 427 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.update_swap_ew (c e w n s : Bool) : A284024Work.update c e w n s = A284024Work.update c w e n s
```

- `A284024Work.update_swap_ns` · line 432 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.update_swap_ns (c e w n s : Bool) : A284024Work.update c e w n s = A284024Work.update c e w s n
```

- `A284024Work.abs_neighbors` · line 440 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.abs_neighbors (i : ℤ) :
  (i + 1).natAbs = i.natAbs + 1 ∧ (i - 1).natAbs = A284024Work.reflectedPred i.natAbs ∨
    (i - 1).natAbs = i.natAbs + 1 ∧ (i + 1).natAbs = A284024Work.reflectedPred i.natAbs
```

- `A284024Work.rowStep_at_integer` · line 446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.rowStep_at_integer (r : ℕ → ℕ) (i j : ℤ) :
  A284024Work.update ((r j.natAbs).testBit i.natAbs) ((r j.natAbs).testBit (i + 1).natAbs)
      ((r j.natAbs).testBit (i - 1).natAbs) ((r (j + 1).natAbs).testBit i.natAbs)
      ((r (j - 1).natAbs).testBit i.natAbs) =
    (A284024Work.rowStep r j.natAbs).testBit i.natAbs
```

- `A284024Work.finite_row_certificate_correct` · line 456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.finite_row_certificate_correct (f : ℤ → ℤ → Bool) (r : ℕ → ℕ → ℕ) (N B : ℕ)
  (hzero : ∀ (i j : ℤ), i.natAbs ≤ B → j.natAbs ≤ B → f i j = (r 0 j.natAbs).testBit i.natAbs)
  (hstep : ∀ t < N, ∀ (y : ℕ), t + y < B → A284024Work.rowStep (r t) y = r (t + 1) y) (t : ℕ) (ht : t ≤ N) (i j : ℤ)
  (hi : t + i.natAbs ≤ B) (hj : t + j.natAbs ≤ B) : A284024Work.evolve f t i j = (r t j.natAbs).testBit i.natAbs
```

- `A284024Work.fieldUpdate_neg_i` · line 474 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.fieldUpdate_neg_i (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f (-i) j = f i j) (i j : ℤ) :
  A284024Work.fieldUpdate f (-i) j = A284024Work.fieldUpdate f i j
```

- `A284024Work.fieldUpdate_neg_j` · line 481 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.fieldUpdate_neg_j (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f i (-j) = f i j) (i j : ℤ) :
  A284024Work.fieldUpdate f i (-j) = A284024Work.fieldUpdate f i j
```

- `A284024Work.fieldUpdate_swap` · line 488 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.fieldUpdate_swap (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f j i = f i j) (i j : ℤ) :
  A284024Work.fieldUpdate f j i = A284024Work.fieldUpdate f i j
```

- `A284024Work.normalize_neg_i` · line 497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_neg_i (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f (-i) j = f i j) (p i j : ℤ) :
  A284024Work.normalize f p (-i) j = A284024Work.normalize f p i j
```

- `A284024Work.normalize_neg_j` · line 504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_neg_j (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f i (-j) = f i j) (p i j : ℤ) :
  A284024Work.normalize f p i (-j) = A284024Work.normalize f p i j
```

- `A284024Work.normalize_swap` · line 511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_swap (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f j i = f i j) (p i j : ℤ) :
  A284024Work.normalize f p j i = A284024Work.normalize f p i j
```

- `A284024Work.field_natAbs` · line 518 · verified · axioms none

```lean
A284024Work.field_natAbs (f : ℤ → ℤ → Bool) (hi : ∀ (i j : ℤ), f (-i) j = f i j) (hj : ∀ (i j : ℤ), f i (-j) = f i j)
  (i j : ℤ) : f i j = f ↑i.natAbs ↑j.natAbs
```

- `A284024Work.rawPerturbation_neg_i` · line 541 · verified · axioms `propext`

```lean
A284024Work.rawPerturbation_neg_i (i j : ℤ) : A284024Work.rawPerturbation (-i) j = A284024Work.rawPerturbation i j
```

- `A284024Work.rawPerturbation_neg_j` · line 544 · verified · axioms `propext`

```lean
A284024Work.rawPerturbation_neg_j (i j : ℤ) : A284024Work.rawPerturbation i (-j) = A284024Work.rawPerturbation i j
```

- `A284024Work.rawPerturbation_swap` · line 547 · verified · axioms `propext`

```lean
A284024Work.rawPerturbation_swap (i j : ℤ) : A284024Work.rawPerturbation j i = A284024Work.rawPerturbation i j
```

- `A284024Work.perturbation_neg_i` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_neg_i (i j : ℤ) : A284024Work.perturbation (-i) j = A284024Work.perturbation i j
```

- `A284024Work.perturbation_neg_j` · line 553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_neg_j (i j : ℤ) : A284024Work.perturbation i (-j) = A284024Work.perturbation i j
```

- `A284024Work.perturbation_swap` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_swap (i j : ℤ) : A284024Work.perturbation j i = A284024Work.perturbation i j
```

- `A284024Work.perturbation_natAbs` · line 559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_natAbs (i j : ℤ) : A284024Work.perturbation i j = A284024Work.perturbation ↑i.natAbs ↑j.natAbs
```

- `A284024Work.perturb_initial_certificate` · line 637 · verified · axioms `propext`

```lean
A284024Work.perturb_initial_certificate (x y : Fin 71) :
  A284024Work.perturbation ↑↑x ↑↑y = (A284024Work.perturbRow 0 ↑y).testBit ↑x
```

- `A284024Work.perturb_step_certificate` · line 643 · verified · axioms `propext`

```lean
A284024Work.perturb_step_certificate (t : Fin 67) (y : Fin (70 - ↑t)) :
  A284024Work.rowStep (A284024Work.perturbRow ↑t) ↑y = A284024Work.perturbRow (↑t + 1) ↑y
```

- `A284024Work.perturb_initial` · line 647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturb_initial (i j : ℤ) (hi : i.natAbs ≤ 70) (hj : j.natAbs ≤ 70) :
  A284024Work.perturbation i j = (A284024Work.perturbRow 0 j.natAbs).testBit i.natAbs
```

- `A284024Work.perturb_step` · line 652 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.perturb_step (t : ℕ) (ht : t < 67) (y : ℕ) (hy : t + y < 70) :
  A284024Work.rowStep (A284024Work.perturbRow t) y = A284024Work.perturbRow (t + 1) y
```

- `A284024Work.perturbation_loses_support` · line 656 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_loses_support : A284024Work.evolve A284024Work.perturbation 67 2 1 = false
```

- `A284024Work.perturbation_close_certificate` · line 663 · verified · axioms `propext`

```lean
A284024Work.perturbation_close_certificate (x y : Fin 20) :
  ↑x + ↑y < 20 → (A284024Work.perturbRow 0 ↑y).testBit ↑x = (A284024Work.packedRow 100 ↑y).testBit ↑x
```

- `A284024Work.perturbation_agrees_near_origin` · line 667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_agrees_near_origin (i j : ℤ) (h : i.natAbs + j.natAbs < 20) :
  A284024Work.perturbation i j = OMA.S_oeis_a284024.cell 782 100 i j
```

- `A284024Work.perturbation_remains_paired` · line 672 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_remains_paired (t : ℕ) (i j : ℤ) (h : (↑t - i - j) % 2 = 0) :
  A284024Work.evolve A284024Work.perturbation (t + 1) i j = A284024Work.evolve A284024Work.perturbation t i j
```

- `A284024Work.a_eq_packed` · line 680 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.a_eq_packed (n : ℕ) (hn : n ≤ 100) : OMA.S_oeis_a284024.a n = A284024Work.packedA n
```

- `A284024Work.packed_recurrence_prefix` · line 691 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.packed_recurrence_prefix (n : Fin 101) :
  33 ≤ ↑n →
    A284024Work.packedA ↑n =
      A284024Work.packedA (↑n - 1) - A284024Work.packedA (↑n - 2) + A284024Work.packedA (↑n - 3) +
              100000000 * A284024Work.packedA (↑n - 8) -
            100000000 * A284024Work.packedA (↑n - 9) +
          100000000 * A284024Work.packedA (↑n - 10) -
        100000000 * A284024Work.packedA (↑n - 11)
```

- `A284024Work.recurrence_prefix` · line 697 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.recurrence_prefix (n : ℕ) (hn : 33 ≤ n) (hN : n ≤ 100) :
  OMA.S_oeis_a284024.a n =
    OMA.S_oeis_a284024.a (n - 1) - OMA.S_oeis_a284024.a (n - 2) + OMA.S_oeis_a284024.a (n - 3) +
            100000000 * OMA.S_oeis_a284024.a (n - 8) -
          100000000 * OMA.S_oeis_a284024.a (n - 9) +
        100000000 * OMA.S_oeis_a284024.a (n - 10) -
      100000000 * OMA.S_oeis_a284024.a (n - 11)
```

- `A284024Work.packed_support_prefix` · line 708 · verified · axioms `propext`

```lean
A284024Work.packed_support_prefix (t : Fin 101) : 21 ≤ ↑t → (A284024Work.packedRow (↑t) 1).testBit 2 = true
```

- `A284024Work.support_prefix` · line 711 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.support_prefix (t : ℕ) (ht : 21 ≤ t) (hN : t ≤ 100) : OMA.S_oeis_a284024.cell 782 t 2 1 = true
```

- `A284024Work.line_trial` · line 725 · verified · axioms `propext`

```lean
A284024Work.line_trial : (A284024Work.lineState 65 2112 30).testBit (2112 + 2 + 65) = true
```

- `A284024Work.line_trial_100` · line 730 · verified · axioms `propext`

```lean
A284024Work.line_trial_100 : (A284024Work.lineState 205 21012 100).testBit (21012 + 2 + 205) = true
```

- `A284024Work.embedZ_nonneg` · line 735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_nonneg (N S : ℕ) (i j : ℤ) (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) : 0 ≤ A284024Work.embedZ N S i j
```

- `A284024Work.embedZ_interior` · line 743 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_interior (N S : ℕ) (i j : ℤ) (hi : i.natAbs < N) (hj : j.natAbs < N) :
  ↑S + 1 ≤ A284024Work.embedZ N S i j
```

- `A284024Work.embedZ_initial` · line 751 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_initial (N S : ℕ) (hS : N < S) (i j : ℤ) (hi : i.natAbs ≤ N) :
  A284024Work.embedZ N S i j = ↑N * (↑S + 1) ↔ i = 0 ∧ j = 0
```

- `A284024Work.embed_steps` · line 772 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embed_steps (N S : ℕ) (i j : ℤ) (hi : i.natAbs < N) (hj : j.natAbs < N) :
  A284024Work.embed N S (i + 1) j = A284024Work.embed N S i j + 1 ∧
    A284024Work.embed N S (i - 1) j = A284024Work.embed N S i j - 1 ∧
      A284024Work.embed N S i (j + 1) = A284024Work.embed N S i j + S ∧
        A284024Work.embed N S i (j - 1) = A284024Work.embed N S i j - S ∧
          S ≤ A284024Work.embed N S i j ∧ 1 ≤ A284024Work.embed N S i j
```

- `A284024Work.lineStep_bit` · line 788 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.lineStep_bit (S v k : ℕ) (hS : S ≤ k) (h1 : 1 ≤ k) :
  (A284024Work.lineStep S v).testBit k =
    A284024Work.update (v.testBit k) (v.testBit (k + 1)) (v.testBit (k - 1)) (v.testBit (k + S)) (v.testBit (k - S))
```

- `A284024Work.line_initial` · line 793 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.line_initial (N S : ℕ) (hS : N < S) (i j : ℤ) (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) :
  OMA.S_oeis_a284024.cell 782 0 i j = (A284024Work.lineState S (N * (S + 1)) 0).testBit (A284024Work.embed N S i j)
```

- `A284024Work.cell_line` · line 805 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.cell_line (N S : ℕ) (hS : N < S) (t : ℕ) (i j : ℤ) (hi : t + i.natAbs ≤ N) (hj : t + j.natAbs ≤ N) :
  OMA.S_oeis_a284024.cell 782 t i j = (A284024Work.lineState S (N * (S + 1)) t).testBit (A284024Work.embed N S i j)
```

- `A284024Work.line_trial_500` · line 819 · verified · axioms `propext`

```lean
A284024Work.line_trial_500 : (A284024Work.lineState 503 253008 500).testBit 253513 = true
```

- `A284024Work.support_at_500` · line 822 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.support_at_500 : OMA.S_oeis_a284024.cell 782 500 2 1 = true
```

- `A284024Work.a_eq_line` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.a_eq_line (N S n : ℕ) (hS : N < S) (hN : 2 * n ≤ N) : OMA.S_oeis_a284024.a n = A284024Work.lineA N S n
```

- `A284024Work.list_getD_le_fold_max` · line 847 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.list_getD_le_fold_max (l : List ℕ) (n : ℕ) : l.getD n 0 ≤ List.foldr max 0 l
```

- `A284024Work.packed_row_100_bound` · line 858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.packed_row_100_bound (y : ℕ) : A284024Work.packedRow 100 y < 2 ^ 103
```

- `A284024Work.rawPerturbation_finite` · line 862 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.rawPerturbation_finite (i j : ℤ) (h : 102 < max i.natAbs j.natAbs) : A284024Work.rawPerturbation i j = false
```

- `A284024Work.perturbation_finite` · line 874 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_finite (i j : ℤ) (h : 103 < max i.natAbs j.natAbs) : A284024Work.perturbation i j = false
```

- `A284024Work.finite_phase_consistent_countermodel` · line 887 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.finite_phase_consistent_countermodel :
  ∃ f,
    (∀ (i j : ℤ), 103 < max i.natAbs j.natAbs → f i j = false) ∧
      (∀ (i j : ℤ), f (-i) j = f i j) ∧
        (∀ (i j : ℤ), f i (-j) = f i j) ∧
          (∀ (i j : ℤ), f j i = f i j) ∧
            (∀ (i j : ℤ), i.natAbs + j.natAbs < 20 → f i j = OMA.S_oeis_a284024.cell 782 100 i j) ∧
              (∀ (t : ℕ) (i j : ℤ),
                  (↑t - i - j) % 2 = 0 → A284024Work.evolve f (t + 1) i j = A284024Work.evolve f t i j) ∧
                A284024Work.evolve f 67 2 1 = false
```

- `A284024Work.evolve_cell` · line 899 · verified · axioms `propext`

```lean
A284024Work.evolve_cell (u t : ℕ) (i j : ℤ) :
  A284024Work.evolve (OMA.S_oeis_a284024.cell 782 u) t i j = OMA.S_oeis_a284024.cell 782 (u + t) i j
```

- `A284024Work.actual_support_167` · line 908 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.actual_support_167 : OMA.S_oeis_a284024.cell 782 167 2 1 = true
```

- `A284024Work.perturbation_changes_future_support` · line 912 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_changes_future_support :
  A284024Work.evolve A284024Work.perturbation 67 2 1 = false ∧
    A284024Work.evolve (OMA.S_oeis_a284024.cell 782 100) 67 2 1 = true
```

- `A284024Work.translation16_counterexample` · line 918 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.translation16_counterexample :
  OMA.S_oeis_a284024.cell 782 34 13 1 = true ∧ OMA.S_oeis_a284024.cell 782 50 29 1 = false
```

- `A284024Work.translation32_counterexample` · line 923 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.translation32_counterexample :
  OMA.S_oeis_a284024.cell 782 54 24 2 = false ∧ OMA.S_oeis_a284024.cell 782 86 56 2 = true
```

- `A284024Work.east_outside` · line 930 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.east_outside (t : ℕ) (i j : ℤ) (h : ↑t < i) : OMA.S_oeis_a284024.cell 782 t i j = false
```

- `A284024Work.frame_advance` · line 941 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.frame_advance (T P L : ℕ) (h : A284024Work.FrameEq T P L) : A284024Work.FrameEq (T + 1) P L
```

- `A284024Work.frame_forever` · line 951 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.frame_forever (T P L : ℕ) (h : A284024Work.FrameEq T P L) (k : ℕ) : A284024Work.FrameEq (T + k) P L
```

- `A284024Work.cell_abs_j` · line 956 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_abs_j (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t i ↑j.natAbs
```

- `A284024Work.frame64_certificate` · line 965 · verified · axioms `propext`

```lean
A284024Work.frame64_certificate (d y : Fin 65) :
  ↑d + ↑y ≤ 64 →
    (A284024Work.lineState 309 (308 * 310) 154).testBit (A284024Work.embed 308 309 (154 - ↑↑d) ↑↑y) =
      (A284024Work.lineState 309 (308 * 310) 90).testBit (A284024Work.embed 308 309 (90 - ↑↑d) ↑↑y)
```

- `A284024Work.frame64_initial` · line 970 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.frame64_initial : A284024Work.FrameEq 90 64 64
```

- `A284024Work.frame64_periodic` · line 983 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.frame64_periodic (t : ℕ) (ht : 90 ≤ t) (d j : ℤ) (hd : d + ↑j.natAbs ≤ 64) :
  OMA.S_oeis_a284024.cell 782 (t + 64) (↑(t + 64) - d) j = OMA.S_oeis_a284024.cell 782 t (↑t - d) j
```

- `A284024Work.sheared_translation64` · line 989 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.sheared_translation64 (k x y : ℕ) (hdepth : 2 * k + 2 * y ≤ 64) (ht : 90 ≤ 2 * k + x + y) :
  OMA.S_oeis_a284024.cell 782 (2 * k + x + y + 64) ↑(x + 64) ↑y = OMA.S_oeis_a284024.cell 782 (2 * k + x + y) ↑x ↑y
```

- `A284024Work.bool_map_cube` · line 995 · verified · axioms `propext`

```lean
A284024Work.bool_map_cube (f : Bool → Bool) (b : Bool) : f (f (f b)) = f b
```

- `A284024Work.drive_add` · line 1002 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.drive_add (f : ℕ → Bool → Bool) (t m n : ℕ) (b : Bool) :
  A284024Work.drive f t (m + n) b = A284024Work.drive f (t + m) n (A284024Work.drive f t m b)
```

- `A284024Work.drive_periodic` · line 1012 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.drive_periodic (f : ℕ → Bool → Bool) (T P : ℕ) (hf : ∀ (t : ℕ), T ≤ t → f (t + P) = f t) (t n : ℕ)
  (ht : T ≤ t) (b : Bool) : A284024Work.drive f (t + P) n b = A284024Work.drive f t n b
```

- `A284024Work.drive_sequence` · line 1021 · verified · axioms `propext`

```lean
A284024Work.drive_sequence (f : ℕ → Bool → Bool) (x : ℕ → Bool) (hx : ∀ (t : ℕ), x (t + 1) = f t (x t)) (t n : ℕ) :
  A284024Work.drive f t n (x t) = x (t + n)
```

- `A284024Work.driven_eventual_period` · line 1027 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.driven_eventual_period (f : ℕ → Bool → Bool) (x : ℕ → Bool) (hx : ∀ (t : ℕ), x (t + 1) = f t (x t))
  (T P : ℕ) (hf : ∀ (t : ℕ), T ≤ t → f (t + P) = f t) (n : ℕ) (hn : T + P ≤ n) : x (n + 2 * P) = x n
```

- `A284024Work.front_step` · line 1051 · verified · axioms `propext`

```lean
A284024Work.front_step (t : ℕ) (d j : ℤ) :
  A284024Work.front (t + 1) d j =
    A284024Work.update (A284024Work.front t (d - 1) j) (A284024Work.front t (d - 2) j) (A284024Work.front t d j)
      (A284024Work.front t (d - 1) (j + 1)) (A284024Work.front t (d - 1) (j - 1))
```

- `A284024Work.front_negative` · line 1058 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.front_negative (t : ℕ) (d j : ℤ) (hd : d < 0) : A284024Work.front t d j = false
```

- `A284024Work.front_zero_step` · line 1061 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.front_zero_step (t : ℕ) (j : ℤ) : A284024Work.front (t + 1) 0 j = A284024Work.front t 0 j
```

- `A284024Work.front_dyadic_period` · line 1068 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.front_dyadic_period (d t : ℕ) (ht : 2 ^ d - 1 ≤ t) (r j : ℤ) (hr : r ≤ ↑d) :
  A284024Work.front (t + 2 ^ d) r j = A284024Work.front t r j
```

- `A284024Work.frame_dyadic_period` · line 1104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.frame_dyadic_period (L t : ℕ) (ht : 2 ^ L - 1 ≤ t) : A284024Work.FrameEq t (2 ^ L) L
```

- `A284024Work.cell_packed_100_all` · line 1109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.cell_packed_100_all (x y : ℕ) :
  OMA.S_oeis_a284024.cell 782 100 ↑x ↑y = (A284024Work.packedRow 100 y).testBit x
```

- `A284024Work.cell_sorted_abs` · line 1117 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_sorted_abs (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t ↑(max i.natAbs j.natAbs) ↑(min i.natAbs j.natAbs)
```

- `A284024Work.rawPerturbation_agrees_outside` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.rawPerturbation_agrees_outside (i j : ℤ) (h : 20 < max i.natAbs j.natAbs) :
  A284024Work.rawPerturbation i j = OMA.S_oeis_a284024.cell 782 100 i j
```

- `A284024Work.perturbation_agrees_right` · line 1136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_agrees_right (i j : ℤ) (hi : 22 ≤ i) :
  A284024Work.perturbation i j = OMA.S_oeis_a284024.cell 782 100 i j
```

- `A284024Work.evolve_halfplane_agreement` · line 1149 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.evolve_halfplane_agreement (f g : ℤ → ℤ → Bool) (B : ℤ) (h : ∀ (i j : ℤ), B ≤ i → f i j = g i j) (t : ℕ)
  (i j : ℤ) (hi : B + ↑t ≤ i) : A284024Work.evolve f t i j = A284024Work.evolve g t i j
```

- `A284024Work.perturbation_preserves_fringe` · line 1159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_preserves_fringe (t : ℕ) (d j : ℤ) (hd : d ≤ 78) :
  A284024Work.evolve A284024Work.perturbation t (↑(100 + t) - d) j =
    OMA.S_oeis_a284024.cell 782 (100 + t) (↑(100 + t) - d) j
```

- `A284024Work.finite_countermodel_same_fringe` · line 1165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.finite_countermodel_same_fringe :
  ∃ f,
    (∀ (i j : ℤ), 103 < max i.natAbs j.natAbs → f i j = false) ∧
      (∀ (i j : ℤ), i.natAbs + j.natAbs < 20 → f i j = OMA.S_oeis_a284024.cell 782 100 i j) ∧
        (∀ (t : ℕ) (d j : ℤ),
            d ≤ 78 →
              A284024Work.evolve f t (↑(100 + t) - d) j = OMA.S_oeis_a284024.cell 782 (100 + t) (↑(100 + t) - d) j) ∧
          A284024Work.evolve f 67 2 1 ≠ A284024Work.evolve (OMA.S_oeis_a284024.cell 782 100) 67 2 1
```

- `A284024Work.rawPerturbation_agrees_near_diagonal` · line 1178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.rawPerturbation_agrees_near_diagonal (i j : ℤ) (h₁ : i.natAbs ≤ j.natAbs + 8)
  (h₂ : j.natAbs ≤ i.natAbs + 8) : A284024Work.rawPerturbation i j = OMA.S_oeis_a284024.cell 782 100 i j
```

- `A284024Work.perturbation_agrees_diagonal` · line 1190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_agrees_diagonal (i : ℤ) : A284024Work.perturbation i i = OMA.S_oeis_a284024.cell 782 100 i i
```

### [`salvage-before-diagonal.lean`](lean/salvage-before-diagonal.lean)

**verified.**

- `A284024Work.update_eq` · line 36 · verified · axioms `propext`

```lean
A284024Work.update_eq (c e w n s : Bool) :
  A284024Work.update c e w n s =
    (decide (e.toNat + w.toNat + n.toNat + s.toNat = 1) || decide (e.toNat + w.toNat + n.toNat + s.toNat = 4) ||
      c && decide (e.toNat + w.toNat + n.toNat + s.toNat = 0))
```

- `A284024Work.update_idempotent` · line 43 · verified · axioms `propext`

```lean
A284024Work.update_idempotent (c e w n s : Bool) :
  A284024Work.update (A284024Work.update c e w n s) e w n s = A284024Work.update c e w n s
```

- `A284024Work.update_isolated` · line 47 · verified · axioms `propext`

```lean
A284024Work.update_isolated (c : Bool) : A284024Work.update c false false false false = c
```

- `A284024Work.cell_step` · line 50 · verified · axioms `propext`

```lean
A284024Work.cell_step (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j =
    A284024Work.update (OMA.S_oeis_a284024.cell 782 t i j) (OMA.S_oeis_a284024.cell 782 t (i + 1) j)
      (OMA.S_oeis_a284024.cell 782 t (i - 1) j) (OMA.S_oeis_a284024.cell 782 t i (j + 1))
      (OMA.S_oeis_a284024.cell 782 t i (j - 1))
```

- `A284024Work.paired` · line 55 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.paired (t : ℕ) (i j : ℤ) (h : (↑t - i - j) % 2 = 0) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.inactive_on_count` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_on_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hon : OMA.S_oeis_a284024.cell 782 t i j = true) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 1 ∨ s = 4
```

- `A284024Work.inactive_off_count` · line 86 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_off_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hoff : OMA.S_oeis_a284024.cell 782 t i j = false) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 2 ∨ s = 3
```

- `A284024Work.coordinate_cases` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.coordinate_cases (i : ℤ) :
  i = 0 ∨ i = 1 ∨ i = -1 ∨ i % 2 = 0 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0 ∨ i % 2 = 1 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0
```

- `A284024Work.stalled_fixed` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_fixed (i j : ℤ) :
  A284024Work.update (A284024Work.stalled i j) (A284024Work.stalled (i + 1) j) (A284024Work.stalled (i - 1) j)
      (A284024Work.stalled i (j + 1)) (A284024Work.stalled i (j - 1)) =
    A284024Work.stalled i j
```

- `A284024Work.stalled_axis` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_axis (i : ℤ) : A284024Work.stalled i 0 = decide (i = 0)
```

- `A284024Work.stalled_support` · line 121 · verified · axioms none

```lean
A284024Work.stalled_support : A284024Work.stalled 2 1 = false
```

- `A284024Work.stalled_diagonal` · line 123 · verified · axioms none

```lean
A284024Work.stalled_diagonal : A284024Work.stalled 1 1 = true
```

- `A284024Work.stalled_swap` · line 125 · verified · axioms `propext`

```lean
A284024Work.stalled_swap (i j : ℤ) : A284024Work.stalled j i = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_i` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_i (i j : ℤ) : A284024Work.stalled (-i) j = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_j` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_j (i j : ℤ) : A284024Work.stalled i (-j) = A284024Work.stalled i j
```

- `A284024Work.stalled_evolve` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_evolve (t : ℕ) (i j : ℤ) : A284024Work.evolve A284024Work.stalled t i j = A284024Work.stalled i j
```

- `A284024Work.stationary_clock_countermodel` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stationary_clock_countermodel :
  (∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 0 0 = true) ∧
    (∀ (t : ℕ) (i : ℤ), i ≠ 0 → A284024Work.evolve A284024Work.stalled t i 0 = false) ∧
      ∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 2 1 = false
```

- `A284024Work.normalize_fixed` · line 164 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.normalize_fixed (f : ℤ → ℤ → Bool) (p i j : ℤ) (hp : (p - i - j) % 2 = 0) :
  A284024Work.fieldUpdate (A284024Work.normalize f p) i j = A284024Work.normalize f p i j
```

- `A284024Work.paired_of_fixed` · line 174 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.paired_of_fixed (f : ℤ → ℤ → Bool) (p : ℤ)
  (hf : ∀ (i j : ℤ), (p - i - j) % 2 = 0 → A284024Work.fieldUpdate f i j = f i j) (t : ℕ) (i j : ℤ)
  (hp : (p + ↑t - i - j) % 2 = 0) : A284024Work.evolve f (t + 1) i j = A284024Work.evolve f t i j
```

- `A284024Work.normalize_paired` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_paired (f : ℤ → ℤ → Bool) (p : ℤ) (t : ℕ) (i j : ℤ) (hp : (p + ↑t - i - j) % 2 = 0) :
  A284024Work.evolve (A284024Work.normalize f p) (t + 1) i j = A284024Work.evolve (A284024Work.normalize f p) t i j
```

- `A284024Work.negLeft` · line 198 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negLeft (i : ℤ) : -i + 1 = -(i - 1)
```

- `A284024Work.negRight` · line 200 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negRight (i : ℤ) : -i - 1 = -(i + 1)
```

- `A284024Work.cell_neg_i` · line 203 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_i (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t (-i) j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_neg_j` · line 213 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_j (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t i (-j) = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_swap` · line 223 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_swap (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t j i = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_natAbs` · line 233 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_natAbs (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t ↑i.natAbs ↑j.natAbs
```

- `A284024Work.rowUpdate_bit` · line 250 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.rowUpdate_bit (c e w n s x : ℕ) :
  (A284024Work.rowUpdate c e w n s).testBit x =
    A284024Work.update (c.testBit x) (e.testBit x) (w.testBit x) (n.testBit x) (s.testBit x)
```

- `A284024Work.one_bit` · line 259 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.one_bit (x : ℕ) : Nat.testBit 1 x = decide (x = 0)
```

- `A284024Work.westRow_bit` · line 266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.westRow_bit (c x : ℕ) : (A284024Work.westRow c).testBit x = c.testBit (A284024Work.reflectedPred x)
```

- `A284024Work.packedStep_bit` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.packedStep_bit (t x y : ℕ) :
  (A284024Work.packedStep t y).testBit x =
    A284024Work.update ((A284024Work.packedRow t y).testBit x) ((A284024Work.packedRow t y).testBit (x + 1))
      ((A284024Work.packedRow t y).testBit (A284024Work.reflectedPred x)) ((A284024Work.packedRow t (y + 1)).testBit x)
      ((A284024Work.packedRow t (A284024Work.reflectedPred y)).testBit x)
```

- `A284024Work.packed_certificate` · line 390 · verified · axioms `propext`

```lean
A284024Work.packed_certificate (t : Fin 100) (y : Fin (202 - ↑t)) :
  A284024Work.packedStep ↑t ↑y = A284024Work.packedRow (↑t + 1) ↑y
```

- `A284024Work.packed_step_ok` · line 394 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.packed_step_ok (t y : ℕ) (ht : t < 100) (hy : t + y < 202) :
  A284024Work.packedStep t y = A284024Work.packedRow (t + 1) y
```

- `A284024Work.natAbs_pred` · line 398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.natAbs_pred (x : ℕ) : (↑x - 1).natAbs = A284024Work.reflectedPred x
```

- `A284024Work.initial_row` · line 401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.initial_row (y : ℕ) : A284024Work.packedRow 0 y = if y = 0 then 1 else 0
```

- `A284024Work.cell_packed` · line 404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.cell_packed (t : ℕ) (ht : t ≤ 100) (i j : ℤ) (hj : t + j.natAbs ≤ 202) :
  OMA.S_oeis_a284024.cell 782 t i j = (A284024Work.packedRow t j.natAbs).testBit i.natAbs
```

- `A284024Work.update_swap_ew` · line 427 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.update_swap_ew (c e w n s : Bool) : A284024Work.update c e w n s = A284024Work.update c w e n s
```

- `A284024Work.update_swap_ns` · line 432 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.update_swap_ns (c e w n s : Bool) : A284024Work.update c e w n s = A284024Work.update c e w s n
```

- `A284024Work.abs_neighbors` · line 440 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.abs_neighbors (i : ℤ) :
  (i + 1).natAbs = i.natAbs + 1 ∧ (i - 1).natAbs = A284024Work.reflectedPred i.natAbs ∨
    (i - 1).natAbs = i.natAbs + 1 ∧ (i + 1).natAbs = A284024Work.reflectedPred i.natAbs
```

- `A284024Work.rowStep_at_integer` · line 446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.rowStep_at_integer (r : ℕ → ℕ) (i j : ℤ) :
  A284024Work.update ((r j.natAbs).testBit i.natAbs) ((r j.natAbs).testBit (i + 1).natAbs)
      ((r j.natAbs).testBit (i - 1).natAbs) ((r (j + 1).natAbs).testBit i.natAbs)
      ((r (j - 1).natAbs).testBit i.natAbs) =
    (A284024Work.rowStep r j.natAbs).testBit i.natAbs
```

- `A284024Work.finite_row_certificate_correct` · line 456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.finite_row_certificate_correct (f : ℤ → ℤ → Bool) (r : ℕ → ℕ → ℕ) (N B : ℕ)
  (hzero : ∀ (i j : ℤ), i.natAbs ≤ B → j.natAbs ≤ B → f i j = (r 0 j.natAbs).testBit i.natAbs)
  (hstep : ∀ t < N, ∀ (y : ℕ), t + y < B → A284024Work.rowStep (r t) y = r (t + 1) y) (t : ℕ) (ht : t ≤ N) (i j : ℤ)
  (hi : t + i.natAbs ≤ B) (hj : t + j.natAbs ≤ B) : A284024Work.evolve f t i j = (r t j.natAbs).testBit i.natAbs
```

- `A284024Work.fieldUpdate_neg_i` · line 474 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.fieldUpdate_neg_i (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f (-i) j = f i j) (i j : ℤ) :
  A284024Work.fieldUpdate f (-i) j = A284024Work.fieldUpdate f i j
```

- `A284024Work.fieldUpdate_neg_j` · line 481 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.fieldUpdate_neg_j (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f i (-j) = f i j) (i j : ℤ) :
  A284024Work.fieldUpdate f i (-j) = A284024Work.fieldUpdate f i j
```

- `A284024Work.fieldUpdate_swap` · line 488 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.fieldUpdate_swap (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f j i = f i j) (i j : ℤ) :
  A284024Work.fieldUpdate f j i = A284024Work.fieldUpdate f i j
```

- `A284024Work.normalize_neg_i` · line 497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_neg_i (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f (-i) j = f i j) (p i j : ℤ) :
  A284024Work.normalize f p (-i) j = A284024Work.normalize f p i j
```

- `A284024Work.normalize_neg_j` · line 504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_neg_j (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f i (-j) = f i j) (p i j : ℤ) :
  A284024Work.normalize f p i (-j) = A284024Work.normalize f p i j
```

- `A284024Work.normalize_swap` · line 511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_swap (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f j i = f i j) (p i j : ℤ) :
  A284024Work.normalize f p j i = A284024Work.normalize f p i j
```

- `A284024Work.field_natAbs` · line 518 · verified · axioms none

```lean
A284024Work.field_natAbs (f : ℤ → ℤ → Bool) (hi : ∀ (i j : ℤ), f (-i) j = f i j) (hj : ∀ (i j : ℤ), f i (-j) = f i j)
  (i j : ℤ) : f i j = f ↑i.natAbs ↑j.natAbs
```

- `A284024Work.rawPerturbation_neg_i` · line 541 · verified · axioms `propext`

```lean
A284024Work.rawPerturbation_neg_i (i j : ℤ) : A284024Work.rawPerturbation (-i) j = A284024Work.rawPerturbation i j
```

- `A284024Work.rawPerturbation_neg_j` · line 544 · verified · axioms `propext`

```lean
A284024Work.rawPerturbation_neg_j (i j : ℤ) : A284024Work.rawPerturbation i (-j) = A284024Work.rawPerturbation i j
```

- `A284024Work.rawPerturbation_swap` · line 547 · verified · axioms `propext`

```lean
A284024Work.rawPerturbation_swap (i j : ℤ) : A284024Work.rawPerturbation j i = A284024Work.rawPerturbation i j
```

- `A284024Work.perturbation_neg_i` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_neg_i (i j : ℤ) : A284024Work.perturbation (-i) j = A284024Work.perturbation i j
```

- `A284024Work.perturbation_neg_j` · line 553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_neg_j (i j : ℤ) : A284024Work.perturbation i (-j) = A284024Work.perturbation i j
```

- `A284024Work.perturbation_swap` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_swap (i j : ℤ) : A284024Work.perturbation j i = A284024Work.perturbation i j
```

- `A284024Work.perturbation_natAbs` · line 559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_natAbs (i j : ℤ) : A284024Work.perturbation i j = A284024Work.perturbation ↑i.natAbs ↑j.natAbs
```

- `A284024Work.perturb_initial_certificate` · line 637 · verified · axioms `propext`

```lean
A284024Work.perturb_initial_certificate (x y : Fin 71) :
  A284024Work.perturbation ↑↑x ↑↑y = (A284024Work.perturbRow 0 ↑y).testBit ↑x
```

- `A284024Work.perturb_step_certificate` · line 643 · verified · axioms `propext`

```lean
A284024Work.perturb_step_certificate (t : Fin 67) (y : Fin (70 - ↑t)) :
  A284024Work.rowStep (A284024Work.perturbRow ↑t) ↑y = A284024Work.perturbRow (↑t + 1) ↑y
```

- `A284024Work.perturb_initial` · line 647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturb_initial (i j : ℤ) (hi : i.natAbs ≤ 70) (hj : j.natAbs ≤ 70) :
  A284024Work.perturbation i j = (A284024Work.perturbRow 0 j.natAbs).testBit i.natAbs
```

- `A284024Work.perturb_step` · line 652 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.perturb_step (t : ℕ) (ht : t < 67) (y : ℕ) (hy : t + y < 70) :
  A284024Work.rowStep (A284024Work.perturbRow t) y = A284024Work.perturbRow (t + 1) y
```

- `A284024Work.perturbation_loses_support` · line 656 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_loses_support : A284024Work.evolve A284024Work.perturbation 67 2 1 = false
```

- `A284024Work.perturbation_close_certificate` · line 663 · verified · axioms `propext`

```lean
A284024Work.perturbation_close_certificate (x y : Fin 20) :
  ↑x + ↑y < 20 → (A284024Work.perturbRow 0 ↑y).testBit ↑x = (A284024Work.packedRow 100 ↑y).testBit ↑x
```

- `A284024Work.perturbation_agrees_near_origin` · line 667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_agrees_near_origin (i j : ℤ) (h : i.natAbs + j.natAbs < 20) :
  A284024Work.perturbation i j = OMA.S_oeis_a284024.cell 782 100 i j
```

- `A284024Work.perturbation_remains_paired` · line 672 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_remains_paired (t : ℕ) (i j : ℤ) (h : (↑t - i - j) % 2 = 0) :
  A284024Work.evolve A284024Work.perturbation (t + 1) i j = A284024Work.evolve A284024Work.perturbation t i j
```

- `A284024Work.a_eq_packed` · line 680 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.a_eq_packed (n : ℕ) (hn : n ≤ 100) : OMA.S_oeis_a284024.a n = A284024Work.packedA n
```

- `A284024Work.packed_recurrence_prefix` · line 691 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.packed_recurrence_prefix (n : Fin 101) :
  33 ≤ ↑n →
    A284024Work.packedA ↑n =
      A284024Work.packedA (↑n - 1) - A284024Work.packedA (↑n - 2) + A284024Work.packedA (↑n - 3) +
              100000000 * A284024Work.packedA (↑n - 8) -
            100000000 * A284024Work.packedA (↑n - 9) +
          100000000 * A284024Work.packedA (↑n - 10) -
        100000000 * A284024Work.packedA (↑n - 11)
```

- `A284024Work.recurrence_prefix` · line 697 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.recurrence_prefix (n : ℕ) (hn : 33 ≤ n) (hN : n ≤ 100) :
  OMA.S_oeis_a284024.a n =
    OMA.S_oeis_a284024.a (n - 1) - OMA.S_oeis_a284024.a (n - 2) + OMA.S_oeis_a284024.a (n - 3) +
            100000000 * OMA.S_oeis_a284024.a (n - 8) -
          100000000 * OMA.S_oeis_a284024.a (n - 9) +
        100000000 * OMA.S_oeis_a284024.a (n - 10) -
      100000000 * OMA.S_oeis_a284024.a (n - 11)
```

- `A284024Work.packed_support_prefix` · line 708 · verified · axioms `propext`

```lean
A284024Work.packed_support_prefix (t : Fin 101) : 21 ≤ ↑t → (A284024Work.packedRow (↑t) 1).testBit 2 = true
```

- `A284024Work.support_prefix` · line 711 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.support_prefix (t : ℕ) (ht : 21 ≤ t) (hN : t ≤ 100) : OMA.S_oeis_a284024.cell 782 t 2 1 = true
```

- `A284024Work.line_trial` · line 725 · verified · axioms `propext`

```lean
A284024Work.line_trial : (A284024Work.lineState 65 2112 30).testBit (2112 + 2 + 65) = true
```

- `A284024Work.line_trial_100` · line 730 · verified · axioms `propext`

```lean
A284024Work.line_trial_100 : (A284024Work.lineState 205 21012 100).testBit (21012 + 2 + 205) = true
```

- `A284024Work.embedZ_nonneg` · line 735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_nonneg (N S : ℕ) (i j : ℤ) (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) : 0 ≤ A284024Work.embedZ N S i j
```

- `A284024Work.embedZ_interior` · line 743 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_interior (N S : ℕ) (i j : ℤ) (hi : i.natAbs < N) (hj : j.natAbs < N) :
  ↑S + 1 ≤ A284024Work.embedZ N S i j
```

- `A284024Work.embedZ_initial` · line 751 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_initial (N S : ℕ) (hS : N < S) (i j : ℤ) (hi : i.natAbs ≤ N) :
  A284024Work.embedZ N S i j = ↑N * (↑S + 1) ↔ i = 0 ∧ j = 0
```

- `A284024Work.embed_steps` · line 772 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embed_steps (N S : ℕ) (i j : ℤ) (hi : i.natAbs < N) (hj : j.natAbs < N) :
  A284024Work.embed N S (i + 1) j = A284024Work.embed N S i j + 1 ∧
    A284024Work.embed N S (i - 1) j = A284024Work.embed N S i j - 1 ∧
      A284024Work.embed N S i (j + 1) = A284024Work.embed N S i j + S ∧
        A284024Work.embed N S i (j - 1) = A284024Work.embed N S i j - S ∧
          S ≤ A284024Work.embed N S i j ∧ 1 ≤ A284024Work.embed N S i j
```

- `A284024Work.lineStep_bit` · line 788 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.lineStep_bit (S v k : ℕ) (hS : S ≤ k) (h1 : 1 ≤ k) :
  (A284024Work.lineStep S v).testBit k =
    A284024Work.update (v.testBit k) (v.testBit (k + 1)) (v.testBit (k - 1)) (v.testBit (k + S)) (v.testBit (k - S))
```

- `A284024Work.line_initial` · line 793 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.line_initial (N S : ℕ) (hS : N < S) (i j : ℤ) (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) :
  OMA.S_oeis_a284024.cell 782 0 i j = (A284024Work.lineState S (N * (S + 1)) 0).testBit (A284024Work.embed N S i j)
```

- `A284024Work.cell_line` · line 805 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.cell_line (N S : ℕ) (hS : N < S) (t : ℕ) (i j : ℤ) (hi : t + i.natAbs ≤ N) (hj : t + j.natAbs ≤ N) :
  OMA.S_oeis_a284024.cell 782 t i j = (A284024Work.lineState S (N * (S + 1)) t).testBit (A284024Work.embed N S i j)
```

- `A284024Work.line_trial_500` · line 819 · verified · axioms `propext`

```lean
A284024Work.line_trial_500 : (A284024Work.lineState 503 253008 500).testBit 253513 = true
```

- `A284024Work.support_at_500` · line 822 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.support_at_500 : OMA.S_oeis_a284024.cell 782 500 2 1 = true
```

- `A284024Work.a_eq_line` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.a_eq_line (N S n : ℕ) (hS : N < S) (hN : 2 * n ≤ N) : OMA.S_oeis_a284024.a n = A284024Work.lineA N S n
```

- `A284024Work.list_getD_le_fold_max` · line 847 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.list_getD_le_fold_max (l : List ℕ) (n : ℕ) : l.getD n 0 ≤ List.foldr max 0 l
```

- `A284024Work.packed_row_100_bound` · line 858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.packed_row_100_bound (y : ℕ) : A284024Work.packedRow 100 y < 2 ^ 103
```

- `A284024Work.rawPerturbation_finite` · line 862 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.rawPerturbation_finite (i j : ℤ) (h : 102 < max i.natAbs j.natAbs) : A284024Work.rawPerturbation i j = false
```

- `A284024Work.perturbation_finite` · line 874 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_finite (i j : ℤ) (h : 103 < max i.natAbs j.natAbs) : A284024Work.perturbation i j = false
```

- `A284024Work.finite_phase_consistent_countermodel` · line 887 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.finite_phase_consistent_countermodel :
  ∃ f,
    (∀ (i j : ℤ), 103 < max i.natAbs j.natAbs → f i j = false) ∧
      (∀ (i j : ℤ), f (-i) j = f i j) ∧
        (∀ (i j : ℤ), f i (-j) = f i j) ∧
          (∀ (i j : ℤ), f j i = f i j) ∧
            (∀ (i j : ℤ), i.natAbs + j.natAbs < 20 → f i j = OMA.S_oeis_a284024.cell 782 100 i j) ∧
              (∀ (t : ℕ) (i j : ℤ),
                  (↑t - i - j) % 2 = 0 → A284024Work.evolve f (t + 1) i j = A284024Work.evolve f t i j) ∧
                A284024Work.evolve f 67 2 1 = false
```

- `A284024Work.evolve_cell` · line 899 · verified · axioms `propext`

```lean
A284024Work.evolve_cell (u t : ℕ) (i j : ℤ) :
  A284024Work.evolve (OMA.S_oeis_a284024.cell 782 u) t i j = OMA.S_oeis_a284024.cell 782 (u + t) i j
```

- `A284024Work.actual_support_167` · line 908 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.actual_support_167 : OMA.S_oeis_a284024.cell 782 167 2 1 = true
```

- `A284024Work.perturbation_changes_future_support` · line 912 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_changes_future_support :
  A284024Work.evolve A284024Work.perturbation 67 2 1 = false ∧
    A284024Work.evolve (OMA.S_oeis_a284024.cell 782 100) 67 2 1 = true
```

- `A284024Work.translation16_counterexample` · line 918 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.translation16_counterexample :
  OMA.S_oeis_a284024.cell 782 34 13 1 = true ∧ OMA.S_oeis_a284024.cell 782 50 29 1 = false
```

- `A284024Work.translation32_counterexample` · line 923 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.translation32_counterexample :
  OMA.S_oeis_a284024.cell 782 54 24 2 = false ∧ OMA.S_oeis_a284024.cell 782 86 56 2 = true
```

- `A284024Work.east_outside` · line 930 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.east_outside (t : ℕ) (i j : ℤ) (h : ↑t < i) : OMA.S_oeis_a284024.cell 782 t i j = false
```

- `A284024Work.frame_advance` · line 941 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.frame_advance (T P L : ℕ) (h : A284024Work.FrameEq T P L) : A284024Work.FrameEq (T + 1) P L
```

- `A284024Work.frame_forever` · line 951 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.frame_forever (T P L : ℕ) (h : A284024Work.FrameEq T P L) (k : ℕ) : A284024Work.FrameEq (T + k) P L
```

- `A284024Work.cell_abs_j` · line 956 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_abs_j (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t i ↑j.natAbs
```

- `A284024Work.frame64_certificate` · line 965 · verified · axioms `propext`

```lean
A284024Work.frame64_certificate (d y : Fin 65) :
  ↑d + ↑y ≤ 64 →
    (A284024Work.lineState 309 (308 * 310) 154).testBit (A284024Work.embed 308 309 (154 - ↑↑d) ↑↑y) =
      (A284024Work.lineState 309 (308 * 310) 90).testBit (A284024Work.embed 308 309 (90 - ↑↑d) ↑↑y)
```

- `A284024Work.frame64_initial` · line 970 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.frame64_initial : A284024Work.FrameEq 90 64 64
```

- `A284024Work.frame64_periodic` · line 983 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.frame64_periodic (t : ℕ) (ht : 90 ≤ t) (d j : ℤ) (hd : d + ↑j.natAbs ≤ 64) :
  OMA.S_oeis_a284024.cell 782 (t + 64) (↑(t + 64) - d) j = OMA.S_oeis_a284024.cell 782 t (↑t - d) j
```

- `A284024Work.sheared_translation64` · line 989 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.sheared_translation64 (k x y : ℕ) (hdepth : 2 * k + 2 * y ≤ 64) (ht : 90 ≤ 2 * k + x + y) :
  OMA.S_oeis_a284024.cell 782 (2 * k + x + y + 64) ↑(x + 64) ↑y = OMA.S_oeis_a284024.cell 782 (2 * k + x + y) ↑x ↑y
```

- `A284024Work.bool_map_cube` · line 995 · verified · axioms `propext`

```lean
A284024Work.bool_map_cube (f : Bool → Bool) (b : Bool) : f (f (f b)) = f b
```

- `A284024Work.drive_add` · line 1002 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.drive_add (f : ℕ → Bool → Bool) (t m n : ℕ) (b : Bool) :
  A284024Work.drive f t (m + n) b = A284024Work.drive f (t + m) n (A284024Work.drive f t m b)
```

- `A284024Work.drive_periodic` · line 1012 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.drive_periodic (f : ℕ → Bool → Bool) (T P : ℕ) (hf : ∀ (t : ℕ), T ≤ t → f (t + P) = f t) (t n : ℕ)
  (ht : T ≤ t) (b : Bool) : A284024Work.drive f (t + P) n b = A284024Work.drive f t n b
```

- `A284024Work.drive_sequence` · line 1021 · verified · axioms `propext`

```lean
A284024Work.drive_sequence (f : ℕ → Bool → Bool) (x : ℕ → Bool) (hx : ∀ (t : ℕ), x (t + 1) = f t (x t)) (t n : ℕ) :
  A284024Work.drive f t n (x t) = x (t + n)
```

- `A284024Work.driven_eventual_period` · line 1027 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.driven_eventual_period (f : ℕ → Bool → Bool) (x : ℕ → Bool) (hx : ∀ (t : ℕ), x (t + 1) = f t (x t))
  (T P : ℕ) (hf : ∀ (t : ℕ), T ≤ t → f (t + P) = f t) (n : ℕ) (hn : T + P ≤ n) : x (n + 2 * P) = x n
```

- `A284024Work.front_step` · line 1051 · verified · axioms `propext`

```lean
A284024Work.front_step (t : ℕ) (d j : ℤ) :
  A284024Work.front (t + 1) d j =
    A284024Work.update (A284024Work.front t (d - 1) j) (A284024Work.front t (d - 2) j) (A284024Work.front t d j)
      (A284024Work.front t (d - 1) (j + 1)) (A284024Work.front t (d - 1) (j - 1))
```

- `A284024Work.front_negative` · line 1058 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.front_negative (t : ℕ) (d j : ℤ) (hd : d < 0) : A284024Work.front t d j = false
```

- `A284024Work.front_zero_step` · line 1061 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.front_zero_step (t : ℕ) (j : ℤ) : A284024Work.front (t + 1) 0 j = A284024Work.front t 0 j
```

- `A284024Work.front_dyadic_period` · line 1068 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.front_dyadic_period (d t : ℕ) (ht : 2 ^ d - 1 ≤ t) (r j : ℤ) (hr : r ≤ ↑d) :
  A284024Work.front (t + 2 ^ d) r j = A284024Work.front t r j
```

- `A284024Work.frame_dyadic_period` · line 1104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.frame_dyadic_period (L t : ℕ) (ht : 2 ^ L - 1 ≤ t) : A284024Work.FrameEq t (2 ^ L) L
```

- `A284024Work.cell_packed_100_all` · line 1109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.cell_packed_100_all (x y : ℕ) :
  OMA.S_oeis_a284024.cell 782 100 ↑x ↑y = (A284024Work.packedRow 100 y).testBit x
```

- `A284024Work.cell_sorted_abs` · line 1117 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_sorted_abs (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t ↑(max i.natAbs j.natAbs) ↑(min i.natAbs j.natAbs)
```

- `A284024Work.rawPerturbation_agrees_outside` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.rawPerturbation_agrees_outside (i j : ℤ) (h : 20 < max i.natAbs j.natAbs) :
  A284024Work.rawPerturbation i j = OMA.S_oeis_a284024.cell 782 100 i j
```

- `A284024Work.perturbation_agrees_right` · line 1136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_agrees_right (i j : ℤ) (hi : 22 ≤ i) :
  A284024Work.perturbation i j = OMA.S_oeis_a284024.cell 782 100 i j
```

- `A284024Work.evolve_halfplane_agreement` · line 1149 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.evolve_halfplane_agreement (f g : ℤ → ℤ → Bool) (B : ℤ) (h : ∀ (i j : ℤ), B ≤ i → f i j = g i j) (t : ℕ)
  (i j : ℤ) (hi : B + ↑t ≤ i) : A284024Work.evolve f t i j = A284024Work.evolve g t i j
```

- `A284024Work.perturbation_preserves_fringe` · line 1159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_preserves_fringe (t : ℕ) (d j : ℤ) (hd : d ≤ 78) :
  A284024Work.evolve A284024Work.perturbation t (↑(100 + t) - d) j =
    OMA.S_oeis_a284024.cell 782 (100 + t) (↑(100 + t) - d) j
```

- `A284024Work.finite_countermodel_same_fringe` · line 1165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.finite_countermodel_same_fringe :
  ∃ f,
    (∀ (i j : ℤ), 103 < max i.natAbs j.natAbs → f i j = false) ∧
      (∀ (i j : ℤ), i.natAbs + j.natAbs < 20 → f i j = OMA.S_oeis_a284024.cell 782 100 i j) ∧
        (∀ (t : ℕ) (d j : ℤ),
            d ≤ 78 →
              A284024Work.evolve f t (↑(100 + t) - d) j = OMA.S_oeis_a284024.cell 782 (100 + t) (↑(100 + t) - d) j) ∧
          A284024Work.evolve f 67 2 1 ≠ A284024Work.evolve (OMA.S_oeis_a284024.cell 782 100) 67 2 1
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A284024Work.update_eq` · line 36 · verified · axioms `propext`

```lean
A284024Work.update_eq (c e w n s : Bool) :
  A284024Work.update c e w n s =
    (decide (e.toNat + w.toNat + n.toNat + s.toNat = 1) || decide (e.toNat + w.toNat + n.toNat + s.toNat = 4) ||
      c && decide (e.toNat + w.toNat + n.toNat + s.toNat = 0))
```

- `A284024Work.update_idempotent` · line 43 · verified · axioms `propext`

```lean
A284024Work.update_idempotent (c e w n s : Bool) :
  A284024Work.update (A284024Work.update c e w n s) e w n s = A284024Work.update c e w n s
```

- `A284024Work.update_isolated` · line 47 · verified · axioms `propext`

```lean
A284024Work.update_isolated (c : Bool) : A284024Work.update c false false false false = c
```

- `A284024Work.cell_step` · line 50 · verified · axioms `propext`

```lean
A284024Work.cell_step (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j =
    A284024Work.update (OMA.S_oeis_a284024.cell 782 t i j) (OMA.S_oeis_a284024.cell 782 t (i + 1) j)
      (OMA.S_oeis_a284024.cell 782 t (i - 1) j) (OMA.S_oeis_a284024.cell 782 t i (j + 1))
      (OMA.S_oeis_a284024.cell 782 t i (j - 1))
```

- `A284024Work.paired` · line 55 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.paired (t : ℕ) (i j : ℤ) (h : (↑t - i - j) % 2 = 0) :
  OMA.S_oeis_a284024.cell 782 (t + 1) i j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.inactive_on_count` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_on_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hon : OMA.S_oeis_a284024.cell 782 t i j = true) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 1 ∨ s = 4
```

- `A284024Work.inactive_off_count` · line 86 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.inactive_off_count (t : ℕ) (i j : ℤ) (hphase : (↑t - i - j) % 2 = 0)
  (hoff : OMA.S_oeis_a284024.cell 782 t i j = false) :
  have s :=
    (OMA.S_oeis_a284024.cell 782 t (i + 1) j).toNat + (OMA.S_oeis_a284024.cell 782 t (i - 1) j).toNat +
        (OMA.S_oeis_a284024.cell 782 t i (j + 1)).toNat +
      (OMA.S_oeis_a284024.cell 782 t i (j - 1)).toNat;
  s = 0 ∨ s = 2 ∨ s = 3
```

- `A284024Work.coordinate_cases` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.coordinate_cases (i : ℤ) :
  i = 0 ∨ i = 1 ∨ i = -1 ∨ i % 2 = 0 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0 ∨ i % 2 = 1 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0
```

- `A284024Work.stalled_fixed` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_fixed (i j : ℤ) :
  A284024Work.update (A284024Work.stalled i j) (A284024Work.stalled (i + 1) j) (A284024Work.stalled (i - 1) j)
      (A284024Work.stalled i (j + 1)) (A284024Work.stalled i (j - 1)) =
    A284024Work.stalled i j
```

- `A284024Work.stalled_axis` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_axis (i : ℤ) : A284024Work.stalled i 0 = decide (i = 0)
```

- `A284024Work.stalled_support` · line 121 · verified · axioms none

```lean
A284024Work.stalled_support : A284024Work.stalled 2 1 = false
```

- `A284024Work.stalled_diagonal` · line 123 · verified · axioms none

```lean
A284024Work.stalled_diagonal : A284024Work.stalled 1 1 = true
```

- `A284024Work.stalled_swap` · line 125 · verified · axioms `propext`

```lean
A284024Work.stalled_swap (i j : ℤ) : A284024Work.stalled j i = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_i` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_i (i j : ℤ) : A284024Work.stalled (-i) j = A284024Work.stalled i j
```

- `A284024Work.stalled_neg_j` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_neg_j (i j : ℤ) : A284024Work.stalled i (-j) = A284024Work.stalled i j
```

- `A284024Work.stalled_evolve` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stalled_evolve (t : ℕ) (i j : ℤ) : A284024Work.evolve A284024Work.stalled t i j = A284024Work.stalled i j
```

- `A284024Work.stationary_clock_countermodel` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.stationary_clock_countermodel :
  (∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 0 0 = true) ∧
    (∀ (t : ℕ) (i : ℤ), i ≠ 0 → A284024Work.evolve A284024Work.stalled t i 0 = false) ∧
      ∀ (t : ℕ), A284024Work.evolve A284024Work.stalled t 2 1 = false
```

- `A284024Work.normalize_fixed` · line 164 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.normalize_fixed (f : ℤ → ℤ → Bool) (p i j : ℤ) (hp : (p - i - j) % 2 = 0) :
  A284024Work.fieldUpdate (A284024Work.normalize f p) i j = A284024Work.normalize f p i j
```

- `A284024Work.paired_of_fixed` · line 174 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.paired_of_fixed (f : ℤ → ℤ → Bool) (p : ℤ)
  (hf : ∀ (i j : ℤ), (p - i - j) % 2 = 0 → A284024Work.fieldUpdate f i j = f i j) (t : ℕ) (i j : ℤ)
  (hp : (p + ↑t - i - j) % 2 = 0) : A284024Work.evolve f (t + 1) i j = A284024Work.evolve f t i j
```

- `A284024Work.normalize_paired` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_paired (f : ℤ → ℤ → Bool) (p : ℤ) (t : ℕ) (i j : ℤ) (hp : (p + ↑t - i - j) % 2 = 0) :
  A284024Work.evolve (A284024Work.normalize f p) (t + 1) i j = A284024Work.evolve (A284024Work.normalize f p) t i j
```

- `A284024Work.negLeft` · line 198 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negLeft (i : ℤ) : -i + 1 = -(i - 1)
```

- `A284024Work.negRight` · line 200 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.negRight (i : ℤ) : -i - 1 = -(i + 1)
```

- `A284024Work.cell_neg_i` · line 203 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_i (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t (-i) j = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_neg_j` · line 213 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_neg_j (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t i (-j) = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_swap` · line 223 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_swap (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t j i = OMA.S_oeis_a284024.cell 782 t i j
```

- `A284024Work.cell_natAbs` · line 233 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_natAbs (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t ↑i.natAbs ↑j.natAbs
```

- `A284024Work.rowUpdate_bit` · line 250 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.rowUpdate_bit (c e w n s x : ℕ) :
  (A284024Work.rowUpdate c e w n s).testBit x =
    A284024Work.update (c.testBit x) (e.testBit x) (w.testBit x) (n.testBit x) (s.testBit x)
```

- `A284024Work.one_bit` · line 259 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.one_bit (x : ℕ) : Nat.testBit 1 x = decide (x = 0)
```

- `A284024Work.westRow_bit` · line 266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.westRow_bit (c x : ℕ) : (A284024Work.westRow c).testBit x = c.testBit (A284024Work.reflectedPred x)
```

- `A284024Work.packedStep_bit` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.packedStep_bit (t x y : ℕ) :
  (A284024Work.packedStep t y).testBit x =
    A284024Work.update ((A284024Work.packedRow t y).testBit x) ((A284024Work.packedRow t y).testBit (x + 1))
      ((A284024Work.packedRow t y).testBit (A284024Work.reflectedPred x)) ((A284024Work.packedRow t (y + 1)).testBit x)
      ((A284024Work.packedRow t (A284024Work.reflectedPred y)).testBit x)
```

- `A284024Work.packed_certificate` · line 390 · verified · axioms `propext`

```lean
A284024Work.packed_certificate (t : Fin 100) (y : Fin (202 - ↑t)) :
  A284024Work.packedStep ↑t ↑y = A284024Work.packedRow (↑t + 1) ↑y
```

- `A284024Work.packed_step_ok` · line 394 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.packed_step_ok (t y : ℕ) (ht : t < 100) (hy : t + y < 202) :
  A284024Work.packedStep t y = A284024Work.packedRow (t + 1) y
```

- `A284024Work.natAbs_pred` · line 398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.natAbs_pred (x : ℕ) : (↑x - 1).natAbs = A284024Work.reflectedPred x
```

- `A284024Work.initial_row` · line 401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.initial_row (y : ℕ) : A284024Work.packedRow 0 y = if y = 0 then 1 else 0
```

- `A284024Work.cell_packed` · line 404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.cell_packed (t : ℕ) (ht : t ≤ 100) (i j : ℤ) (hj : t + j.natAbs ≤ 202) :
  OMA.S_oeis_a284024.cell 782 t i j = (A284024Work.packedRow t j.natAbs).testBit i.natAbs
```

- `A284024Work.update_swap_ew` · line 427 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.update_swap_ew (c e w n s : Bool) : A284024Work.update c e w n s = A284024Work.update c w e n s
```

- `A284024Work.update_swap_ns` · line 432 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.update_swap_ns (c e w n s : Bool) : A284024Work.update c e w n s = A284024Work.update c e w s n
```

- `A284024Work.abs_neighbors` · line 440 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.abs_neighbors (i : ℤ) :
  (i + 1).natAbs = i.natAbs + 1 ∧ (i - 1).natAbs = A284024Work.reflectedPred i.natAbs ∨
    (i - 1).natAbs = i.natAbs + 1 ∧ (i + 1).natAbs = A284024Work.reflectedPred i.natAbs
```

- `A284024Work.rowStep_at_integer` · line 446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.rowStep_at_integer (r : ℕ → ℕ) (i j : ℤ) :
  A284024Work.update ((r j.natAbs).testBit i.natAbs) ((r j.natAbs).testBit (i + 1).natAbs)
      ((r j.natAbs).testBit (i - 1).natAbs) ((r (j + 1).natAbs).testBit i.natAbs)
      ((r (j - 1).natAbs).testBit i.natAbs) =
    (A284024Work.rowStep r j.natAbs).testBit i.natAbs
```

- `A284024Work.finite_row_certificate_correct` · line 456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.finite_row_certificate_correct (f : ℤ → ℤ → Bool) (r : ℕ → ℕ → ℕ) (N B : ℕ)
  (hzero : ∀ (i j : ℤ), i.natAbs ≤ B → j.natAbs ≤ B → f i j = (r 0 j.natAbs).testBit i.natAbs)
  (hstep : ∀ t < N, ∀ (y : ℕ), t + y < B → A284024Work.rowStep (r t) y = r (t + 1) y) (t : ℕ) (ht : t ≤ N) (i j : ℤ)
  (hi : t + i.natAbs ≤ B) (hj : t + j.natAbs ≤ B) : A284024Work.evolve f t i j = (r t j.natAbs).testBit i.natAbs
```

- `A284024Work.fieldUpdate_neg_i` · line 474 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.fieldUpdate_neg_i (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f (-i) j = f i j) (i j : ℤ) :
  A284024Work.fieldUpdate f (-i) j = A284024Work.fieldUpdate f i j
```

- `A284024Work.fieldUpdate_neg_j` · line 481 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.fieldUpdate_neg_j (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f i (-j) = f i j) (i j : ℤ) :
  A284024Work.fieldUpdate f i (-j) = A284024Work.fieldUpdate f i j
```

- `A284024Work.fieldUpdate_swap` · line 488 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.fieldUpdate_swap (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f j i = f i j) (i j : ℤ) :
  A284024Work.fieldUpdate f j i = A284024Work.fieldUpdate f i j
```

- `A284024Work.normalize_neg_i` · line 497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_neg_i (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f (-i) j = f i j) (p i j : ℤ) :
  A284024Work.normalize f p (-i) j = A284024Work.normalize f p i j
```

- `A284024Work.normalize_neg_j` · line 504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_neg_j (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f i (-j) = f i j) (p i j : ℤ) :
  A284024Work.normalize f p i (-j) = A284024Work.normalize f p i j
```

- `A284024Work.normalize_swap` · line 511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.normalize_swap (f : ℤ → ℤ → Bool) (hf : ∀ (i j : ℤ), f j i = f i j) (p i j : ℤ) :
  A284024Work.normalize f p j i = A284024Work.normalize f p i j
```

- `A284024Work.field_natAbs` · line 518 · verified · axioms none

```lean
A284024Work.field_natAbs (f : ℤ → ℤ → Bool) (hi : ∀ (i j : ℤ), f (-i) j = f i j) (hj : ∀ (i j : ℤ), f i (-j) = f i j)
  (i j : ℤ) : f i j = f ↑i.natAbs ↑j.natAbs
```

- `A284024Work.rawPerturbation_neg_i` · line 541 · verified · axioms `propext`

```lean
A284024Work.rawPerturbation_neg_i (i j : ℤ) : A284024Work.rawPerturbation (-i) j = A284024Work.rawPerturbation i j
```

- `A284024Work.rawPerturbation_neg_j` · line 544 · verified · axioms `propext`

```lean
A284024Work.rawPerturbation_neg_j (i j : ℤ) : A284024Work.rawPerturbation i (-j) = A284024Work.rawPerturbation i j
```

- `A284024Work.rawPerturbation_swap` · line 547 · verified · axioms `propext`

```lean
A284024Work.rawPerturbation_swap (i j : ℤ) : A284024Work.rawPerturbation j i = A284024Work.rawPerturbation i j
```

- `A284024Work.perturbation_neg_i` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_neg_i (i j : ℤ) : A284024Work.perturbation (-i) j = A284024Work.perturbation i j
```

- `A284024Work.perturbation_neg_j` · line 553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_neg_j (i j : ℤ) : A284024Work.perturbation i (-j) = A284024Work.perturbation i j
```

- `A284024Work.perturbation_swap` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_swap (i j : ℤ) : A284024Work.perturbation j i = A284024Work.perturbation i j
```

- `A284024Work.perturbation_natAbs` · line 559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_natAbs (i j : ℤ) : A284024Work.perturbation i j = A284024Work.perturbation ↑i.natAbs ↑j.natAbs
```

- `A284024Work.perturb_initial_certificate` · line 637 · verified · axioms `propext`

```lean
A284024Work.perturb_initial_certificate (x y : Fin 71) :
  A284024Work.perturbation ↑↑x ↑↑y = (A284024Work.perturbRow 0 ↑y).testBit ↑x
```

- `A284024Work.perturb_step_certificate` · line 643 · verified · axioms `propext`

```lean
A284024Work.perturb_step_certificate (t : Fin 67) (y : Fin (70 - ↑t)) :
  A284024Work.rowStep (A284024Work.perturbRow ↑t) ↑y = A284024Work.perturbRow (↑t + 1) ↑y
```

- `A284024Work.perturb_initial` · line 647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturb_initial (i j : ℤ) (hi : i.natAbs ≤ 70) (hj : j.natAbs ≤ 70) :
  A284024Work.perturbation i j = (A284024Work.perturbRow 0 j.natAbs).testBit i.natAbs
```

- `A284024Work.perturb_step` · line 652 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.perturb_step (t : ℕ) (ht : t < 67) (y : ℕ) (hy : t + y < 70) :
  A284024Work.rowStep (A284024Work.perturbRow t) y = A284024Work.perturbRow (t + 1) y
```

- `A284024Work.perturbation_loses_support` · line 656 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_loses_support : A284024Work.evolve A284024Work.perturbation 67 2 1 = false
```

- `A284024Work.perturbation_close_certificate` · line 663 · verified · axioms `propext`

```lean
A284024Work.perturbation_close_certificate (x y : Fin 20) :
  ↑x + ↑y < 20 → (A284024Work.perturbRow 0 ↑y).testBit ↑x = (A284024Work.packedRow 100 ↑y).testBit ↑x
```

- `A284024Work.perturbation_agrees_near_origin` · line 667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_agrees_near_origin (i j : ℤ) (h : i.natAbs + j.natAbs < 20) :
  A284024Work.perturbation i j = OMA.S_oeis_a284024.cell 782 100 i j
```

- `A284024Work.perturbation_remains_paired` · line 672 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_remains_paired (t : ℕ) (i j : ℤ) (h : (↑t - i - j) % 2 = 0) :
  A284024Work.evolve A284024Work.perturbation (t + 1) i j = A284024Work.evolve A284024Work.perturbation t i j
```

- `A284024Work.a_eq_packed` · line 680 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.a_eq_packed (n : ℕ) (hn : n ≤ 100) : OMA.S_oeis_a284024.a n = A284024Work.packedA n
```

- `A284024Work.packed_recurrence_prefix` · line 691 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.packed_recurrence_prefix (n : Fin 101) :
  33 ≤ ↑n →
    A284024Work.packedA ↑n =
      A284024Work.packedA (↑n - 1) - A284024Work.packedA (↑n - 2) + A284024Work.packedA (↑n - 3) +
              100000000 * A284024Work.packedA (↑n - 8) -
            100000000 * A284024Work.packedA (↑n - 9) +
          100000000 * A284024Work.packedA (↑n - 10) -
        100000000 * A284024Work.packedA (↑n - 11)
```

- `A284024Work.recurrence_prefix` · line 697 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.recurrence_prefix (n : ℕ) (hn : 33 ≤ n) (hN : n ≤ 100) :
  OMA.S_oeis_a284024.a n =
    OMA.S_oeis_a284024.a (n - 1) - OMA.S_oeis_a284024.a (n - 2) + OMA.S_oeis_a284024.a (n - 3) +
            100000000 * OMA.S_oeis_a284024.a (n - 8) -
          100000000 * OMA.S_oeis_a284024.a (n - 9) +
        100000000 * OMA.S_oeis_a284024.a (n - 10) -
      100000000 * OMA.S_oeis_a284024.a (n - 11)
```

- `A284024Work.packed_support_prefix` · line 708 · verified · axioms `propext`

```lean
A284024Work.packed_support_prefix (t : Fin 101) : 21 ≤ ↑t → (A284024Work.packedRow (↑t) 1).testBit 2 = true
```

- `A284024Work.support_prefix` · line 711 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.support_prefix (t : ℕ) (ht : 21 ≤ t) (hN : t ≤ 100) : OMA.S_oeis_a284024.cell 782 t 2 1 = true
```

- `A284024Work.line_trial` · line 725 · verified · axioms `propext`

```lean
A284024Work.line_trial : (A284024Work.lineState 65 2112 30).testBit (2112 + 2 + 65) = true
```

- `A284024Work.line_trial_100` · line 730 · verified · axioms `propext`

```lean
A284024Work.line_trial_100 : (A284024Work.lineState 205 21012 100).testBit (21012 + 2 + 205) = true
```

- `A284024Work.embedZ_nonneg` · line 735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_nonneg (N S : ℕ) (i j : ℤ) (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) : 0 ≤ A284024Work.embedZ N S i j
```

- `A284024Work.embedZ_interior` · line 743 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_interior (N S : ℕ) (i j : ℤ) (hi : i.natAbs < N) (hj : j.natAbs < N) :
  ↑S + 1 ≤ A284024Work.embedZ N S i j
```

- `A284024Work.embedZ_initial` · line 751 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embedZ_initial (N S : ℕ) (hS : N < S) (i j : ℤ) (hi : i.natAbs ≤ N) :
  A284024Work.embedZ N S i j = ↑N * (↑S + 1) ↔ i = 0 ∧ j = 0
```

- `A284024Work.embed_steps` · line 772 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.embed_steps (N S : ℕ) (i j : ℤ) (hi : i.natAbs < N) (hj : j.natAbs < N) :
  A284024Work.embed N S (i + 1) j = A284024Work.embed N S i j + 1 ∧
    A284024Work.embed N S (i - 1) j = A284024Work.embed N S i j - 1 ∧
      A284024Work.embed N S i (j + 1) = A284024Work.embed N S i j + S ∧
        A284024Work.embed N S i (j - 1) = A284024Work.embed N S i j - S ∧
          S ≤ A284024Work.embed N S i j ∧ 1 ≤ A284024Work.embed N S i j
```

- `A284024Work.lineStep_bit` · line 788 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.lineStep_bit (S v k : ℕ) (hS : S ≤ k) (h1 : 1 ≤ k) :
  (A284024Work.lineStep S v).testBit k =
    A284024Work.update (v.testBit k) (v.testBit (k + 1)) (v.testBit (k - 1)) (v.testBit (k + S)) (v.testBit (k - S))
```

- `A284024Work.line_initial` · line 793 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.line_initial (N S : ℕ) (hS : N < S) (i j : ℤ) (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) :
  OMA.S_oeis_a284024.cell 782 0 i j = (A284024Work.lineState S (N * (S + 1)) 0).testBit (A284024Work.embed N S i j)
```

- `A284024Work.cell_line` · line 805 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.cell_line (N S : ℕ) (hS : N < S) (t : ℕ) (i j : ℤ) (hi : t + i.natAbs ≤ N) (hj : t + j.natAbs ≤ N) :
  OMA.S_oeis_a284024.cell 782 t i j = (A284024Work.lineState S (N * (S + 1)) t).testBit (A284024Work.embed N S i j)
```

- `A284024Work.line_trial_500` · line 819 · verified · axioms `propext`

```lean
A284024Work.line_trial_500 : (A284024Work.lineState 503 253008 500).testBit 253513 = true
```

- `A284024Work.support_at_500` · line 822 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.support_at_500 : OMA.S_oeis_a284024.cell 782 500 2 1 = true
```

- `A284024Work.a_eq_line` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.a_eq_line (N S n : ℕ) (hS : N < S) (hN : 2 * n ≤ N) : OMA.S_oeis_a284024.a n = A284024Work.lineA N S n
```

- `A284024Work.list_getD_le_fold_max` · line 847 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.list_getD_le_fold_max (l : List ℕ) (n : ℕ) : l.getD n 0 ≤ List.foldr max 0 l
```

- `A284024Work.packed_row_100_bound` · line 858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.packed_row_100_bound (y : ℕ) : A284024Work.packedRow 100 y < 2 ^ 103
```

- `A284024Work.rawPerturbation_finite` · line 862 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.rawPerturbation_finite (i j : ℤ) (h : 102 < max i.natAbs j.natAbs) : A284024Work.rawPerturbation i j = false
```

- `A284024Work.perturbation_finite` · line 874 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_finite (i j : ℤ) (h : 103 < max i.natAbs j.natAbs) : A284024Work.perturbation i j = false
```

- `A284024Work.finite_phase_consistent_countermodel` · line 887 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.finite_phase_consistent_countermodel :
  ∃ f,
    (∀ (i j : ℤ), 103 < max i.natAbs j.natAbs → f i j = false) ∧
      (∀ (i j : ℤ), f (-i) j = f i j) ∧
        (∀ (i j : ℤ), f i (-j) = f i j) ∧
          (∀ (i j : ℤ), f j i = f i j) ∧
            (∀ (i j : ℤ), i.natAbs + j.natAbs < 20 → f i j = OMA.S_oeis_a284024.cell 782 100 i j) ∧
              (∀ (t : ℕ) (i j : ℤ),
                  (↑t - i - j) % 2 = 0 → A284024Work.evolve f (t + 1) i j = A284024Work.evolve f t i j) ∧
                A284024Work.evolve f 67 2 1 = false
```

- `A284024Work.evolve_cell` · line 899 · verified · axioms `propext`

```lean
A284024Work.evolve_cell (u t : ℕ) (i j : ℤ) :
  A284024Work.evolve (OMA.S_oeis_a284024.cell 782 u) t i j = OMA.S_oeis_a284024.cell 782 (u + t) i j
```

- `A284024Work.actual_support_167` · line 908 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.actual_support_167 : OMA.S_oeis_a284024.cell 782 167 2 1 = true
```

- `A284024Work.perturbation_changes_future_support` · line 912 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_changes_future_support :
  A284024Work.evolve A284024Work.perturbation 67 2 1 = false ∧
    A284024Work.evolve (OMA.S_oeis_a284024.cell 782 100) 67 2 1 = true
```

- `A284024Work.translation16_counterexample` · line 918 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.translation16_counterexample :
  OMA.S_oeis_a284024.cell 782 34 13 1 = true ∧ OMA.S_oeis_a284024.cell 782 50 29 1 = false
```

- `A284024Work.translation32_counterexample` · line 923 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.translation32_counterexample :
  OMA.S_oeis_a284024.cell 782 54 24 2 = false ∧ OMA.S_oeis_a284024.cell 782 86 56 2 = true
```

- `A284024Work.east_outside` · line 930 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.east_outside (t : ℕ) (i j : ℤ) (h : ↑t < i) : OMA.S_oeis_a284024.cell 782 t i j = false
```

- `A284024Work.frame_advance` · line 941 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.frame_advance (T P L : ℕ) (h : A284024Work.FrameEq T P L) : A284024Work.FrameEq (T + 1) P L
```

- `A284024Work.frame_forever` · line 951 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.frame_forever (T P L : ℕ) (h : A284024Work.FrameEq T P L) (k : ℕ) : A284024Work.FrameEq (T + k) P L
```

- `A284024Work.cell_abs_j` · line 956 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_abs_j (t : ℕ) (i j : ℤ) : OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t i ↑j.natAbs
```

- `A284024Work.frame64_certificate` · line 965 · verified · axioms `propext`

```lean
A284024Work.frame64_certificate (d y : Fin 65) :
  ↑d + ↑y ≤ 64 →
    (A284024Work.lineState 309 (308 * 310) 154).testBit (A284024Work.embed 308 309 (154 - ↑↑d) ↑↑y) =
      (A284024Work.lineState 309 (308 * 310) 90).testBit (A284024Work.embed 308 309 (90 - ↑↑d) ↑↑y)
```

- `A284024Work.frame64_initial` · line 970 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.frame64_initial : A284024Work.FrameEq 90 64 64
```

- `A284024Work.frame64_periodic` · line 983 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.frame64_periodic (t : ℕ) (ht : 90 ≤ t) (d j : ℤ) (hd : d + ↑j.natAbs ≤ 64) :
  OMA.S_oeis_a284024.cell 782 (t + 64) (↑(t + 64) - d) j = OMA.S_oeis_a284024.cell 782 t (↑t - d) j
```

- `A284024Work.sheared_translation64` · line 989 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.sheared_translation64 (k x y : ℕ) (hdepth : 2 * k + 2 * y ≤ 64) (ht : 90 ≤ 2 * k + x + y) :
  OMA.S_oeis_a284024.cell 782 (2 * k + x + y + 64) ↑(x + 64) ↑y = OMA.S_oeis_a284024.cell 782 (2 * k + x + y) ↑x ↑y
```

- `A284024Work.bool_map_cube` · line 995 · verified · axioms `propext`

```lean
A284024Work.bool_map_cube (f : Bool → Bool) (b : Bool) : f (f (f b)) = f b
```

- `A284024Work.drive_add` · line 1002 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.drive_add (f : ℕ → Bool → Bool) (t m n : ℕ) (b : Bool) :
  A284024Work.drive f t (m + n) b = A284024Work.drive f (t + m) n (A284024Work.drive f t m b)
```

- `A284024Work.drive_periodic` · line 1012 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.drive_periodic (f : ℕ → Bool → Bool) (T P : ℕ) (hf : ∀ (t : ℕ), T ≤ t → f (t + P) = f t) (t n : ℕ)
  (ht : T ≤ t) (b : Bool) : A284024Work.drive f (t + P) n b = A284024Work.drive f t n b
```

- `A284024Work.drive_sequence` · line 1021 · verified · axioms `propext`

```lean
A284024Work.drive_sequence (f : ℕ → Bool → Bool) (x : ℕ → Bool) (hx : ∀ (t : ℕ), x (t + 1) = f t (x t)) (t n : ℕ) :
  A284024Work.drive f t n (x t) = x (t + n)
```

- `A284024Work.driven_eventual_period` · line 1027 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.driven_eventual_period (f : ℕ → Bool → Bool) (x : ℕ → Bool) (hx : ∀ (t : ℕ), x (t + 1) = f t (x t))
  (T P : ℕ) (hf : ∀ (t : ℕ), T ≤ t → f (t + P) = f t) (n : ℕ) (hn : T + P ≤ n) : x (n + 2 * P) = x n
```

- `A284024Work.front_step` · line 1051 · verified · axioms `propext`

```lean
A284024Work.front_step (t : ℕ) (d j : ℤ) :
  A284024Work.front (t + 1) d j =
    A284024Work.update (A284024Work.front t (d - 1) j) (A284024Work.front t (d - 2) j) (A284024Work.front t d j)
      (A284024Work.front t (d - 1) (j + 1)) (A284024Work.front t (d - 1) (j - 1))
```

- `A284024Work.front_negative` · line 1058 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.front_negative (t : ℕ) (d j : ℤ) (hd : d < 0) : A284024Work.front t d j = false
```

- `A284024Work.front_zero_step` · line 1061 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.front_zero_step (t : ℕ) (j : ℤ) : A284024Work.front (t + 1) 0 j = A284024Work.front t 0 j
```

- `A284024Work.front_dyadic_period` · line 1068 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.front_dyadic_period (d t : ℕ) (ht : 2 ^ d - 1 ≤ t) (r j : ℤ) (hr : r ≤ ↑d) :
  A284024Work.front (t + 2 ^ d) r j = A284024Work.front t r j
```

- `A284024Work.frame_dyadic_period` · line 1104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.frame_dyadic_period (L t : ℕ) (ht : 2 ^ L - 1 ≤ t) : A284024Work.FrameEq t (2 ^ L) L
```

- `A284024Work.cell_packed_100_all` · line 1109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.cell_packed_100_all (x y : ℕ) :
  OMA.S_oeis_a284024.cell 782 100 ↑x ↑y = (A284024Work.packedRow 100 y).testBit x
```

- `A284024Work.cell_sorted_abs` · line 1117 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.cell_sorted_abs (t : ℕ) (i j : ℤ) :
  OMA.S_oeis_a284024.cell 782 t i j = OMA.S_oeis_a284024.cell 782 t ↑(max i.natAbs j.natAbs) ↑(min i.natAbs j.natAbs)
```

- `A284024Work.rawPerturbation_agrees_outside` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.rawPerturbation_agrees_outside (i j : ℤ) (h : 20 < max i.natAbs j.natAbs) :
  A284024Work.rawPerturbation i j = OMA.S_oeis_a284024.cell 782 100 i j
```

- `A284024Work.perturbation_agrees_right` · line 1136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_agrees_right (i j : ℤ) (hi : 22 ≤ i) :
  A284024Work.perturbation i j = OMA.S_oeis_a284024.cell 782 100 i j
```

- `A284024Work.evolve_halfplane_agreement` · line 1149 · verified · axioms `Quot.sound`, `propext`

```lean
A284024Work.evolve_halfplane_agreement (f g : ℤ → ℤ → Bool) (B : ℤ) (h : ∀ (i j : ℤ), B ≤ i → f i j = g i j) (t : ℕ)
  (i j : ℤ) (hi : B + ↑t ≤ i) : A284024Work.evolve f t i j = A284024Work.evolve g t i j
```

- `A284024Work.perturbation_preserves_fringe` · line 1159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_preserves_fringe (t : ℕ) (d j : ℤ) (hd : d ≤ 78) :
  A284024Work.evolve A284024Work.perturbation t (↑(100 + t) - d) j =
    OMA.S_oeis_a284024.cell 782 (100 + t) (↑(100 + t) - d) j
```

- `A284024Work.finite_countermodel_same_fringe` · line 1165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.finite_countermodel_same_fringe :
  ∃ f,
    (∀ (i j : ℤ), 103 < max i.natAbs j.natAbs → f i j = false) ∧
      (∀ (i j : ℤ), i.natAbs + j.natAbs < 20 → f i j = OMA.S_oeis_a284024.cell 782 100 i j) ∧
        (∀ (t : ℕ) (d j : ℤ),
            d ≤ 78 →
              A284024Work.evolve f t (↑(100 + t) - d) j = OMA.S_oeis_a284024.cell 782 (100 + t) (↑(100 + t) - d) j) ∧
          A284024Work.evolve f 67 2 1 ≠ A284024Work.evolve (OMA.S_oeis_a284024.cell 782 100) 67 2 1
```

- `A284024Work.rawPerturbation_agrees_near_diagonal` · line 1178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.rawPerturbation_agrees_near_diagonal (i j : ℤ) (h₁ : i.natAbs ≤ j.natAbs + 8)
  (h₂ : j.natAbs ≤ i.natAbs + 8) : A284024Work.rawPerturbation i j = OMA.S_oeis_a284024.cell 782 100 i j
```

- `A284024Work.perturbation_agrees_diagonal` · line 1190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A284024Work.perturbation_agrees_diagonal (i : ℤ) : A284024Work.perturbation i i = OMA.S_oeis_a284024.cell 782 100 i i
```

## Beaten and unfiled work

- [`oeis-a284024.lean`](unfiled/oeis-a284024.lean) · unfiled · Proof attempt for A284024: Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular · `type_of% @OMA.S_oeis_a284024.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
