# oeis-a259899.R2.H2.R1

[Left to Solve](https://lefttosolve.com/p/oeis-a259899.R2.H2.R1) · [OEIS A259899](https://oeis.org/A259899)

Status · **filed**

## Filed work

- [Pull request 293406](https://github.com/lefttosolve2/open-math-agents/pull/293406) · `reductions/oeis-a259899.R2.H2.R1.lean`

No independent attempt record accompanies the filing.

## Lemma index

### [`oeis-a259899.R2.H2.R1.lean`](../../../../filed/reductions/oeis-a259899.R2.H2.R1.lean)

**verified.**

- `OMA.R_oeis_a259899_R2_H2_R1.mode_spec` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R2_H2_R1.mode_spec (n : ℕ) (hn : 1 ≤ n) :
  1 ≤ OMA.S_oeis_a259899.modalHeight n ∧
    OMA.S_oeis_a259899.modalHeight n ≤ n ∧
      ∀ (k : ℕ),
        1 ≤ k →
          k ≤ n →
            OMA.S_oeis_a259899.dyckHeightCount n k ≤
              OMA.S_oeis_a259899.dyckHeightCount n (OMA.S_oeis_a259899.modalHeight n)
```

- `OMA.R_oeis_a259899_R2_H2_R1.mode_strict` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R2_H2_R1.mode_strict (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
  (hkn : k < OMA.S_oeis_a259899.modalHeight n) :
  OMA.S_oeis_a259899.dyckHeightCount n k < OMA.S_oeis_a259899.dyckHeightCount n (OMA.S_oeis_a259899.modalHeight n)
```

- `OMA.R_oeis_a259899_R2_H2_R1.peak` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R2_H2_R1.peak (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
  (hl :
    ∀ (i : ℕ), 1 ≤ i → i < k → OMA.S_oeis_a259899.dyckHeightCount n i < OMA.S_oeis_a259899.dyckHeightCount n (i + 1))
  (hr :
    ∀ (i : ℕ), k ≤ i → i < n → OMA.S_oeis_a259899.dyckHeightCount n (i + 1) ≤ OMA.S_oeis_a259899.dyckHeightCount n i) :
  OMA.S_oeis_a259899.modalHeight n = k
```

- `OMA.R_oeis_a259899_R2_H2_R1.record_exists` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R2_H2_R1.record_exists (α : ℝ) (N : ℕ) (hn : 0 < N) :
  have err := fun i => |↑i * α - ↑(round (↑i * α))|;
  ∃ m, (0 < m ∧ ∀ (i : ℕ), 0 < i → i < m → err m < err i) ∧ m ≤ N ∧ err m ≤ 1 / (↑N + 1)
```

- `OMA.R_oeis_a259899_R2_H2_R1.class_forced` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R2_H2_R1.class_forced {α β : ℝ} {m X n : ℕ} (hx : 0 < X) (hm : m ≤ 3 * X)
  (he : |↑m * α - ↑(round (↑m * α))| ≤ 1 / (3 * ↑X + 1)) (hr : 0 < ↑X * α - ↑n - β)
  (hg : ↑X * (↑X * α - ↑n - β) < 0.11) : round (↑m * α) * ↑X - ↑m * ↑n = ⌊↑m * β + 2 / 3⌋
```

- `OMA.R_oeis_a259899_R2_H2_R1.from_extremes` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R2_H2_R1.from_extremes (P : ℕ → Prop) (δ c b : ℝ) (pos : ∀ (i : ℕ), P i → 0 < ↑i ^ 2 * δ + c)
  (small : ∀ (i : ℕ), P i → (3 * ↑i ^ 2 + 1) * |δ| ≤ 1)
  (ends : ∀ (i : ℕ), P i → ((∀ (j : ℕ), P j → i ≤ j) ∨ ∀ (j : ℕ), P j → j ≤ i) → b < ↑i ^ 2 * (↑i ^ 2 * δ + c)) (L : ℕ)
  (hL : P L) : b < ↑L ^ 2 * (↑L ^ 2 * δ + c)
```

- `OMA.R_oeis_a259899_R2_H2_R1.separation` · line 172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R2_H2_R1.separation (α β : ℝ)
  (test :
    have err := fun i => |↑i * α - ↑(round (↑i * α))|;
    ∀ (m : ℕ),
      0 < m →
        (∀ (i : ℕ), 0 < i → i < m → err m < err i) →
          have p := round (↑m * α);
          have d := ⌊↑m * β + 2 / 3⌋;
          have E := fun L => ↑L ^ 2 * (↑m * α - ↑p) + (↑d - ↑m * β);
          have P := fun L => 3 ≤ L ∧ m ≤ 3 * L ^ 2 ∧ (3 * ↑L ^ 2 + 1) * err m ≤ 1 ∧ p * ↑L ^ 2 ≡ d [ZMOD ↑m] ∧ 0 < E L;
          ∀ (L : ℕ), P L → ((∀ (i : ℕ), P i → L ≤ i) ∨ ∀ (i : ℕ), P i → i ≤ L) → ↑m / 10 < ↑L ^ 2 * E L)
  (L n : ℕ) (hL : 3 ≤ L) (hr : 0 < ↑L ^ 2 * α - ↑n - β) : 1 / 10 < ↑L ^ 2 * (↑L ^ 2 * α - ↑n - β)
```

- `OMA.R_oeis_a259899_R2_H2_R1.row_formula` · line 222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R2_H2_R1.row_formula {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
  (gap : ∀ (L n : ℕ), 3 ≤ L → 0 < ↑L ^ 2 * (1 / s) - ↑n - q / s → 1 / 10 < ↑L ^ 2 * (↑L ^ 2 * (1 / s) - ↑n - q / s))
  (counts :
    ∀ (n h : ℕ),
      1 ≤ h →
        h < n →
          have X := (↑h + 2) ^ 2;
          (X ≤ s * ↑n + q → OMA.S_oeis_a259899.dyckHeightCount n h < OMA.S_oeis_a259899.dyckHeightCount n (h + 1)) ∧
            (s / 10 < X * (X - s * ↑n - q) →
              OMA.S_oeis_a259899.dyckHeightCount n (h + 1) ≤ OMA.S_oeis_a259899.dyckHeightCount n h))
  (n : ℕ) (hn : 1 ≤ n) : 0 ≤ s * ↑n + q ∧ ↑(OMA.S_oeis_a259899.modalHeight n) = ⌊√(s * ↑n + q) - 1⌋
```

- `OMA.R_oeis_a259899_R2_H2_R1.main` · line 264 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R2_H2_R1.main :
  OMA.R_oeis_a259899_R2_H2_R1.H1 → OMA.R_oeis_a259899_R2_H2_R1.H2 → OMA.R_oeis_a259899_R2.H2
```
