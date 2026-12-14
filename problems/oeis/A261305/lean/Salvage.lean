import Mathlib

namespace OMA.S_oeis_a261305

/-- The sequence A261305: `a 1 = 1` and `a (n + 1) = |a n - gcd (a n) (5 * n + 4)|` for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n = 0 then 1 else Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (5 * n + 4) : ℤ))

theorem a_decreases {n : ℕ} (hn : 0 < n) (ha : 0 < a n) : a (n+1) < a n := by
  have hl := Nat.gcd_le_left (5*n+4) ha
  have hg := Nat.gcd_pos_of_pos_left (5*n+4) ha
  rw [a, if_neg hn.ne', ← Nat.cast_sub hl, Int.natAbs_natCast]
  omega

theorem exists_zero_ge (b : ℕ) (hb : 0 < b) : ∃ n ≥ b, a n = 0 := by
  suffices ∀ k j : ℕ, 0 < j → a j ≤ k → ∃ n ≥ j, a n = 0 from
    this (a b) b hb le_rfl
  intro k
  induction k with
  | zero =>
    intro j _ hj
    exact ⟨j, le_rfl, Nat.eq_zero_of_le_zero hj⟩
  | succ k ih =>
    intro j hj hk
    by_cases h : a j = 0
    · exact ⟨j, le_rfl, h⟩
    have hlt := a_decreases hj (by omega)
    obtain ⟨n, hn, hz⟩ := ih (j+1) (by omega) (by omega)
    exact ⟨n, by omega, hz⟩

/-- The recurrence of Cloître §5.1 for P(X) = 5(X+r) - 1, starting at N.
The index 0 is unused. -/
def cloitreS (r N : ℕ) : ℕ → ℕ
  | 0 => N
  | i+1 => if i = 0 then N else
      Int.natAbs ((cloitreS r N i : ℤ) - (Nat.gcd (cloitreS r N i) (5*(i+r)+4) : ℤ))

theorem prime_countdown {r t : ℕ} (hp : (5*(t+r)+4).Prime)
    {i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) : cloitreS r (t-1) i = t-i := by
  induction i, hi using Nat.le_induction with
  | base => simp [cloitreS]
  | succ i hi ih =>
    have hc : (t-i).Coprime (5*(i+r)+4) := by
      apply (Nat.coprime_add_mul_right_right _ _ 5).mp
      rw [show 5*(i+r)+4 + 5*(t-i) = 5*(t+r)+4 by omega]
      exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
        (by omega) (by omega))).symm
    have h : 1 ≤ t-i := by omega
    rw [cloitreS, if_neg (by omega), ih (by omega), hc.gcd_eq_one,
      ← Nat.cast_sub h, Int.natAbs_natCast]
    omega

theorem coincident_tail {r t N : ℕ} (ht : 0 < t)
    (heq : cloitreS r N t = a (t+r)) {i : ℕ} (hi : t ≤ i) :
    cloitreS r N i = a (i+r) := by
  induction i, hi using Nat.le_induction with
  | base => exact heq
  | succ i hi ih =>
    rw [Nat.succ_add, cloitreS, if_neg (by omega), ih]
    conv_rhs => rw [a, if_neg (by omega)]

theorem zeros_of_countdown {r t : ℕ} (ht : 0 < t) (hz : a (t+r) = 0)
    (hp : (5*(t+r)+4).Prime) {i : ℕ} (hi : 0 < i) :
    cloitreS r (t-1) i = 0 ↔ t ≤ i ∧ a (i+r) = 0 := by
  by_cases h : t ≤ i
  · have e : cloitreS r (t-1) t = a (t+r) := by
      rw [prime_countdown hp ht le_rfl, Nat.sub_self, hz]
    simp [coincident_tail ht e h, h]
  · rw [prime_countdown hp hi (by omega)]
    omega

/-- Conjecture 6 of B. Cloître, arXiv:1101.4274, for P(X) = 5(X+r) − 1. -/
def CloitreSix (r : ℕ) : Prop :=
  {N : ℕ | 0 < N ∧
    {i : ℕ | 0 < i ∧ cloitreS r N i = 0}.Infinite ∧
    ∀ i : ℕ, 0 < i → cloitreS r N i = 0 → (5*(i+r)+4).Prime}.Infinite

theorem cloitreSix_of_target
    (H : ∀ n : ℕ, 2 < n → a n = 0 → (5*n+4).Prime) (r : ℕ) :
    CloitreSix r := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨z, hz, ha⟩ := exists_zero_ge (r+B+3) (by omega)
  let t := z-r
  have ht : 0 < t := by unfold t; omega
  have he : t+r = z := by unfold t; omega
  have hz' : a (t+r) = 0 := he.symm ▸ ha
  have hp := H (t+r) (by omega) hz'
  refine ⟨t-1, ⟨by omega, ?_, ?_⟩, by omega⟩
  · apply Set.infinite_of_forall_exists_gt
    intro b
    obtain ⟨w, hw, ha'⟩ := exists_zero_ge (z+b+1) (by omega)
    have hi : 0 < w-r := by omega
    refine ⟨w-r, ⟨hi, (zeros_of_countdown ht hz' hp hi).mpr ⟨by omega, ?_⟩⟩, by omega⟩
    rwa [Nat.sub_add_cancel (show r ≤ w by omega)]
  · intro i hi hs
    obtain ⟨hle, haz⟩ := (zeros_of_countdown ht hz' hp hi).mp hs
    exact H (i+r) (by omega) haz

end OMA.S_oeis_a261305
