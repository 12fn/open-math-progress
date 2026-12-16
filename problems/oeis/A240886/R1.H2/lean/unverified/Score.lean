import Sift
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

theorem atLeast_eq (d a m : ℕ) {p r : ℕ} (hp : 0 < p) (hr : r ≤ p) :
    atLeast d a m p r = ∑ i ∈ range (2^d),
        if m.testBit i then (if r ≤ (a+i) % p then 1 else 0) else 0 := by
  have cnt (f : ℕ → Prop) [DecidablePred f] : Nat.count f (2^d) =
      ∑ i ∈ range (2^d), if f i then 1 else 0 := by simp [sum_boole, Nat.count_eq_card_filter_range]
  rw [atLeast, pcnt_eq, cnt]
  refine sum_congr rfl ?_
  intro i hi
  rw [mem_range] at hi
  simp [Nat.testBit_two_pow_sub_one, hi, test_band hp hr hi, ite_and]

theorem contribution_eq (d a m : ℕ) {q : ℕ} (hq : 0 < q) :
    contribution d a m q = ∑ i ∈ range (2^d),
      if m.testBit i then (a+i) / q % 3 else 0 := by
  rw [contribution, atLeast_eq _ _ _ (by omega) (by omega),
    atLeast_eq _ _ _ (by omega) (by omega), ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [← Nat.mod_mul_left_div_self (a+i) q 3]
  have h := Nat.mod_lt (a+i) (by omega : 0 < 3*q)
  let t := (a+i) % (3*q)
  have h₁ : q ≤ t ↔ 1 ≤ t/q := by rw [Nat.le_div_iff_mul_le hq, one_mul]
  have h₂ : 2*q ≤ t ↔ 2 ≤ t/q := by rw [Nat.le_div_iff_mul_le hq]
  have h₃ : t/q < 3 := (Nat.div_lt_iff_lt_mul hq).mpr h
  dsimp [t] at h₁ h₂ h₃
  generalize (a+i) % (3*q) / q = b at *
  split_ifs <;> omega

theorem score_eq (d a m w : ℕ) :
    score d a m w = ∑ i ∈ range (2^d), if m.testBit i then
      ∑ j ∈ range w, (a+i) / 3^j % 3 else 0 := by
  induction w with
  | zero => simp [score]
  | succ w ih =>
    rw [score, ih, contribution_eq _ _ _ (by positivity), ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    rw [sum_range_succ]
    split <;> simp

theorem sum_trits (w n : ℕ) (hn : n < 3^w) :
    ∑ j ∈ range w, n / 3^j % 3 = (Nat.digits 3 n).sum := by
  induction w generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this]
  | succ w ih =>
    rw [pow_succ] at hn
    rw [sum_range_succ']
    simp only [pow_zero, Nat.div_one, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr hn), add_comm,
      ← digit_append _ _ (Nat.mod_lt n (by decide)), Nat.mod_add_div]

