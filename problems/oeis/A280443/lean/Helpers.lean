import Mathlib

namespace A280443

def ratio (x : ℚ) (m : ℕ) : ℤ := x.num / (x / (m : ℚ)).num

lemma ratio_eq_gcd (x : ℚ) (m : ℕ) (hm : 0 < m) (hx : x.num ≠ 0) :
    ratio x m = (Nat.gcd x.num.natAbs m : ℤ) := by
  let g := (x.den * (m : ℤ)).gcd x.num
  have pos : (0 : ℤ) < x.den * (m : ℤ) := by positivity
  have hnum : (x / (m : ℚ)).num = x.num / (g : ℤ) := by
    rw [Rat.div_def', Rat.num_divInt]
    simp [g, Int.sign_eq_one_of_pos pos]
  have hg : (g : ℤ) ∣ x.num := Int.gcd_dvd_right _ _
  have cancel := Int.ediv_mul_cancel hg
  have hz : x.num / (g : ℤ) ≠ 0 := by
    intro zero
    rw [zero, zero_mul] at cancel
    exact hx cancel.symm
  have geq : g = Nat.gcd x.num.natAbs m := by
    dsimp [g]
    rw [Int.gcd_eq_natAbs, Int.natAbs_mul]
    simp only [Int.natAbs_natCast]
    rw [Nat.mul_comm, x.reduced.symm.gcd_mul_right_cancel, Nat.gcd_comm]
  unfold ratio
  rw [hnum]
  nth_rw 1 [← cancel]
  rw [Int.mul_ediv_cancel_left _ hz, geq]

lemma ratio_ne_one_of_num_zero (x : ℚ) (m : ℕ) (hx : x.num = 0) :
    ratio x m ≠ 1 := by simp [ratio, hx]

lemma ratio_eq_one_iff (x : ℚ) (m : ℕ) (hm : 0 < m) :
    ratio x m = 1 ↔ x.num ≠ 0 ∧ Nat.Coprime x.num.natAbs m := by
  by_cases hx : x.num = 0
  · simp [ratio, hx]
  · rw [ratio_eq_gcd x m hm hx]
    simp [hx, Nat.Coprime]

lemma ratio_factorial_ne_one_iff (x : ℚ) (m : ℕ) (hx : x.num ≠ 0) :
    ratio x m.factorial ≠ 1 ↔ ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ (p:ℤ) ∣ x.num := by
  change (¬ ratio x m.factorial = 1) ↔ _
  rw [ratio_eq_one_iff x m.factorial (Nat.factorial_pos _), and_iff_right hx,
    Nat.Prime.not_coprime_iff_dvd]
  constructor
  · rintro ⟨p,hp,hd,hf⟩
    exact ⟨p,hp,hp.dvd_factorial.mp hf,Int.natCast_dvd.mpr hd⟩
  · rintro ⟨p,hp,hle,hd⟩
    exact ⟨p,hp,Int.natCast_dvd.mp hd,hp.dvd_factorial.mpr hle⟩

end A280443
