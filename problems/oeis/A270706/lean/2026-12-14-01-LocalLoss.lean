import Twelve
namespace A270706.Refine
open Finset Real Filter A270706.Interval A270706.Selective
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

lemma root7 (n : ℕ) : ((rootsAt n 7).card:ℝ) ≤ 2 := by
  apply le_trans (le_of_eq (Moment.roots_cycle 7 (Nat.mod_modEq n 7)).symm)
  dsimp only
  have h := Nat.mod_lt n (by decide : 0 < 7)
  generalize n%7 = a at *
  exact_mod_cast (by interval_cases a <;> decide +kernel : (rootsAt a 7).card ≤ 2)

lemma improved {p t : ℝ} (hp : 7 ≤ p) (ht : t*p ≤ 4) (h : p ≥ 13 ∨ p = 7 ∧ 7*t ≤ 2) :
    t ≤ 4/13 ∧ 1 ≤ (1-t)*(1+46/(25*p))^3 := by
  have hp0 : 0 < p := by linarith
  rcases h with h13|⟨rfl,h7⟩
  swap
  · constructor <;> norm_num at * <;> linarith
  have ht' : t ≤ 4/p := (le_div_iff₀ hp0).mpr ht
  refine ⟨ht'.trans (by field_simp;linarith),?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (sub_le_sub_left ht' _) (by positivity))
  field_simp
  apply sub_nonneg.mp
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le h13
  ring_nf
  positivity

lemma grow {p : ℝ} (hp : 7 ≤ p) :
    1+47/2/p ≤ (1-4/p)*(1+46/(25*p))^15 := by
  have hp0 : 0 < p := by linarith
  have h1 := one_add_mul_le_pow (a := 46/(25*p)) (by
    have : (0:ℝ)<46/(25*p) := by positivity
    linarith) 5
  rw [show 15 = 5*3 by decide,pow_mul]
  have h2 : 0 ≤ 1-4/p := by field_simp;linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h1 3) h2)
  norm_num
  field_simp
  apply sub_nonneg.mp
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hp
  ring_nf
  positivity


lemma cubic {x : ℝ} (hl : 9/10 ≤ x) (hu : x ≤ 1) : 1+x^15 ≤ 2*x^3 := by
  have h0 : 0 ≤ x := by linarith
  have h3 := pow_le_pow_left₀ (by norm_num) hl 3
  have ht : x^3 ≤ 1 := pow_le_one₀ h0 hu
  have h1 : 2 ≤ 1 + x^3 + (x^3)^2 := by nlinarith
  have h2 : x^15 ≤ x^9 := pow_le_pow_of_le_one h0 hu (by decide)
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht)]

def Ready (a T x : ℝ) :=
  |a - T| ≤ T*x^15 ∧ (9/10 ≤ x → a ≤ T*(2*x^3))

lemma from_error {a T x : ℝ} (hT : 0 ≤ T) (hx : x ≤ 1) (h : |a-T| ≤ T*x^15) :
    Ready a T x :=
  ⟨h,fun h9 => by linarith [(abs_le.mp h).2,mul_le_mul_of_nonneg_left (cubic h9 hx) hT]⟩

lemma upper {a T x y : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) (hy : 9/10 ≤ y)
    (he : x ≤ y) (h : Ready a T x) : a ≤ T*(2*y^3) := by
  by_cases h9 : 9/10 ≤ x
  · apply (h.2 h9).trans
    gcongr
  have hi := pow_le_pow_left₀ hx (le_of_not_ge h9) 15
  have h1 := cubic le_rfl (by norm_num : (9:ℝ)/10 ≤ 1)
  have h2 := pow_le_pow_left₀ (by norm_num) hy 3
  linarith [(abs_le.mp h.1).2,mul_le_mul_of_nonneg_left (by linarith : 1+x^15 ≤ 2*y^3) hT]

end
end A270706.Refine
