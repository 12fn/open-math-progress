import CoreG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma growth_cons (e j : ℕ) (s : Multiset ℕ) :
    growth (e ::ₘ s) j = (1+(e : ℝ)/j) * growth s j := by simp [growth]

lemma growth_lower (s : Multiset ℕ) (j b : ℕ) (hb : ∀ e ∈ s, e ≤ b) :
    1+(s.sum : ℝ)/j + (s.sum : ℝ)*((s.sum : ℝ)-b)/(2*j^2) ≤ growth s j := by
  induction s using Multiset.induction_on with
  | empty => simp [growth]
  | cons e s ih =>
    have he : (e : ℝ) ≤ b := by exact_mod_cast hb e (Multiset.mem_cons_self _ _)
    have h := ih fun i hi => hb i (Multiset.mem_cons_of_mem hi)
    have h' := mul_le_mul_of_nonneg_left (growth_min s j) (show 0 ≤ (e : ℝ)/j by positivity)
    have hl := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ e by positivity) (sub_nonpos.mpr he))
      (show (0 : ℝ) ≤ 2*j^2 by positivity)
    rw [growth_cons,add_mul,one_mul,Multiset.sum_cons,Nat.cast_add]
    refine le_trans ?_ (add_le_add h h')
    calc
      _ = (1+(s.sum : ℝ)/j + (s.sum : ℝ)*(s.sum-b)/(2*j^2)) +
          (e : ℝ)/j * (1+(s.sum : ℝ)/j) + (e : ℝ)*(e-b)/(2*j^2) := by ring
      _ ≤ _ := add_le_of_nonpos_right hl

lemma growth_upper (s : Multiset ℕ) (j : ℕ) (hj : 1 ≤ j) :
    growth s j ≤ 1+(s.sum : ℝ)/j + (growth s 1 - 1 - s.sum)/j^2 := by
  induction s using Multiset.induction_on with
  | empty => simp [growth]
  | cons e s ih =>
    have hh := growth_min s 1
    simp only [Nat.cast_one, div_one] at hh
    have hr : 1 ≤ (j : ℝ) := by exact_mod_cast hj
    have hj' : (0 : ℝ) < j := by positivity
    have hle := mul_nonneg (sub_nonneg.mpr hr)
      (mul_nonneg (show 0 ≤ (e : ℝ) by positivity)
        (show 0 ≤ growth s 1 - 1 - s.sum by linarith))
    rw [growth_cons,growth_cons,Multiset.sum_cons,Nat.cast_add,Nat.cast_one,div_one]
    refine le_trans (mul_le_mul_of_nonneg_left ih (by positivity)) ?_
    field_simp
    linarith


lemma MatchAt.tail_weight {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}
    (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hb : ∀ e ∈ t, e ≤ b) :
    (t.sum : ℝ) < 2 * (growth s 1 - 1) := by
  obtain ⟨j,hj,hlt⟩ := h.growth_cross
  have hl := growth_lower (b ::ₘ t) j b (by simpa using hb)
  have hr := growth_upper (a ::ₘ s) j hj
  rw [← h.hd] at hl
  have hx := lt_of_le_of_lt hl (lt_of_lt_of_le hlt hr)
  rw [add_lt_add_iff_left] at hx
  have hj' : (0 : ℝ) < j := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hx
  rw [← mul_assoc] at hx
  have hv := lt_of_mul_lt_mul_right hx (by positivity)
  have hs : 1 ≤ s.sum := by
    have hs1 := h.multi
    rw [Multiset.card_cons] at hs1
    obtain ⟨e,he⟩ := Multiset.exists_mem_of_ne_zero
      (Multiset.card_pos.mp (show 0 < s.card by omega))
    exact (h.hs e (Multiset.mem_cons_of_mem he)).trans (Multiset.le_sum_of_mem he)
  have hs1 : 1 ≤ (s.sum : ℝ) := by exact_mod_cast hs
  have hd : (a : ℝ) + s.sum = b + (t.sum : ℝ) := by
    exact_mod_cast (show a+s.sum=b+t.sum by simpa using h.hd)
  rw [growth_cons, Nat.cast_one, div_one,Multiset.sum_cons,Nat.cast_add,
    show (a : ℝ)+s.sum-b=t.sum by linarith] at hv
  have h1 := growth_min s 1
  rw [Nat.cast_one, div_one] at h1
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (a : ℝ)+s.sum by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (show 0 ≤ growth s 1 by linarith)]

end
end Granvik
