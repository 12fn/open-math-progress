import Gsieve
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def bandBase : ℕ := 2^1000

lemma base_ge : 2 ≤ bandBase := Nat.le_self_pow (by decide : 1000 ≠ 0) 2

lemma ratio_ge {d : ℕ} (hd : 0 < d) : 1 ≤ ratio d := by
  have ht := Nat.totient_pos.mpr hd
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr ht : 0 < (d.totient:ℝ))
  rw [one_mul,ratio_totient hd]
  exact Nat.cast_le.mpr (Nat.totient_le _)

lemma band_err (i : ℕ) :
    (i+1:ℝ)*(((2^i:ℕ):ℝ)^640) ≤ ((bandBase^(i+1):ℕ):ℝ) := by
  have h1 : (i+1) * (2^i)^640 ≤ bandBase^(i+1) := by
    refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=i))).trans ?_
    rw [← pow_succ',bandBase,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast h1

open OMA.TotientPrimePairs in
set_option maxRecDepth 5000 in
lemma band_card {d i : ℕ} (hd : 0 < d) {S : Finset ℕ}
    (h : ∀ j ∈ S, bandBase^i ≤ j ∧ j < bandBase^(i+1) ∧ (d*j+1).Prime) :
    (i+1:ℝ)*S.card ≤ 10 * ((bandBase^(i+1):ℕ):ℝ) * ratio d := by
  have hrat := ratio_ge hd
  have h0 := ratio_pos d
  by_cases hi : i = 0
  · subst i
    have hc := card_le_card (show S ⊆ range (bandBase^(0+1)) from
      fun j hj => mem_range.mpr (h j hj).2.1)
    rw [card_range] at hc
    push_cast
    have he : (S.card:ℝ) ≤ bandBase := by exact_mod_cast (by simpa using hc : S.card ≤ bandBase)
    linarith only [he,mul_le_mul_of_nonneg_left hrat (Nat.cast_nonneg (α:=ℝ) bandBase),Nat.cast_nonneg (α:=ℝ) bandBase]
  let N := bandBase^(i+1)
  let V := 2^i
  have hv : 2 ≤ V := Nat.le_self_pow hi _
  have hv' : 0 < Real.log V := Real.log_pos (by exact_mod_cast hv)
  have hsub : S ⊆ (range N).filter (fun n => (modulus d V).Coprime (linearPair d 0 1 1 n)) := by
    intro j hj
    obtain ⟨h1,h2,h3⟩ := h j hj
    refine mem_filter.mpr ⟨mem_range.mpr h2,?_⟩
    simp only [linearPair,zero_mul,zero_add,mul_one]
    exact coprime_big h3 (Nat.lt_succ_of_le (((Nat.pow_le_pow_left base_ge i).trans h1).trans
      (Nat.le_mul_of_pos_left j hd)))
  have hc := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hsub)).trans (sieve_one hv hd)
  have hl : (i+1:ℝ) ≤ 4 * Real.log V := by
    rw [show V = 2^i by rfl,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    nlinarith [Real.log_two_gt_d9,show (1:ℝ) ≤ i by exact_mod_cast (show 1 ≤ i by omega)]
  have hh := mul_le_mul_of_nonneg_right hl (by positivity :
    0 ≤ 2 * (N:ℝ) * ratio d / Real.log V)
  rw [mul_assoc 4, mul_div_cancel₀ _ hv'.ne'] at hh
  have he : (i+1:ℝ) * (V:ℝ)^640 ≤ N := band_err i
  change _ ≤ 10 * (N:ℝ) * ratio d
  linarith only [he,hh,mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ i+1 by positivity),
    mul_le_mul_of_nonneg_left hrat (Nat.cast_nonneg (α:=ℝ) N),Nat.cast_nonneg (α:=ℝ) N]
#print axioms band_card
end OMA.A277312
