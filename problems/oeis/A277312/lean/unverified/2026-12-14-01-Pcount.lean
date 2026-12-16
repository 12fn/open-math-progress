import Pbound
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def shortPairs (R Y : ℕ) :=
  (Icc 1 Y ×ˢ Icc 1 Y).filter fun x : ℕ × ℕ =>
    (x.1:ℝ) * x.2 * Real.exp (20 * Real.log Y/R) ≤ Y

def sharedCode (m u d D : ℕ) :=
  (determinant m u d D).divisors.image fun e =>
    gapPrime (((e-u.totient)/keySlope u D)*m)

noncomputable def sharedOut (R Y : ℕ) :=
  (shortPairs R Y).biUnion fun x =>
    ((Icc 1 (min (peers R) Y)) ×ˢ (Icc 1 (min (peers R) Y))).biUnion fun z =>
      sharedCode x.1 x.2 z.1 z.2

lemma shortPairs_count (R Y : ℕ) :
    ((shortPairs R Y).card:ℝ) * Real.exp (20 * Real.log Y/R) ≤
      Y * (1+Real.log Y)^2 := by
  have hh : ∑ x ∈ shortPairs R Y, Real.exp (20 * Real.log Y/R) ≤
      ∑ x ∈ Icc 1 Y ×ˢ Icc 1 Y, (Y:ℝ) * ((x.1:ℝ)⁻¹*(x.2:ℝ)⁻¹) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show shortPairs R Y ⊆ Icc 1 Y ×ˢ Icc 1 Y from filter_subset _ _) (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    have hm := (mem_Icc.mp ha).1
    have hu := (mem_Icc.mp hb).1
    rw [← mul_inv,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact he
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_product] at hh
  simp only [← mul_sum,← sum_mul] at hh
  rw [sq]
  exact hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (inv_interval Y) (inv_interval Y) (by positivity) (by positivity)) (by positivity))

lemma sharedOut_count {R Y : ℕ} (hr : 1 ≤ R) (hY : sizeR (R-1) ≤ Y) :
    ((sharedOut R Y).card:ℝ) ≤ (shortPairs R Y).card *
      ((peers R:ℝ)^2 * Real.exp (6 * Real.log Y/R)) := by
  have hy : 2 ≤ Y := by have := block_lower hr; have := level_ge R; omega
  let S := Icc 1 (min (peers R) Y)
  have hs : ((S ×ˢ S).card:ℝ) ≤ (peers R:ℝ)^2 := by
    rw [card_product,Nat.cast_mul,sq]
    have h0 : (S.card:ℝ) ≤ peers R := Nat.cast_le.mpr (by simp [S,Nat.card_Icc])
    exact mul_le_mul h0 h0 (by positivity) (by positivity)
  refine (union_sum_real _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  obtain ⟨hm,hu⟩ := mem_product.mp (mem_filter.mp hx).1
  refine (union_sum_real _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z hz
  obtain ⟨hd,hD⟩ := mem_product.mp hz
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  exact divisors_budget hr hY (determinant_le hy (mem_Icc.mp hm).2 (mem_Icc.mp hu).2
    (le_min_iff.mp (mem_Icc.mp hd).2).2 (le_min_iff.mp (mem_Icc.mp hD).2).2)
#print axioms sharedOut_count
end OMA.A277312
