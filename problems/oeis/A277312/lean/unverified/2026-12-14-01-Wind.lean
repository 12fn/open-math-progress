import Wcover
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma tail_step {W Y q : ℕ} (hw : 2*(1+Real.log Y) ≤ (W:ℝ))
    (hq : 0 < q) (hqY : q ≤ Y) :
    2*(1+Real.log (Y/q:ℕ)) ≤ (↑(W^4:ℕ):ℝ) ∧
    ∀ c : ℝ, 0 ≤ c → c*↑(W^4:ℕ) ≤ 2*(Y/q:ℕ)*(1+Real.log (Y/q:ℕ)) →
      c*W*W*q ≤ Y := by
  have h1 : 1 ≤ Y/q := Nat.div_pos hqY hq
  have h2 := Real.log_le_log (by positivity : (0:ℝ) < (Y/q:ℕ))
    (Nat.cast_le.mpr (Nat.div_le_self ..))
  have h3 : 2*(1+Real.log (Y/q:ℕ)) ≤ (W:ℝ) := by linarith
  have hw' : (1:ℝ) ≤ W := by linarith [log_nat_nonneg Y]
  have h4 := h3.trans (le_self_pow₀ hw' (by decide : 2 ≠ 0))
  rw [Nat.cast_pow]
  refine ⟨h4.trans (pow_le_pow_right₀ hw' (by decide : 2 ≤ 4)),?_⟩
  intro c hc he
  have h : c*W*W ≤ (Y/q:ℕ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (W:ℝ)^2 by positivity)
    linarith only [he,mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) (Y/q))]
  exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans
    (by exact_mod_cast Nat.div_mul_le_self Y q)

theorem failedTiles_count (n : ℕ) (P : ℕ → Prop) {W Y : ℕ}
    (hw : 2*(1+Real.log Y) ≤ (W:ℝ)) :
    ((failedTiles n P W Y).card:ℝ)*W ≤ 2*Y*(1+Real.log Y) := by
  classical
  induction n generalizing P W Y with
  | zero =>
    have hh : failedTiles 0 P W Y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨_,hp,hn⟩ := mem_filter.mp hk
      exact hn hp
    have h := log_nat_nonneg Y
    rw [hh,card_empty,Nat.cast_zero,zero_mul]
    positivity
  | succ n ih =>
    have hw0 : 0 < W := by
      have : (0:ℝ) < W := by linarith [log_nat_nonneg Y]
      exact_mod_cast this
    have ht : (((Icc 1 Y).biUnion (bandTails n P W Y)).card:ℝ)*W ≤ Y*(1+Real.log Y) := by
      apply band_union
      intro q hq
      obtain ⟨h1,h2⟩ := mem_Icc.mp hq
      obtain ⟨hw',hh⟩ := tail_step hw h1 h2
      have hq0 : 0 < q := h1
      have h3 : ((Ico (q-W) q).card:ℝ) ≤ W := by
        exact_mod_cast (show (Ico (q-W) q).card ≤ W by rw [Nat.card_Ico]; omega)
      apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hw0 : (0:ℝ) < W)
      rw [mul_comm (Y:ℝ)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg Y))
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (union_sum_real _ _) (Nat.cast_nonneg W))
        (Nat.cast_nonneg q)) (Nat.cast_nonneg W)).trans ?_
      rw [sum_mul,sum_mul,sum_mul,← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro r _
      rw [mul_right_comm _ (q:ℝ)]
      apply hh _ (by positivity)
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le)
        (Nat.cast_nonneg _)).trans (ih _ hw')
    have h := Nat.cast_le (α:=ℝ) |>.mpr
      ((card_le_card (failedTiles_subset (Y:=Y) n P hw0)).trans (card_union_le ..))
    rw [Nat.cast_add] at h
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) W),
      heads_weight P W Y,ht]
#print axioms failedTiles_count
end OMA.A277312
