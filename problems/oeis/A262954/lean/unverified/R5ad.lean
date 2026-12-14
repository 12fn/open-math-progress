import R5ac
open OMA.S_oeis_a262954
namespace A262954
namespace RootMoment
open Finset Sift SplitSieve
open RedLog (pool mem_pool rate factors)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P₀ Q U L d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}
variable {R j₁ j₂ : ℕ}
set_option exponentiation.threshold 2048
open Linear (Ready Located clean_many uses uses_nn total total_eq single_hits setAt errorAt)

def poolHalf (n N : ℕ) := pool N (Nat.sqrt (8*n+1))

def main (n N : ℕ) := Linear.regular n N (Nat.sqrt (8*n+1))

theorem least (hw : (2*H)^4 ≤ n) (hi : i ∈ clean n N H)
    (hf : ¬∃ y, P n (point n i) y) :
    ∃ p ∈ poolHalf n N, p ∣ Sift.residual n i := by
  have he := clean_many hw hi hf
  have ht := card_pos.mp (show 0 < (factors n N i).card by omega)
  have hp := min'_mem _ ht
  obtain ⟨q,hq,hne⟩ := exists_mem_ne he ((factors n N i).min' ht)
  have hl := Nat.mul_le_mul_right ((factors n N i).min' ht) (min'_le _ q hq)
  have hu := hl.trans (RedCut.pair_le hq hp hne)
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  obtain ⟨ha,hb,_,hc⟩ := mem_pool.mp hp
  exact ⟨_,mem_pool.mpr ⟨ha,hb,Nat.le_sqrt.mpr hu,hc⟩,hd⟩

theorem half_lower (hw : (2*H)^4 ≤ n) (hf : ¬GoalAt n) (N : ℕ) :
    ((clean n N H).card:ℝ) - 1 ≤ total n N H (poolHalf n N) := by
  obtain ⟨T,ht,hl,hm⟩ := misses_subset (clean n N H) hf
  have hu (i : ℕ) (hi : i ∈ T) : 1 ≤ uses n i (poolHalf n N) := by
    obtain ⟨p,hp,he⟩ := least hw (ht hi) (hm i hi)
    exact (show 1 = Moments.seen n i p from (if_pos he).symm).trans_le
      (single_le_sum (fun p _ => Linear.seen_nn n i p) hp)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => uses_nn ..))
  apply le_trans _ (sum_le_sum hu)
  rw [sum_const,nsmul_eq_mul,mul_one]
  rw [sub_le_iff_le_add]
  exact_mod_cast hl

theorem active_eq (hw : (2*H)^4 ≤ n) (N : ℕ) :
    total n N H (main n N) = total n N H (LiveSum.good n (poolHalf n N)) := by
  have hh : main n N ⊆ LiveSum.good n (poolHalf n N) := by
    intro p hp
    obtain ⟨hp,hc,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,hc⟩
  rw [total_eq,total_eq]
  apply sum_subset hh
  intro p hp he
  obtain ⟨hp,hc⟩ := mem_filter.mp hp
  have hu : ¬(blocked n p).Nonempty := fun h => he (mem_filter.mpr ⟨hp,hc,h⟩)
  apply sum_eq_zero
  intro i hi
  exact if_neg fun hd => hu ⟨_,(residue_divides (mem_pool.mp hp).1
    (phase_spec hw (clean_spec.mp hi).1).1).mpr hd⟩

theorem remaining (h : Ready Y N) (hw : (2*H)^4 ≤ n)
    (hh : Real.exp (2.09*Real.log N) ≤ H) (hf : ¬GoalAt n) (hm : 8*n+1 ≤ N^9) :
    0.9995*(clean n N H).card ≤ total n N H (main n N) := by
  have hs : LiveSum.good n (poolHalf n N) ⊆ poolHalf n N := filter_subset ..
  have hc : ((poolHalf n N \ LiveSum.good n (poolHalf n N)).card:ℝ) ≤ 9 := by
    exact_mod_cast LiveSum.sing_card (Z:=N) (S:=poolHalf n N)
      (Linear.pool_sub (Nat.sqrt_le_self _)) (by have := h.giant; omega) hm
  have ht : ∑ p ∈ poolHalf n N \ LiveSum.good n (poolHalf n N),
      ∑ i ∈ clean n N H, Moments.seen n i p ≤
      ∑ _p ∈ poolHalf n N \ LiveSum.good n (poolHalf n N), (0.00004:ℝ)*(clean n N H).card :=
    sum_le_sum fun p hp => single_hits h hw hh (mem_sdiff.mp hp).1
  rw [sum_const,nsmul_eq_mul] at ht
  have hl := half_lower hw hf N
  rw [total_eq,← sum_sdiff hs] at hl
  rw [active_eq hw,total_eq]
  linarith only [hl,ht,Linear.clean_many_indices h hw hh,
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) (clean n N H).card)]


theorem main_roots (h : Located Y r n) (hp : p ∈ main n (Linear.step r)) :
    ∃ x, 0 < x ∧ x < p ∧ x ≠ p-x ∧ blocked n p = {x,p-x} :=
  Linear.regular_roots (by have := h.ready.giant; omega) (Nat.sqrt_le_self _) hp

theorem main_rate (h : Located Y r n) (hh : ¬High n) :
    ∑ p ∈ main n (Linear.step r), g p ≤ 0.99 := by
  have he : ∑ p ∈ poolHalf n (Linear.step r), rate n p ≤ 0.99 :=
    le_of_not_gt fun hu => hh ⟨r,h.fits,h.below,hu⟩
  have ht : main n (Linear.step r) ⊆ poolHalf n (Linear.step r) := filter_subset ..
  apply le_trans _ ((sum_le_sum_of_subset_of_nonneg ht (fun p _ _ =>
    Moments.rate_pos n p)).trans he)
  apply le_of_eq
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨x,_,_,hne,hx⟩ := main_roots h hp
  rw [g,rate,hx,card_pair hne,Nat.cast_ofNat]

def ShortGap (n r : ℕ) :=
  0.0095 * (setAt n r).card ≤
    ∑ p ∈ main n (Linear.step r), errorAt n (Linear.step r) (r^209) p

theorem needed (h : Located Y r n) (hf : ¬GoalAt n) (hh : ¬High n) : ShortGap n r := by
  have hm := Linear.base_ninth h.pos (Linear.base_upper h.big h.below)
  have he := remaining h.ready h.fits (Linear.base_exp h.pos).le hf hm
  have ha := mul_le_mul_of_nonneg_left (main_rate h hh)
    (Nat.cast_nonneg (α:=ℝ) (setAt n r).card)
  rw [ShortGap,Linear.sum_error]
  unfold setAt at ha ⊢
  linarith only [he,ha]

def demanding (n : ℕ) := ∃ r, Linear.base r ≤ n ∧ n < Linear.base (r+1) ∧
    0.01*↑(r^209:ℕ)*Linear.volume n (Linear.step r) ≤ (setAt n r).card ∧
    (∀ p ∈ main n (Linear.step r),
      ∃ x, 0 < x ∧ x < p ∧ x ≠ p-x ∧ blocked n p = {x,p-x}) ∧ ShortGap n r

theorem short_or_rare : ∃ J, ∀ X ≥ J,
    (#{n ∈ Ico J X | ¬GoalAt n ∧ ¬demanding n})^5 ≤ X^3 := by
  obtain ⟨Y,J,hJ⟩ := Linear.locate
  obtain ⟨K,hK⟩ := exceptional
  refine ⟨max J K,fun X hx => ?_⟩
  apply le_trans _ (hK X ((le_max_right ..).trans hx))
  apply Nat.pow_le_pow_left _ 5
  apply card_le_card
  intro n hn
  obtain ⟨ht,hf,hd⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Ico.mp ht
  obtain ⟨r,h⟩ := hJ n ((le_max_left ..).trans hl)
  refine mem_filter.mpr ⟨mem_range.mpr hu,?_⟩
  by_contra hh
  exact hd ⟨r,h.fits,h.below,h.size,fun _ => main_roots h,needed h hf hh⟩

end
end RootMoment



end A262954
