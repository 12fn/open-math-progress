import R6ar
open OMA.S_oeis_a262954
namespace A262954
namespace Tight
open Finset Sift SplitSieve Bilinear Straight Joint
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l : ℝ} {a f : ℕ → ℝ}

def Hot (n Z Y X K L : ℕ) (t : ℝ) :=
  Real.log Y ≤ t ∧ t ≤ Real.log X ∧ ∃ B ⊆ ps Y X, inCell B t (width Z L) ∧
    price K L ≤ ∑ p ∈ B, Joint.excess (gauss n) p

theorem cool (hz : 1 < Z) (hy : Z ≤ Y) (hl : 0 < L) (hx : X ≤ Z^K)
    (hc : ∀ t, Hot n Z Y X K L t → ∀ p ∈ ps Y X, t ≤ Real.log p →
      Real.log p ≤ t+width Z L → p ∈ S) :
    ∑ p ∈ ps Y X \ S, Joint.excess (gauss n) p ≤ spare L := by
  let f (p : ℕ) := ⌊Real.log p / width Z L⌋₊
  let P := ps Y X \ S
  let B (i : ℕ) := P.filter fun p => f p=i
  have he : ∑ i ∈ range (cells K L), ∑ p ∈ B i, Joint.excess (gauss n) p =
      ∑ p ∈ P, Joint.excess (gauss n) p :=
    sum_fiberwise_of_maps_to (fun p hp => cell_vol hz hl hx (mem_sdiff.mp hp).1) _
  have hm (i : ℕ) (_hi : i ∈ range (cells K L)) :
      ∑ p ∈ B i, Joint.excess (gauss n) p ≤ price K L := by
    by_contra! hg
    let t := max (Real.log Y) (i*width Z L)
    have hb : B i ⊆ ps Y X := (filter_subset ..).trans sdiff_subset
    have hv : inCell (B i) t (width Z L) := by
      intro p hp
      obtain ⟨_,hi⟩ := mem_filter.mp hp
      have h₁ : (0:ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast ps_pos _ (hb hp))
      have h₂ := width_pos hz hl
      have h₃ : (i:ℝ) ≤ Real.log p / width Z L := hi ▸ Nat.floor_le (div_nonneg h₁ h₂.le)
      have h₄ : Real.log p / width Z L < (i:ℝ)+1 := hi ▸ Nat.lt_floor_add_one _
      rw [le_div_iff₀ h₂] at h₃
      rw [div_lt_iff₀ h₂,add_mul,one_mul] at h₄
      exact ⟨max_le (Real.log_le_log (by exact_mod_cast (show 0 < Y by omega))
        (by exact_mod_cast (mem_ps.mp (hb hp)).1.le)) h₃,
        h₄.le.trans (add_le_add_left (le_max_right ..) _)⟩
    obtain ⟨p,hp⟩ := nonempty_of_sum_ne_zero ((Joint.price_pos _ _).trans hg).ne'
    have ht : Hot n Z Y X K L t :=
      ⟨le_max_left ..,(hv p hp).1.trans
        (Real.log_le_log (by exact_mod_cast ps_pos _ (hb hp))
          (by exact_mod_cast (mem_ps.mp (hb hp)).2.1)),B i,hb,hv,hg.le⟩
    exact (mem_sdiff.mp (mem_filter.mp hp).1).2 (hc t ht p (hb hp) (hv p hp).1 (hv p hp).2)
  apply he.ge.trans
  apply (sum_le_sum hm).trans
  rw [sum_const,card_range,nsmul_eq_mul,Joint.price,mul_div_cancel₀ _ (by exact_mod_cast (cells_pos K L).ne')]

theorem spare_small (L : ℕ) : spare L ≤ 0.001 := by
  have h₁ := Real.exp_one_gt_d9
  have h₂ : (5:ℝ) ≤ 4*((L:ℝ)+7) := by linarith [Nat.cast_nonneg (α:=ℝ) L]
  have h₃ := Real.exp_le_exp.mpr h₂
  have h₄ : (5:ℝ) = ↑(5:ℕ)*1 := by norm_num
  rw [h₄,Real.exp_nat_mul] at h₃
  unfold spare
  rw [div_le_iff₀ (by positivity)]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) (by linarith : 2.7 ≤ Real.exp 1) 5
  linarith

end
end Tight
namespace Tight
open Finset Sift SplitSieve Bilinear Straight Joint
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l : ℝ} {a f : ℕ → ℝ}

theorem low_dec (hy : 1 < Y) (h : ∑ p ∈ S, rate p ≤ 0.987)
    (hm : ∑ p ∈ ps Y X \ S, Joint.excess (gauss n) p ≤ spare L) :
    ∑ p ∈ ps Y X, decrease (cf 2 n) p ≤ 0.99 := by
  let P := ps Y X
  have h₁ : ∑ p ∈ P ∩ S, decrease (cf 2 n) p ≤ 0.987 := by
    exact (sum_le_sum fun p hp => dec_bound hy (mem_inter.mp hp).1 n).trans
      ((sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ => rate_nn p)).trans h)
  have h₂ : ∑ p ∈ P \ S, decrease (cf 2 n) p ≤ 0.001 := by
    refine le_trans ?_ (hm.trans (spare_small L))
    refine sum_le_sum fun p hp => ?_
    rw [← cf_model hy (mem_sdiff.mp hp).1 n,decrease]
    rcases le_total (Eight.model p) (cf 2 n p) with h|h
    · rw [min_eq_left h,sub_self];exact abs_nonneg _
    rw [min_eq_right h,abs_sub_comm]
    exact le_abs_self _
  have he : P = (P ∩ S) ∪ (P \ S) := by ext;simp;tauto
  change ∑ p ∈ P, _ ≤ _
  rw [he,sum_union (by rw [disjoint_left];exact fun p hp h => (mem_sdiff.mp h).2 (mem_inter.mp hp).2)]
  linarith only [h₁,h₂]

theorem two_near (hr : Joint.Ready Y L) (hs : stable Y L) (hn : 8*n+1 ≤ Y^L)
    (hx : 0 < X) (hb : X ≤ D) (hd : D ≤ Y^L)
    (hm : ∑ p ∈ ps Y D, decrease (cf 2 n) p ≤ 0.99) :
    0.004 ≤ pred 2 n Y X := by
  have he := down_up (control hr hs hx (hb.trans hd)) (bdd_two hr.fine.1 n X)
    ((sum_le_sum_of_subset_of_nonneg (ps_incr hb) fun p _ _ => dec_nn _ p).trans hm)
    (Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X))
  have hh := (pred_error hr.fine (hb.trans hd) hx hn 2).trans hs.2.2
  linarith only [he,(abs_le.mp hh).1]

end
end Tight

end A262954
