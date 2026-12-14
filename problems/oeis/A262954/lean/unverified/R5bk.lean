import R5bj
open OMA.S_oeis_a262954
namespace A262954
namespace Covariance
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s P₀ : ℕ} {S T d e : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
open Moments (seen signed rate_pos)
open Straight (w)
variable {C E : Finset (Finset ℕ)} {wt : Finset ℕ → ℝ}
open Progressions (select Fair unit_fair)
open RootMoment (points points_pos bias bias_eq zero_prog count_root)
open Shield (weight weight_nonneg weight_total weight_zero weighted_major)
variable {F : ℕ → ℕ → ℝ}
open Formula (OK Chosen gap poly)
variable {J : ℕ}

open Calibrated (Strong SetUp span middle top bottom last W₀ Quiet)
open Progressions (reach)
set_option exponentiation.threshold 65000
set_option maxRecDepth 4000
variable {R : ℕ}

variable {G : ℕ → Finset (Finset ℕ)}
open Calibrated (bottom_mono bottom_ge bottom_low)

def High (G : ℕ → Finset (Finset ℕ)) (n : ℕ) :=
  ∃ r, bottom r ≤ n ∧ n < bottom (r+1) ∧ miss G n r

def large (G : ℕ → Finset (Finset ℕ)) (X : ℕ) := (range X).filter (High G)

theorem cover (k : ℕ) (hx : X < bottom (R+1)) :
    large G X ⊆ range (bottom k) ∪ (Icc k R).biUnion (shell G) := by
  intro n hn
  obtain ⟨hn,r,ha,hb,he⟩ := mem_filter.mp hn
  rw [mem_union]
  rcases lt_or_ge r k with hr|hr
  · exact Or.inl (mem_range.mpr (hb.trans_le (bottom_mono hr)))
  have hu : r ≤ R := le_of_not_gt fun h =>
    (hx.trans_le (bottom_mono h)).not_ge (ha.trans (mem_range.mp hn).le)
  exact Or.inr (mem_biUnion.mpr ⟨r,mem_Icc.mpr ⟨hr,hu⟩,
    mem_filter.mpr ⟨mem_Ico.mpr ⟨ha,hb⟩,he⟩⟩)


theorem Design.price (h : Design Y k G) (hr : r ∈ Icc k R) :
    ((shell G r).card:ℝ) ≤ cost*R^10837 := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hr
  exact (shell_bound (h.ready.mono ha) (h.good r ha)).trans (mul_le_mul_of_nonneg_left (by gcongr) cost_nn)

theorem Design.sum (h : Design Y k G) (hx : X < bottom (R+1)) :
    ((large G X).card:ℝ) ≤ bottom k + cost*R^10838 := by
  have he := (card_le_card (Covariance.cover (G:=G) k hx)).trans
    ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  rw [card_range] at he
  have ht : ((large G X).card:ℝ) ≤ bottom k + ∑ r ∈ Icc k R, ((shell G r).card:ℝ) := by
    exact_mod_cast he
  apply ht.trans
  apply add_le_add le_rfl
  apply (sum_le_sum fun r hr => h.price hr).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  have hu : ((R+1-k:ℕ):ℝ) ≤ R := by exact_mod_cast (show R+1-k ≤ R by have := h.ready.toSetUp.pos; omega)
  rw [show (R:ℝ)^10838 = R^10837*(R:ℝ) by rw [← pow_succ],← mul_assoc cost,mul_comm _ (R:ℝ)]
  exact mul_le_mul_of_nonneg_right hu (mul_nonneg cost_nn (pow_nonneg (Nat.cast_nonneg _) 10837))


theorem Design.power (h : Design Y k G) (hl : bottom R ≤ X) (hu : X < bottom (R+1))
    (hr : k ≤ R) (hc : bottom k + cost ≤ R) :
    (large G X).card^1000 ≤ X^751 := by
  have hp := h.ready.toSetUp.pos.trans_le hr
  have hv : (1:ℝ) ≤ (R:ℝ)^10838 := one_le_pow₀ (by exact_mod_cast hp)
  have hs : ((large G X).card:ℝ) ≤ R^10839 := by
    rw [pow_succ' (R:ℝ) 10838]
    apply (h.sum hu).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (le_trans zero_le_one hv))
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) hv) le_rfl
  have he : (large G X).card ≤ R^10839 := by exact_mod_cast hs
  apply (Nat.pow_le_pow_left he 1000).trans
  apply le_trans _ (Nat.pow_le_pow_left ((bottom_low R).trans hl) 751)
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right hp (by decide)


theorem Design.exceptional (h : Design Y k G) :
    ∃ J ≥ bottom k, ∀ X ≥ J, (large G X).card^1000 ≤ X^751 := by
  obtain ⟨l,hc⟩ := exists_nat_ge ((bottom k:ℝ)+cost)
  refine ⟨bottom (k+l),bottom_mono (Nat.le_add_right ..),fun X hx => ?_⟩
  obtain ⟨R,hr,hl,hu⟩ := greedy_step bottom bottom_ge hx
  exact h.power hl hu (by omega) (hc.trans (by exact_mod_cast (show l ≤ R by omega)))

theorem forced_far :
    ∃ Y k G, Design Y k G ∧ ∃ J ≥ bottom k, ∀ X ≥ J,
    (#{n ∈ Ico J X | ¬GoalAt n ∧ ¬∃ r ≥ k, bottom r ≤ n ∧ n < bottom (r+1) ∧
      Quiet n r ∧ Excess (G r) n r})^1000 ≤ X^751 := by
  obtain ⟨Y,k,G,h⟩ := has_design
  obtain ⟨J,hj,he⟩ := h.exceptional
  refine ⟨Y,k,G,h,J,hj,fun X hx => ?_⟩
  apply le_trans _ (he X hx)
  apply Nat.pow_le_pow_left _ 1000
  apply card_le_card
  intro n hn
  obtain ⟨ht,hf,ha⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Ico.mp ht
  obtain ⟨r,hr,h₁,h₂⟩ := greedy_step bottom bottom_ge (hj.trans hl)
  exact mem_filter.mpr ⟨mem_range.mpr hu,r,h₁,h₂,hf,fun hs => ha ⟨r,hr,h₁,h₂,hs⟩⟩

end
end Covariance


end A262954
