import R5br
open OMA.S_oeis_a262954
namespace A262954
namespace Rows5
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
open Formula (OK Chosen poly)
variable {J : ℕ}

open Calibrated (Strong SetUp span middle top bottom last W₀ Quiet)
open Progressions (reach)
set_option exponentiation.threshold 65000
set_option maxRecDepth 4000
variable {R : ℕ}

open Covariance (Family Design Excess)
open RootMoment (drift Grid coef coef_pos major var_max bias_bound)
variable {L Q : ℕ}

open Covariance (far pairs aggregate join sign join_inj dev_eq pairs_sub larger insert_prod)

variable {G : ℕ → Finset (Finset ℕ)}
open Calibrated (bottom_mono bottom_ge bottom_low)

def miss (n r : ℕ) := ¬GoalAt n ∧ ¬Spike n r
def shell (r : ℕ) := {n ∈ Ico (bottom r) (bottom (r+1)) | miss n r}
def cost := Covariance.cost + toll
theorem cost_nn : 0 ≤ cost := add_nonneg Covariance.cost_nn toll_nn

theorem shell_bound (hg : Strong Y r) (hc : Family Y r (G r)) :
    ((shell r).card:ℝ) ≤ cost*r^10837 := by
  have ht : shell r ⊆ Covariance.shell G r ∪ failed r := by
    intro n hn
    obtain ⟨ha,hf,hh⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp ha
    rw [mem_union]
    by_cases he : n ∈ failed r
    · exact Or.inr he
    have hs := steady_out (show n < r^14441 by have := hg.upper hu; omega) he
    exact Or.inl (mem_filter.mpr ⟨ha,hf,fun h => hh (of_excess hg hc hl hs h.2)⟩)
  have he : ((shell r).card:ℝ) ≤ (Covariance.shell G r).card + ((failed r).card:ℝ) := by
    exact_mod_cast (card_le_card ht).trans (card_union_le ..)
  rw [cost,add_mul]
  apply he.trans
  apply add_le_add (Covariance.shell_bound hg hc)
  exact (failed_bound hg.toSetUp.pos).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hg.toSetUp.pos : (1:ℝ) ≤ r)
      (by decide : 10834 ≤ 10837)) toll_nn)

def High (n : ℕ) :=
  ∃ r, bottom r ≤ n ∧ n < bottom (r+1) ∧ miss n r

def large (X : ℕ) := (range X).filter (High)

theorem cover (k : ℕ) (hx : X < bottom (R+1)) :
    large X ⊆ range (bottom k) ∪ (Icc k R).biUnion shell := by
  intro n hn
  obtain ⟨hn,r,ha,hb,he⟩ := mem_filter.mp hn
  rw [mem_union]
  rcases lt_or_ge r k with hr|hr
  · exact Or.inl (mem_range.mpr (hb.trans_le (bottom_mono hr)))
  have hu : r ≤ R := le_of_not_gt fun h =>
    (hx.trans_le (bottom_mono h)).not_ge (ha.trans (mem_range.mp hn).le)
  exact Or.inr (mem_biUnion.mpr ⟨r,mem_Icc.mpr ⟨hr,hu⟩,
    mem_filter.mpr ⟨mem_Ico.mpr ⟨ha,hb⟩,he⟩⟩)


theorem Scheme.price (h : Design Y k G) (hr : r ∈ Icc k R) :
    ((shell r).card:ℝ) ≤ cost*R^10837 := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hr
  exact (shell_bound (h.ready.mono ha) (h.good r ha)).trans (mul_le_mul_of_nonneg_left (by gcongr) cost_nn)

theorem Scheme.sum (h : Design Y k G) (hx : X < bottom (R+1)) :
    ((large X).card:ℝ) ≤ bottom k + cost*R^10838 := by
  have he := (card_le_card (Rows5.cover k hx)).trans
    ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  rw [card_range] at he
  have ht : ((large X).card:ℝ) ≤ bottom k + ∑ r ∈ Icc k R, ((shell r).card:ℝ) := by
    exact_mod_cast he
  apply ht.trans
  apply add_le_add le_rfl
  apply (sum_le_sum fun r hr => Scheme.price h hr).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  have hu : ((R+1-k:ℕ):ℝ) ≤ R := by exact_mod_cast (show R+1-k ≤ R by have := h.ready.toSetUp.pos; omega)
  rw [show (R:ℝ)^10838 = R^10837*(R:ℝ) by rw [← pow_succ],← mul_assoc cost,mul_comm _ (R:ℝ)]
  exact mul_le_mul_of_nonneg_right hu (mul_nonneg cost_nn (pow_nonneg (Nat.cast_nonneg _) 10837))


theorem Scheme.power (h : Design Y k G) (hl : bottom R ≤ X) (hu : X < bottom (R+1))
    (hr : k ≤ R) (hc : bottom k + cost ≤ R) :
    (large X).card^1000 ≤ X^751 := by
  have hp := h.ready.toSetUp.pos.trans_le hr
  have hv : (1:ℝ) ≤ (R:ℝ)^10838 := one_le_pow₀ (by exact_mod_cast hp)
  have hs : ((large X).card:ℝ) ≤ R^10839 := by
    rw [pow_succ' (R:ℝ) 10838]
    apply (Scheme.sum h hu).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (le_trans zero_le_one hv))
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) hv) le_rfl
  have he : (large X).card ≤ R^10839 := by exact_mod_cast hs
  apply (Nat.pow_le_pow_left he 1000).trans
  apply le_trans _ (Nat.pow_le_pow_left ((bottom_low R).trans hl) 751)
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right hp (by decide)


theorem Scheme.exceptional (h : Design Y k G) :
    ∃ J ≥ bottom k, ∀ X ≥ J, (large X).card^1000 ≤ X^751 := by
  obtain ⟨l,hc⟩ := exists_nat_ge ((bottom k:ℝ)+cost)
  refine ⟨bottom (k+l),bottom_mono (Nat.le_add_right ..),fun X hx => ?_⟩
  obtain ⟨R,hr,hl,hu⟩ := greedy_step bottom bottom_ge hx
  exact Scheme.power h hl hu (by omega) (hc.trans (by exact_mod_cast (show l ≤ R by omega)))


theorem prime_criterion :
    ∃ J, ∀ X ≥ J, (#{n ∈ Ico J X | ¬GoalAt n ∧
      ¬∃ r, bottom r ≤ n ∧ n < bottom (r+1) ∧ Spike n r})^1000 ≤ X^751 := by
  obtain ⟨Y,k,G,h⟩ := Covariance.has_design
  obtain ⟨J,hj,he⟩ := Scheme.exceptional h
  refine ⟨J,fun X hx => ?_⟩
  apply le_trans _ (he X hx)
  apply Nat.pow_le_pow_left _ 1000
  apply card_le_card
  intro n hn
  obtain ⟨ht,hf,ha⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Ico.mp ht
  obtain ⟨r,hr,h₁,h₂⟩ := greedy_step bottom bottom_ge (hj.trans hl)
  exact mem_filter.mpr ⟨mem_range.mpr hu,r,h₁,h₂,hf,fun hs => ha ⟨r,h₁,h₂,hs⟩⟩

end
end Rows5


end A262954
