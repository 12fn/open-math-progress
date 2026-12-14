import R5aq
open OMA.S_oeis_a262954
namespace A262954
namespace Calibrated
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V : ℕ} {S T d : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
variable {F : Pattern} {r₁ r₂ E₁ E₂ : ℝ}
open Linear (level)
variable {J : ℕ} {L : LocalWeights}
open Progressions (Plan Can Test reach initial factor quota prediction)
open RootMoment (drift interval slice recips)
set_option exponentiation.threshold 65000
set_option maxRecDepth 4000
variable {R : ℕ}
open RootMoment (drift_split recips_upper worst)

def shell (r : ℕ) := (range (bottom (r+1))).filter fun n => ¬Quiet n r

theorem shell_picks (hg : Strong Y r) : shell r ⊆ useful.biUnion (spikes r) := by
  intro n hn
  rw [shell,mem_filter] at hn
  have hh := hg.upper (mem_range.mp hn.1)
  rw [mem_biUnion]
  by_contra! ht
  refine hn.2 ?_
  intro j hj
  exact le_of_not_gt fun ha => ht j hj (mem_filter.mpr ⟨mem_range.mpr (by omega),ha⟩)

def cost := ∑ j ∈ useful, tariff (order j)

theorem cost_nn : 0 ≤ cost := sum_nonneg fun _ _ => (tariff_pos _).le

theorem shell_bound (hg : Strong Y r) : ((shell r).card:ℝ) ≤ cost*r^10812 := by
  have ht := (card_le_card (shell_picks hg)).trans card_biUnion_le
  have he : ((shell r).card:ℝ) ≤ ∑ j ∈ useful, ((spikes r j).card:ℝ) := by exact_mod_cast ht
  rw [cost,sum_mul]
  exact he.trans (sum_le_sum fun j hj => spikes_small hg.toSetUp.pos hj)

def High (n : ℕ) := ∃ r, bottom r ≤ n ∧ n < bottom (r+1) ∧ ¬Quiet n r

def large (X : ℕ) := (range X).filter High

theorem bottom_low (r : ℕ) : r^14440 ≤ bottom r := by
  rw [bottom_pow]; exact Nat.le_mul_of_pos_left _ (by decide)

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
    mem_filter.mpr ⟨mem_range.mpr hb,he⟩⟩)


theorem Strong.price (h : Strong Y k) (hr : r ∈ Icc k R) :
    ((shell r).card:ℝ) ≤ cost*R^10812 := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hr
  exact (shell_bound (h.mono ha)).trans (mul_le_mul_of_nonneg_left (by gcongr) cost_nn)

theorem Strong.sum (h : Strong Y k) (hx : X < bottom (R+1)) :
    ((large X).card:ℝ) ≤ bottom k + cost*R^10813 := by
  have he := (card_le_card (Calibrated.cover k hx)).trans
    ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  rw [card_range] at he
  have ht : ((large X).card:ℝ) ≤ bottom k + ∑ r ∈ Icc k R, ((shell r).card:ℝ) := by
    exact_mod_cast he
  apply ht.trans
  apply add_le_add le_rfl
  apply (sum_le_sum fun r hr => h.price hr).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  have hu : ((R+1-k:ℕ):ℝ) ≤ R := by exact_mod_cast (show R+1-k ≤ R by have := h.toSetUp.pos; omega)
  rw [show (R:ℝ)^10813 = R^10812*(R:ℝ) by rw [← pow_succ],← mul_assoc cost,mul_comm _ (R:ℝ)]
  exact mul_le_mul_of_nonneg_right hu (mul_nonneg cost_nn (pow_nonneg (Nat.cast_nonneg _) 10812))


theorem Strong.power (h : Strong Y k) (hl : bottom R ≤ X) (hu : X < bottom (R+1))
    (hr : k ≤ R) (hc : bottom k + cost ≤ R) :
    (large X).card^4 ≤ X^3 := by
  have hp := h.toSetUp.pos.trans_le hr
  have hv : (1:ℝ) ≤ (R:ℝ)^10813 := one_le_pow₀ (by exact_mod_cast hp)
  have hs : ((large X).card:ℝ) ≤ R^10814 := by
    rw [pow_succ' (R:ℝ) 10813]
    apply (h.sum hu).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (le_trans zero_le_one hv))
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) hv) le_rfl
  have he : (large X).card ≤ R^10814 := by exact_mod_cast hs
  apply (Nat.pow_le_pow_left he 4).trans
  apply le_trans _ (Nat.pow_le_pow_left ((bottom_low R).trans hl) 3)
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right hp (by decide)

theorem exceptional : ∃ J, ∀ X ≥ J, (large X).card^4 ≤ X^3 := by
  obtain ⟨Y,k,h⟩ := strong_start
  obtain ⟨l,hc⟩ := exists_nat_ge ((bottom k:ℝ)+cost)
  refine ⟨bottom (k+l),fun X hx => ?_⟩
  obtain ⟨R,hr,hl,hu⟩ := greedy_step bottom bottom_ge hx
  exact h.power hl hu (by omega) (hc.trans (by exact_mod_cast (show l ≤ R by omega)))

end
end Calibrated




end A262954
