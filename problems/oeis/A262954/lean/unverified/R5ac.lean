import R5ab
open OMA.S_oeis_a262954
namespace A262954
namespace RootMoment
open Finset Sift SplitSieve
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P₀ Q U L d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}
variable {R j₁ j₂ : ℕ}
set_option exponentiation.threshold 2048

def High (n : ℕ) := ∃ r, Linear.base r ≤ n ∧ n < Linear.base (r+1) ∧ steep n r

def large (X : ℕ) := (range X).filter High

theorem base_mono : Monotone Linear.base := by
  intro a b h; unfold Linear.base; gcongr

theorem base_pow (r : ℕ) : r^836 ≤ Linear.base r := by
  rw [Linear.base,mul_pow,← pow_mul,show 209*4=836 by rfl]
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem cover (k : ℕ) (hx : X < Linear.base (R+1)) :
    large X ⊆ range (Linear.base k) ∪ (Icc k R).biUnion shell := by
  intro n hn
  obtain ⟨hn,r,ha,hb,he⟩ := mem_filter.mp hn
  rw [mem_union]
  rcases lt_or_ge r k with hr|hr
  · exact Or.inl (mem_range.mpr (hb.trans_le (base_mono hr)))
  have hu : r ≤ R := le_of_not_gt fun h =>
    (hx.trans_le (base_mono h)).not_ge (ha.trans (mem_range.mp hn).le)
  exact Or.inr (mem_biUnion.mpr ⟨r,mem_Icc.mpr ⟨hr,hu⟩,
    mem_filter.mpr ⟨mem_range.mpr hb,he⟩⟩)

structure Start (k : ℕ) : Prop where
  huge : 2^843 ≤ k
  ready : 100000*D ≤ Real.log k

theorem exists_start : ∃ k, Start k := by
  obtain ⟨k,hk⟩ := exists_nat_ge (Real.exp (100000*D))
  have he : Real.exp (100000*D) ≤ ↑(2^843+k:ℕ) :=
    hk.trans (by exact_mod_cast Nat.le_add_left k (2^843))
  have hl := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp] at hl
  exact ⟨_,Nat.le_add_right ..,hl⟩

theorem Start.pos (h : Start k) : 0 < k := lt_of_lt_of_le (by positivity) h.huge

theorem Start.price (h : Start k) (hr : r ∈ Icc k R) :
    ((shell r).card:ℝ) ≤ cost*R^495 := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hr
  exact (shell_bound (h.huge.trans ha) (h.ready.trans (Real.log_le_log
    (by exact_mod_cast h.pos) (by exact_mod_cast ha)))).trans
    (mul_le_mul_of_nonneg_left (by gcongr) cost_nn)

theorem Start.sum (h : Start k) (hx : X < Linear.base (R+1)) :
    ((large X).card:ℝ) ≤ Linear.base k + cost*R^496 := by
  have he := (card_le_card (cover k hx)).trans
    ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  rw [card_range] at he
  have ht : ((large X).card:ℝ) ≤ Linear.base k + ∑ r ∈ Icc k R, ((shell r).card:ℝ) := by
    exact_mod_cast he
  apply ht.trans
  apply add_le_add le_rfl
  apply (sum_le_sum fun r hr => h.price hr).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  have hu : ((R+1-k:ℕ):ℝ) ≤ R := by exact_mod_cast (show R+1-k ≤ R by have := h.pos; omega)
  rw [show (R:ℝ)^496 = R^495*(R:ℝ) by rw [← pow_succ],← mul_assoc cost,mul_comm _ (R:ℝ)]
  exact mul_le_mul_of_nonneg_right hu (mul_nonneg cost_nn (pow_nonneg (Nat.cast_nonneg _) 495))


theorem Start.power (h : Start k) (hl : Linear.base R ≤ X) (hu : X < Linear.base (R+1))
    (hr : k ≤ R) (hc : Linear.base k + cost ≤ R) :
    (large X).card^5 ≤ X^3 := by
  have hp := h.pos.trans_le hr
  have hv : (1:ℝ) ≤ (R:ℝ)^496 := one_le_pow₀ (by exact_mod_cast hp)
  have hs : ((large X).card:ℝ) ≤ R^497 := by
    rw [pow_succ' (R:ℝ) 496]
    apply (h.sum hu).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (le_trans zero_le_one hv))
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) hv) le_rfl
  have he : (large X).card ≤ R^497 := by exact_mod_cast hs
  apply (Nat.pow_le_pow_left he 5).trans
  apply le_trans _ (Nat.pow_le_pow_left ((base_pow R).trans hl) 3)
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right hp (by decide)

theorem exceptional : ∃ J, ∀ X ≥ J, (large X).card^5 ≤ X^3 := by
  obtain ⟨k,h⟩ := exists_start
  obtain ⟨l,hc⟩ := exists_nat_ge ((Linear.base k:ℝ)+cost)
  refine ⟨Linear.base (k+l),fun X hx => ?_⟩
  obtain ⟨R,hr,hl,hu⟩ := greedy_step Linear.base Linear.base_ge hx
  exact h.power hl hu (by omega) (hc.trans (by exact_mod_cast (show l ≤ R by omega)))

end
end RootMoment



end A262954
