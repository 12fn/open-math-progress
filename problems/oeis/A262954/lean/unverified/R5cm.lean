import R5cl
open OMA.S_oeis_a262954
namespace A262954
namespace LastPair
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate factors)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s t L : ℕ} {S T d e : Finset ℕ}
variable {x y z u v : ℝ}
open Moments (seen)
open Rows5 (chain)
set_option exponentiation.threshold 4096

open Progressions (initial reach Can)
open Formula (Fence OK poly keep)
open Straight (w)
open Covariance (aggregate dev sign)
variable {G : Finset (Finset ℕ)} {A : ℝ} {b₀ : ℕ → ℝ}

variable {E : Finset (Finset ℕ)} {h : Bool} {f : ℕ → ℝ}

open RootMoment (drift interval drift_split recips_upper worst Grid price price_pos rare)
variable {R : ℕ}

def shell (r : ℕ) := {n ∈ range (base (r+1)) | Heavy n r}
def cost := RootMoment.price 3 + RootMoment.price 2

theorem cost_nn : 0 ≤ cost := add_nonneg (RootMoment.price_pos _).le (RootMoment.price_pos _).le

theorem shell_bound (hh : 2^843 ≤ r) (hz : 100000*D ≤ Real.log r) :
    ((shell r).card:ℝ) ≤ cost*r^485 := by
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hh
  have hs : shell r ⊆ bigSet r 140 150 ∪ bigSet r 176 209 := by
    intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    have ht := RootMoment.shell_high hh (mem_range.mp hn)
    have hu : n ∈ range (r^837) := mem_range.mpr (by omega)
    rw [mem_union]
    by_contra! h
    exact unheavy hr hz (le_of_not_gt fun h' => h.1 (mem_filter.mpr ⟨hu,h'⟩))
      (le_of_not_gt fun h' => h.2 (mem_filter.mpr ⟨hu,h'⟩)) he
  have ht : ((shell r).card:ℝ) ≤ ((bigSet r 140 150).card:ℝ) + (bigSet r 176 209).card := by
    exact_mod_cast (card_le_card hs).trans (card_union_le ..)
  rw [cost,add_mul]
  exact ht.trans (add_le_add
    (big_bound hr (s:=900) (k:=3) (by decide) (by decide) (by decide))
    (big_bound hr (s:=837) (k:=2) (by decide) (by decide) (by decide)))
def High (n : ℕ) := ∃ r, Linear.base r ≤ n ∧ n < Linear.base (r+1) ∧ Heavy n r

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
    ((shell r).card:ℝ) ≤ cost*R^485 := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hr
  exact (shell_bound (h.huge.trans ha) (h.ready.trans (Real.log_le_log
    (by exact_mod_cast h.pos) (by exact_mod_cast ha)))).trans
    (mul_le_mul_of_nonneg_left (by gcongr) cost_nn)

theorem Start.sum (h : Start k) (hx : X < Linear.base (R+1)) :
    ((large X).card:ℝ) ≤ Linear.base k + cost*R^486 := by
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
  rw [show (R:ℝ)^486 = R^485*(R:ℝ) by rw [← pow_succ],← mul_assoc cost,mul_comm _ (R:ℝ)]
  exact mul_le_mul_of_nonneg_right hu (mul_nonneg cost_nn (pow_nonneg (Nat.cast_nonneg _) 485))


theorem Start.power (h : Start k) (hl : Linear.base R ≤ X) (hu : X < Linear.base (R+1))
    (hr : k ≤ R) (hc : Linear.base k + cost ≤ R) :
    (large X).card^12 ≤ X^7 := by
  have hp := h.pos.trans_le hr
  have hv : (1:ℝ) ≤ (R:ℝ)^486 := one_le_pow₀ (by exact_mod_cast hp)
  have hs : ((large X).card:ℝ) ≤ R^487 := by
    rw [pow_succ' (R:ℝ) 486]
    apply (h.sum hu).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (le_trans zero_le_one hv))
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) hv) le_rfl
  have he : (large X).card ≤ R^487 := by exact_mod_cast hs
  apply (Nat.pow_le_pow_left he 12).trans
  apply le_trans _ (Nat.pow_le_pow_left ((base_pow R).trans hl) 7)
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right hp (by decide)

theorem exceptional : ∃ J, ∀ X ≥ J, (large X).card^12 ≤ X^7 := by
  obtain ⟨k,h⟩ := exists_start
  obtain ⟨l,hc⟩ := exists_nat_ge ((Linear.base k:ℝ)+cost)
  refine ⟨Linear.base (k+l),fun X hx => ?_⟩
  obtain ⟨R,hr,hl,hu⟩ := greedy_step Linear.base Linear.base_ge hx
  exact h.power hl hu (by omega) (hc.trans (by exact_mod_cast (show l ≤ R by omega)))

end
end LastPair




end A262954
