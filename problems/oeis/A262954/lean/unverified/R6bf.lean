import R6be
open OMA.S_oeis_a262954
namespace A262954
namespace Flex
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {u w c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)

structure Enough (u w K s : ℕ) : Prop where
  le : w ≤ s
  size : 120*2^(256+u+1)+124 ≤ w
  rich : s+(K+2)+124 ≤ (256+u)*w

theorem q_bound (hh : 0 < H) (hu : 8*n+1 ≤ Z^K) (hz : 1 < Z)
    (hg : flat H Z (4*w) (weightFun c n Z X s) (Bands.small j)) :
    |modelQ c n Z X| ≤ 2^K+1 := by
  have hv := hg 1 (Nat.one_le_pow _ _ (by omega)) (fun p hp h => (hp.not_dvd_one h).elim)
    0 (by decide)
  have hl : line H 1 0 = range H := by ext; simp [line,Nat.mod_one]
  unfold weightFun contrast at hv
  rw [hl,← mul_sum,abs_mul,abs_of_pos (by positivity : (0:ℚ)<2^s),
    sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,Nat.cast_one,div_one] at hv
  have h₁ := (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2))).trans
    (hv.trans (mul_le_of_le_one_right (by positivity) (small_le j)))
  have h₂ := size_obs hu hz c X H
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < H)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) H),← abs_mul,abs_le]
  rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) H)]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]

theorem weight_bound (hh : 0 < H) (hu : 8*n+1 ≤ Z^K) (hz : 1 < Z)
    (hg : flat H Z (4*w) (weightFun c n Z X s) (Bands.small j)) (i : ℕ) :
    |weightFun c n Z X s i| ≤ 2^(s+(K+2)) := by
  rw [weightFun,contrast,abs_mul,abs_of_pos (by positivity : (0:ℚ) < 2^s),pow_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [pow_add]
  exact (abs_sub ..).trans (by
    linarith only [obs_le hz hu c X i,q_bound hh hu hz hg,one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n:=K)])
theorem flat_bound (e : Enough u w K s) (g : Base n H j K s)
    (hg : flat H (cutoff j) (4*w) (weightFun c n (cutoff j) X s) (Bands.small j)) :
    |((∑ i ∈ pool n H (cutoff j), weightFun c n (cutoff j) X s i:ℚ):ℝ)| ≤
      ((pool n H (cutoff j)).card:ℝ)/8 := by
  have h₁ := multi_flat (by unfold Bands.small; positivity)
    (by positivity : (0:ℚ) ≤ 2^(s+(K+2))) (fun i _ => weight_bound g.len g.roof
      (cutoff_le j) hg i) hg ((Nat.pow_le_pow_right (Nat.zero_lt_of_lt (cutoff_le j))
        (by have := e.le;omega)).trans g.room) e.size n
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (amount_flat n e.rich)
    (Nat.cast_nonneg H))
  have h₃ := MainWeight.count_half n j g.room'
  rw [← mul_assoc] at h₂
  unfold pool at *
  have hv := h₂.trans (mul_le_mul_of_nonneg_right h₃ (by positivity))
  have he := (Rat.cast_le (K:=ℝ)).mpr hv
  rw [Rat.cast_abs] at he
  apply he.trans
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) (candidates n H (primesTo (cutoff j))).card]

end
end Flex

namespace Flex
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {u w c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
theorem forceT (e : Enough u w K s) (g : Base n H j K s) (hc : c=1 ∨ c=2)
    (hp : PanelT c n (cutoff j) R h) (hh : tol s ≤ h) (hf : ¬GoalAt n) :
    ∃ X, fits (8*n+1) X ∧ ∃ m ≤ cutoff j^(4*w), smooth (cutoff j) m ∧
      ∃ r < m, H/(m:ℚ)*Bands.small j <
        |∑ i ∈ line H m r, weightFun c n (cutoff j) X s i| := by
  obtain ⟨X,hx,hl⟩ := panelT_low hc g.space g.roof (cutoff_le j) hp hh g.wide g.enough hf
  refine ⟨X,hx,?_⟩
  by_contra! hg
  have hv := flat_bound e g hg
  rw [contrast_sum (MainWeight.size_of_gap (cutoff_le j) g.space)] at hv
  have ht : 0 < ((pool n H (cutoff j)).card:ℝ) := by
    have := g.enough
    have h : 0 < (pool n H (cutoff j)).card*tol s := by linarith
    exact pos_of_mul_pos_left h (tol_pos s).le
  have he := mul_lt_mul_of_pos_left hl (by positivity : (0:ℝ) < 2^s)
  have hu : (2:ℝ)^s*((pool n H (cutoff j)).card*(tol s/4)) =
      ((pool n H (cutoff j)).card:ℝ)/4 := by unfold tol; field_simp
  linarith only [he,hu,(abs_le.mp hv).1,ht]

def Spike (c n H j K s w : ℕ) := ∃ X, fits (8*n+1) X ∧
  ∃ m ≤ cutoff j^(4*w), smooth (cutoff j) m ∧ ∃ r < m,
    start H m K s j < X ∧ H/(m:ℚ) / 2^(240*j+124+s+1) <
    |∑ d ∈ modSet (cutoff j) (start H m K s j) X, term c n H m r d|

set_option maxHeartbeats 500000 in
theorem panelT_bias (e : Enough u w K s) (g : Base n H j K s) (hg : Fine K (cutoff j)) (hc : c=1 ∨ c=2)
    (hp : PanelT c n (cutoff j) R h) (hh : tol s ≤ h) (hf : ¬GoalAt n) :
    Spike c n H j K s w := by
  obtain ⟨X,hx,m,hm,hm',r,hr,hv⟩ := forceT e g hc hp hh hf
  rw [row_eq (MainWeight.size_of_gap hg.1 g.space) hg.1,abs_mul,
    abs_of_pos (by positivity : (0:ℚ)<2^s)] at hv
  let δ := H/(m:ℚ) / 2^(240*j+124+s+1)
  have h₁ : 2*δ < |∑ d ∈ modSet (cutoff j) 0 X, term c n H m r d| := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℚ) ≤ 2^s)
    apply lt_of_eq_of_lt _ hv
    unfold δ Bands.small
    rw [pow_succ,pow_add]
    field_simp
  let W := start H m K s j
  have hb (Y : ℕ) (ha : Y ≤ X) (hb : Y ≤ W) :
      |∑ d ∈ modSet (cutoff j) 0 Y, term c n H m r d| ≤ δ := by
    apply (early hg g.roof (ha.trans (hx.le.trans g.roof)) hm' hr H c).trans
    apply le_trans _ (start_bound (show 0 < m by omega) s j H K)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hb) (Nat.cast_nonneg _)) (by norm_num)
  have hδ : 0 ≤ δ := by unfold δ;positivity
  have hw : W < X := lt_of_not_ge fun he => by linarith only [hb X le_rfl he,h₁,hδ]
  refine ⟨X,hx,m,hm,hm',r,hr,hw,?_⟩
  rw [split_row _ _ _ _ _ _ hw.le] at h₁
  have h₂ := h₁.trans_le (abs_add_le ..)
  exact lt_of_not_ge fun h => by linarith only [h,h₂,hb W hw.le le_rfl]


end
end Flex


end A262954
