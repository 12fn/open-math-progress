import R6ai
open OMA.S_oeis_a262954
namespace A262954
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}
open DivSum (chi sigma)
variable {c : ℕ}
open MainWeight (roughSet repeated mem_rough mem_repeated lossFactor Fine)
open Bands (leftEnd rightEnd)
open MainWeight (root)
variable {R M A l : ℕ}
open Bands (overlap covers one_overlap)
open DivSum (eligible total)
open Bands (freq modSet)
open MainWeight (cap)

def budget (K s j : ℕ) := 2^(240*j+124+s+2) * cap K
def start (H m K s j : ℕ) := H/(m*budget K s j)

def Bias (c n H j K s : ℕ) := ∃ X, inside (8*n+1) X ∧
  ∃ m ≤ cutoff j^(4*s), smooth (cutoff j) m ∧ ∃ r < m,
    start H m K s j < X ∧ H/(m:ℚ) / 2^(240*j+124+s+1) <
    |∑ d ∈ modSet (cutoff j) (start H m K s j) X, term c n H m r d|

theorem start_bound (hm : 0 < m) (s j H K : ℕ) :
    2*((start H m K s j:ℚ)*cap K) ≤ H/(m:ℚ) / 2^(240*j+124+s+1) := by
  have hh : (start H m K s j:ℚ)*(m*↑(budget K s j)) ≤ H := by
    exact_mod_cast Nat.div_mul_le_self H (m*budget K s j)
  rw [budget,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ _ (240*j+124+s+1)] at hh
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  exact (le_of_eq (by ring)).trans hh

set_option maxHeartbeats 500000 in
theorem panel_bias (g : Base n H j K s) (hg : Fine K (cutoff j)) (hc : c=1 ∨ c=2)
    (hp : Panel c n (cutoff j) R h) (hh : tol s ≤ h) (hf : ¬GoalAt n) :
    Bias c n H j K s := by
  obtain ⟨X,hx,m,hm,hm',r,hr,hv⟩ := force_row g hc hp hh hf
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
end Joint

end A262954
