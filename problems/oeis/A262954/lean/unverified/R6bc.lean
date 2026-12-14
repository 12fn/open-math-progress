import R6bb
open OMA.S_oeis_a262954
namespace A262954
namespace Central
open Finset Sift SplitSieve Bilinear Straight Joint
open RootMoment (drift bias)
open MainWeight (root Fine)
open Bands (span' threshold)
open scoped Classical
noncomputable section
variable {P S B T : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A b c l N U J : ℕ}
variable {u v t h δ : ℝ}
open Bands (modSet leftEnd rightEnd)
open MainWeight (cap)

def adjacent (n X : ℕ) := upper (index n) ≤ X ∧ X ≤ 4*root n ∧ X ≤ 8*n+1

theorem adjacent.le (hh : adjacent n X) : X ≤ 8*n+1 := hh.2.2

structure Centered (c n Z R : ℕ) (h : ℝ) : Prop where
  pos : 0 < R
  spec : ∀ A i : ℕ, i < A →
    adjacent n (leftEnd R A i) ∧ adjacent n (rightEnd (8*n+1) R A i) ∧
    h ≤ pred c n Z (leftEnd R A i) + pred c n Z (rightEnd (8*n+1) R A i)

theorem panelT_low (hc : c=1 ∨ c=2) (hn : (4*(Z*H))^4 ≤ n)
    (hu : 8*n+1 ≤ Z^K) (hz : 1 < Z) (hp : Centered c n Z R h) (hh : tol s ≤ h)
    (ha : fan K s ≤ Z) (hs : 32 ≤ (pool n H Z).card*tol s) (hf : ¬ GoalAt n) :
    ∃ X, adjacent n X ∧
      totalAt c n Z H X < (pool n H Z).card*(pred c n Z X - tol s/4) := by
  by_contra! h₀
  let A := fan K s
  have h₁ := paired_upper hc hn hu hz hp.pos (fan_pos K s) ha hf
  have h₂ (k) (hk : k ∈ range A) :
      (pool n H Z).card*(tol s/2) ≤ totalAt c n Z H (leftEnd R A k) +
        totalAt c n Z H (rightEnd (8*n+1) R A k) := by
    obtain ⟨h₃,h₄,h₅⟩ := hp.spec A k (mem_range.mp hk)
    apply le_trans _ (add_le_add (h₀ _ h₃) (h₀ _ h₄))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hh,h₅]) (by positivity)
  have hh' := (sum_le_sum h₂).trans h₁
  rw [sum_const,card_range,nsmul_eq_mul] at hh'
  exact (gap_numeric hs K).not_ge hh'

theorem forceT (g : Base n H j K s) (hc : c=1 ∨ c=2)
    (hp : Centered c n (cutoff j) R h) (hh : tol s ≤ h) (hf : ¬GoalAt n) :
    ∃ X, adjacent n X ∧ ∃ m ≤ cutoff j^(4*s), smooth (cutoff j) m ∧
      ∃ r < m, H/(m:ℚ)*Bands.small j <
        |∑ i ∈ line H m r, weightFun c n (cutoff j) X s i| := by
  obtain ⟨X,hx,hl⟩ := panelT_low hc g.space g.roof (cutoff_le j) hp hh g.wide g.enough hf
  refine ⟨X,hx,?_⟩
  by_contra! hg
  have hv := g.flat_bound hg
  rw [contrast_sum (MainWeight.size_of_gap (cutoff_le j) g.space)] at hv
  have ht : 0 < ((pool n H (cutoff j)).card:ℝ) := by
    have := g.enough
    have h : 0 < (pool n H (cutoff j)).card*tol s := by linarith
    exact pos_of_mul_pos_left h (tol_pos s).le
  have he := mul_lt_mul_of_pos_left hl (by positivity : (0:ℝ) < 2^s)
  have hu : (2:ℝ)^s*((pool n H (cutoff j)).card*(tol s/4)) =
      ((pool n H (cutoff j)).card:ℝ)/4 := by unfold tol; field_simp
  linarith only [he,hu,(abs_le.mp hv).1,ht]

def Spike (c n H j K s : ℕ) := ∃ X, adjacent n X ∧
  ∃ m ≤ cutoff j^(4*s), smooth (cutoff j) m ∧ ∃ r < m,
    start H m K s j < X ∧ H/(m:ℚ) / 2^(240*j+124+s+1) <
    |∑ d ∈ modSet (cutoff j) (start H m K s j) X, term c n H m r d|

set_option maxHeartbeats 500000 in
theorem panelT_bias (g : Base n H j K s) (hg : Fine K (cutoff j)) (hc : c=1 ∨ c=2)
    (hp : Centered c n (cutoff j) R h) (hh : tol s ≤ h) (hf : ¬GoalAt n) :
    Spike c n H j K s := by
  obtain ⟨X,hx,m,hm,hm',r,hr,hv⟩ := forceT g hc hp hh hf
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
end Central

end A262954
