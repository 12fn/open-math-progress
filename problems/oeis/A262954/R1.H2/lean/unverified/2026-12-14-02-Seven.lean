import SitesEnd
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

theorem alt (k : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (ha : ∀ i, f (i+1) ≤ f i) :
    0 ≤ ∑ i ∈ range k, (-1:ℝ)^i*f i ∧ (∑ i ∈ range k, (-1:ℝ)^i*f i) ≤ f 0 := by
  induction k generalizing f with
  | zero => simp [hf]
  | succ k ih =>
    have hh := ih (fun i => f (i+1)) (fun i => hf _) (fun i => ha _)
    rw [sum_range_succ']
    simp only [pow_succ,mul_neg_one,neg_mul,sum_neg_distrib,pow_zero,one_mul]
    constructor <;> linarith only [hh,ha 0]

def seven (n c d k : ℕ) (w : ℕ → ℝ) :=
  share c n d*w 0 - ∑ i ∈ range k, (-1:ℝ)^i*(w (i+1)*(Local.ratio n 7 (i+1):ℝ))

theorem seven_bounds (n c d k : ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0≤w i)
    (ha : ∀ i, w (i+1)≤w i) :
    3/14*w 0 ≤ seven n c d k w ∧ seven n c d k w ≤ w 0 := by
  have hp (i) : 0 ≤ (Local.ratio n 7 i:ℝ) := by unfold Local.ratio; positivity
  have hl (i) : (Local.ratio n 7 (i+1):ℝ) ≤ Local.ratio n 7 i := by
    exact_mod_cast Local.ratio_anti (by decide : Nat.Prime 7) n i
  have hh := alt k (fun i => w (i+1)*(Local.ratio n 7 (i+1):ℝ))
    (fun i => mul_nonneg (hw _) (hp _))
    (fun i => mul_le_mul (ha _) (hl _) (hp _) (hw _))
  have hr : (Local.ratio n 7 1:ℝ) ≤ 2/7 := by
    unfold Local.ratio
    push_cast
    rw [pow_one]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast SplitSieve.bad_roots (by decide : Nat.Prime 7) (by decide) n) (by norm_num)
  have hu := mul_le_mul (ha 0) hr (hp _) (hw _)
  have h₁ := mul_le_mul_of_nonneg_right (share_bounds c n d).1 (hw 0)
  have h₂ := mul_le_mul_of_nonneg_right (share_bounds c n d).2 (hw 0)
  unfold seven
  constructor <;> linarith only [hh,hu,h₁,h₂]

end
end A262954.Wide
