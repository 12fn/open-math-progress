import WideDE
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

variable {P : ℕ → ℝ}
def grid (n : ℕ) := max 1 (height n/(1024*bits n))
def order (n : ℕ) := if grid n=1 then 0 else 512*bits n
def length (n : ℕ) := height n - order n*grid n
def sample (n c : ℕ) (P : ℕ → ℝ) :=
  smear (grid n) (length n) (order n)
    (mask P (kept c n (height n) (spanT n) (12*bits n) (grid n))) 0

theorem grid_pos (n : ℕ) : 1 ≤ grid n := le_max_left 1 _

theorem grid_large (n : ℕ) : n < (3072*bits n*grid n)^4 := by
  have hp := grid_pos n
  have hb : 0<bits n := Nat.succ_pos _
  have h₁ := Nat.lt_mul_div_succ (height n) (by positivity : 0<1024*bits n)
  have h₂ : height n/(1024*bits n) ≤ grid n := le_max_right _ _
  have h₃ : height n+1 ≤ 1024*bits n*(2*grid n) :=
    Nat.le_trans (show height n+1 ≤ _ from h₁) (Nat.mul_le_mul_left _ (by omega))
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,← Nat.sqrt_lt',← Nat.sqrt_lt']
  rw [show 1024*bits n*(2*grid n) = 2*(1024*bits n*grid n) by ring] at h₃
  rw [show 3072*bits n*grid n = 3*(1024*bits n*grid n) by ring]
  unfold height at h₃
  omega

theorem grid_bound (hg : grid n ≠ 1) : 1024*bits n*grid n ≤ height n := by
  have hv : 1≤height n/(1024*bits n) := le_of_not_gt fun h => hg (max_eq_left h.le)
  rw [grid,max_eq_right hv,mul_comm]
  exact Nat.div_mul_le_self ..

theorem length_large (n : ℕ) : height n ≤ 2*length n := by
  unfold length order
  split
  · omega
  · rename_i h
    have hh := grid_bound h
    rw [mul_assoc] at hh
    rw [mul_assoc]
    omega

theorem total (n : ℕ) : length n + order n*grid n = height n := by
  apply Nat.sub_add_cancel
  unfold order
  split
  · simp
  · rename_i h
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 512≤1024)))
      (grid_bound h)

theorem tiny (hn : 40000000<n) (hr : uniqueAt n (height n) r)
    (hc : c=1 ∨ c=2) (hP : Poly 1 (height n) j u P) (hj : j ≤ bits n) (hf : P r = 0) :
    ‖sample n c P‖ ≤ u/(↑(8*n+1:ℕ):ℝ) := by
  have hb := mul_le_mul_of_nonneg_left (accurate hn
    (show length n ≤ height n by unfold length;omega)) hP.nn
  rw [mul_one_div] at hb
  apply le_trans _ hb
  by_cases h : grid n = 1
  · have hh (i) (hi : i<height n) :
        ‖mask P (kept c n (height n) (spanT n) (12*bits n) 1) i‖ ≤
        u*tax (8*n+1) (12*bits n) := by
      have ho := mask_small (setup hn) hr hf hP hc hi (12*bits n)
      have h₁ := ribbon (setup hn) hi c (12*bits n) 1
      rw [show layer (highBand 1) c n (height n) (spanT n) (12*bits n) i = 0 by
        simp [layer,chan,tone,narrow],add_zero] at h₁
      rw [mask,h₁] at ho
      exact ho
    have ho : order n=0 := if_pos h
    have hl := total n
    rw [sample,h,ho]
    apply (smear_norm hh (by decide : 0<1) (by omega : 0+length n+0*1≤height n)).trans
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hP.nn
    apply le_add_of_nonneg_right
    unfold toll price
    positivity
  have h₁ : 8*(j+4*N (12*bits n))*grid n ≤ height n := by
    have hp : 1≤bits n := Nat.succ_pos _
    exact le_trans (Nat.mul_le_mul_right _ (by unfold N;omega)) (grid_bound h)
  have ha := (total n).le
  unfold sample
  rw [order,if_neg h]
  rw [order,if_neg h] at ha
  exact masked_le (setup hn) hr hf hP hc (grid_pos n) h₁ ha

end
end A262954.Wide
