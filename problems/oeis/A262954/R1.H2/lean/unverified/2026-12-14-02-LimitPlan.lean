import CapPlan
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}

theorem LargeAt.price (g : LargeAt n w) : limit n ≤ (2:ℝ)^(40*w) := by
  have hw := g.wide
  have hb := g.high
  have hx : (bits n:ℝ) ≤ 2^w := by exact_mod_cast hb
  have ht : 4*(Nat.log 2 (bits n):ℝ)+54 ≤ 2^(w+6) := by
    have h : 4*Nat.log 2 (bits n)+54 ≤ 2^(w+6) := by
      rw [pow_add]
      have h₁ := Nat.log_le_self 2 (bits n)
      have h₂ : 0<2^w := by positivity
      omega
    exact_mod_cast h
  have hy : (bits n:ℝ)+2 ≤ 2^(w+6) := by
    have h : bits n+2 ≤ 2^(w+6) := by
      rw [pow_add]
      have h₂ : 0<2^w := by positivity
      omega
    exact_mod_cast h
  rw [limit,cost]
  calc
    _ ≤ (2:ℝ)^70*((2^(w+6))^14*(2^(w+6))^8)*(2^16*2^w) := by gcongr <;> norm_num
    _ ≤ _ := by
      simp only [← pow_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem LargeAt.threshold (g : LargeAt n w) : limit n ≤ (2:ℝ)^(64*w)*scaleUp w := by
  apply g.price.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (seed_floor g.wide) (by positivity))
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem LargeAt.hgt (g : LargeAt n w) : n < (3*height n)^4 := by
  apply (Wide.grid_large n).trans_le
  apply Nat.pow_le_pow_left
  rw [show 3072*bits n*Wide.grid n = 3*(1024*bits n*Wide.grid n) by ring]
  exact Nat.mul_le_mul_left _ (Wide.grid_bound g.grid)

theorem LargeAt.spare (g : LargeAt n w) : 2^(6200+160*w)<n := by
  have hl := g.linear
  have hw := g.wide
  apply Nat.lt_of_mul_lt_mul_left (a:=32)
  apply lt_of_lt_of_le _ g.lower
  rw [show (32:ℕ)=2^5 by decide,← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

end
end A262954.Window
