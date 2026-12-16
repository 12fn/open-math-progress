import BoxDecay
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (single_coord shifted_coord coord_shift)
variable {f : ℕ → ℝ}

theorem drop_pow (hH : 0<H) (hs : s≤W) (hj : 8*j*W≤H) (n : ℕ) :
    Poly n H (j-1) (2*j*(W/(H:ℝ))) (fun i => coord n H (s+i)^j - coord n H i^j) := by
  induction j with
  | zero =>
    simp only [pow_zero,sub_self,Nat.cast_zero,mul_zero,zero_mul]
    exact Majority.Poly.const (by simp)
  | succ j ih =>
    have hk : 8*j*W ≤ H := le_trans
      (Nat.mul_le_mul_right W (Nat.mul_le_mul_left 8 (Nat.le_succ _))) hj
    by_cases hj' : j=0
    · subst j
      simp only [Nat.zero_add,pow_one,coord_shift,add_sub_cancel_left]
      apply Majority.Poly.const
      rw [abs_of_nonneg (by positivity)]
      push_cast
      linarith [show s/(H:ℝ) ≤ W/(H:ℝ) by gcongr,show (0:ℝ)≤W/(H:ℝ) by positivity]
    have he (i) : coord n H (s+i)^(j+1) - coord n H i^(j+1) =
        (coord n H (s+i)^j - coord n H i^j)*coord n H (s+i) +
          s/(H:ℝ)*coord n H i^j := by rw [coord_shift];ring
    simp_rw [he]
    have ha := (ih hk).mul (shifted_coord n H s)
    have hb := (Majority.Poly.single (n:=n) (H:=H) j (s/(H:ℝ))).up (le_refl j)
      (abs_of_nonneg (by positivity)).le
    have ha' := ha.up (show j-1+1 ≤ j by omega) (le_refl _)
    apply (ha'.add hb).up (by omega)
    have hh : (8:ℝ)*j*(W/(H:ℝ)) ≤ 1 := by
      rw [← mul_div_assoc,div_le_one (by positivity)]
      exact_mod_cast hk
    have hw : s/(H:ℝ) ≤ W/(H:ℝ) := by gcongr
    push_cast
    nlinarith only [hw,mul_le_mul_of_nonneg_right hh (show 0≤ s/(H:ℝ) by positivity),
      show (0:ℝ)≤ s/(H:ℝ) by positivity]

theorem drop_poly (hf : Poly n H j u f) (hH : 0<H) (hs : s≤W) (hj : 8*j*W≤H) :
    Poly n H (j-1) (u/4) (fun i => f (s+i)-f i) := by
  induction hf with
  | single k a =>
    simp_rw [← mul_sub]
    have he := (Majority.Poly.const (n:=n) (H:=H) (j:=0) (le_refl |a|)).mul (drop_pow hH hs hj n)
    apply he.up (by omega)
    have hh : (2:ℝ)*k*(W/(H:ℝ)) ≤ 1/4 := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [show (8:ℝ)*k*W ≤ H by exact_mod_cast hj]
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq (by ring)
  | @add f g k u v _ _ ih ig =>
    simp_rw [add_sub_add_comm (f _) (g _),add_div]
    exact (ih hj).add (ig hj)
  | up _ h₁ h₂ ih =>
    exact (ih ((Nat.mul_le_mul_right W (Nat.mul_le_mul_left 8 h₁)).trans hj)).up (by omega)
      (div_le_div_of_nonneg_right h₂ (by norm_num))

end
end A262954.Window
