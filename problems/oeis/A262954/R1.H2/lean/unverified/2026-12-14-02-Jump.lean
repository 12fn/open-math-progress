import Basis
namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

variable {f g : ℕ → ℝ}

theorem coord_le (hi : i<H) : |coord n H i| ≤ 1 := by
  have hh : 0<H := by omega
  rw [coord,abs_of_nonneg (by positivity),div_le_one (by positivity)]
  exact_mod_cast (show point n i ≤ 2*H by unfold point phase;split <;> omega)

theorem Poly.le (hf : Poly n H j u f) (hi : i<H) : |f i| ≤ u := by
  induction hf with
  | single k a =>
    rw [abs_mul,abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (coord_le hi))
  | add _ _ ih ig => exact (abs_add_le ..).trans (add_le_add ih ig)
  | up _ _ h ih => exact ih.trans h

theorem coord_shift (n H i s : ℕ) :
    coord n H (s+i) = coord n H i + s/(H:ℝ) := by
  unfold coord point
  push_cast
  by_cases hH : H=0
  · simp [hH]
  field_simp
  ring

theorem single_coord (n H : ℕ) : Poly n H 1 1 (coord n H) := by
  simpa using Poly.single (n:=n) (H:=H) 1 1

theorem shifted_coord (n H s : ℕ) : Poly n H 1 (1+s/(H:ℝ)) (fun i => coord n H (s+i)) := by
  simp_rw [coord_shift]
  exact (single_coord n H).add (Poly.const (by rw [abs_of_nonneg (by positivity)]))

theorem jump_pow (hH : 0<H) (hs : s≤W) (hj : 8*j*W≤H) (n : ℕ) :
    Poly n H j (2*j*(W/(H:ℝ))) (fun i => coord n H (s+i)^j - coord n H i^j) := by
  induction j with
  | zero =>
    simp only [pow_zero,sub_self,Nat.cast_zero,mul_zero,zero_mul]
    exact Poly.const (by simp)
  | succ j ih =>
    have hk : 8*j*W ≤ H := le_trans
      (Nat.mul_le_mul_right W (Nat.mul_le_mul_left 8 (Nat.le_succ _))) hj
    have he (i) : coord n H (s+i)^(j+1) - coord n H i^(j+1) =
        (coord n H (s+i)^j - coord n H i^j)*coord n H (s+i) +
          s/(H:ℝ)*coord n H i^j := by rw [coord_shift];ring
    simp_rw [he]
    have ha := (ih hk).mul (shifted_coord n H s)
    have hb := (Poly.single (n:=n) (H:=H) j (s/(H:ℝ))).up (Nat.le_succ _)
      (abs_of_nonneg (by positivity)).le
    apply (ha.add hb).up le_rfl
    have hh : (8:ℝ)*j*(W/(H:ℝ)) ≤ 1 := by
      rw [← mul_div_assoc,div_le_one (by positivity)]
      exact_mod_cast hk
    have hw : s/(H:ℝ) ≤ W/(H:ℝ) := by gcongr
    push_cast
    nlinarith only [hw,mul_le_mul_of_nonneg_right hh (show 0≤ s/(H:ℝ) by positivity),
      show (0:ℝ)≤ s/(H:ℝ) by positivity]

theorem Poly.jump (hf : Poly n H j u f) (hH : 0<H) (hs : s≤W) (hj : 8*j*W≤H) :
    Poly n H j (u/4) (fun i => f (s+i)-f i) := by
  induction hf with
  | single k a =>
    simp_rw [← mul_sub]
    have he := (Poly.const (n:=n) (H:=H) (j:=0) (le_refl |a|)).mul (jump_pow hH hs hj n)
    apply he.up (by omega)
    have hh : (2:ℝ)*k*(W/(H:ℝ)) ≤ 1/4 := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [show (8:ℝ)*k*W ≤ H by exact_mod_cast hj]
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq (by ring)
  | @add f g k u v _ _ ih ig =>
    simp_rw [add_sub_add_comm (f _) (g _),add_div]
    exact (ih hj).add (ig hj)
  | up _ h₁ h₂ ih =>
    exact (ih ((Nat.mul_le_mul_right W (Nat.mul_le_mul_left 8 h₁)).trans hj)).up h₁
      (div_le_div_of_nonneg_right h₂ (by norm_num))

end
end A262954.Majority
