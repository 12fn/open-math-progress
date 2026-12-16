import InvertCost

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open ArithmeticFunction (sum_eq_iff_sum_mul_moebius_eq moebius abs_moebius_le_one)

theorem clean_est (n b L : ℕ) :
    |cleanCount n b L - L*share (8*n+1)| ≤ (8*n+1).divisors.card := by
  apply count_cost (show 0<8*n+1 by omega) (range L) (fun i => point n (b+i))
  intro d hd
  have he : multiples (range L) (fun i => point n (b+i)) d=lane n b L d 0 := by
    ext i
    rw [multiples,lane,mem_filter,mem_filter,Nat.dvd_iff_mod_eq_zero]
  have ho := odd_dvd (show (8*n+1)%2=1 by omega) (Nat.mem_divisors.mp hd).1
  rw [he]
  exact lane_cost ho (by omega) n b L

theorem clean_lower (e : Taper.Choice n Z k) (hk : 13≤k) (b : ℕ) :
    (Z:ℝ)^(k+1) ≤ 2*Z*cleanCount n b (Z^(k+1)) := by
  have hz := e.pos
  have hm : 0<8*n+1 := by omega
  have hh := (abs_le.mp (clean_est n b (Z^(k+1)))).1
  have ht : ((8*n+1).divisors.card:ℝ) ≤ Z := by exact_mod_cast e.divisors _ le_rfl
  have ha := (share_lower hm).trans
    (mul_le_mul_of_nonneg_right ht (by unfold share;positivity))
  rw [Nat.cast_pow] at hh
  have hu : 2*(Z:ℝ)^2 ≤ (Z:ℝ)^(k+1) := by
    have hl : 2*Z^2≤Z^(k+1) := calc
      _ ≤ Z*Z^2 := Nat.mul_le_mul_right _ (by have := e.lo;omega)
      _ = Z^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hz (by omega)
    exact_mod_cast hl
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) Z),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) Z),
    mul_le_mul_of_nonneg_left ha (show 0≤(Z:ℝ)^(k+1) by positivity),hu]

theorem clean_pos (e : Taper.Choice n Z k) (hk : 13≤k) (b : ℕ) :
    0<cleanCount n b (Z^(k+1)) := by
  have hz := e.pos
  exact pos_of_mul_pos_right ((show (0:ℝ)<(Z:ℝ)^(k+1) by positivity).trans_le
    (clean_lower e hk b)) (by positivity)

end
end A262954.LogMean

