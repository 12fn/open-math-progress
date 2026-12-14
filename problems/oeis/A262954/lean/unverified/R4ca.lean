import salvage
open OMA.S_oeis_a262954
namespace A262954
namespace Uniform
open Finset SplitSieve
open scoped Classical
noncomputable section
variable {p q b X Y Z M n i H m j : ℕ} {S T d : Finset ℕ}
variable {A B f g r : ℕ → ℝ} {t u : ℝ}
open RedLog (pool mem_pool pool_sub)
open Straight (ps w)
open ArithmeticFunction

open Straight (area area_step inside mod_height mod_val)
open RedLog (negRate)

def halfWeight (M b : ℕ) :=
  if 2*b ≤ M then Real.log M - Real.log b else 0

theorem half_shift (hx : 0 < X) (hb : 0 < b) (hl : b ≤ X) :
    |shift X b - halfWeight X b| ≤ 2*b/(X:ℝ) := by
  rw [halfWeight]
  split
  · exact shift_bound hx hb
  next h =>
    have hu : X/b = 1 := by
      have ha := Nat.div_pos hl hb
      have hh := (Nat.div_lt_iff_lt_mul hb).mpr (show X < 2*b by omega)
      omega
    rw [shift,hu,Nat.div_eq_of_lt (lt_of_not_ge h)]
    have hr := ratio_bound
    have he : (X:ℝ) < 2*b := by exact_mod_cast (show X < 2*b by omega)
    have hv : harm 1 = 1 := by norm_num [harm]
    have hz : harm 0 = 0 := by simp [harm]
    rw [hv,hz,mul_one,mul_zero,add_zero,sub_zero,abs_of_nonneg (by linarith [hr.2])]
    exact le_trans (by linarith [hr.1] : 1-ratio ≤ 1)
      ((one_le_div (by positivity)).mpr he.le)

def halfModel (r : ℕ → ℝ) (M : ℕ) :=
  ∑ d ∈ short 3 M, w (factor r) d * halfWeight M (modulus d)

theorem half_error (hm : 0 < M) (hr : Suitable 3 M r) :
    |dual r M - halfModel r M| ≤ 2*total r 3 M/M := by
  rw [dual_trunc,halfModel,← sum_sub_distrib,total,mul_sum,sum_div]
  apply le_trans (abs_sum_le_sum_abs ..)
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hs,hl⟩ := short_mem.mp hd
  have hv := Straight.mod_val (hs.trans (pool_sub ..))
  rw [← mul_sub,abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (half_shift hm hv hl) (abs_nonneg _))
  rw [abs_factor hr hs]
  exact le_of_eq (by field_simp)

theorem half_floor (hm : 8 ≤ M) (hr : Suitable 3 M r) :
    5/24 ≤ halfModel r M := by
  have hp : 0 < M := by omega
  have he : 2*total r 3 M/M ≤ 1 :=
    (div_le_one (by positivity : (0:ℝ) < M)).mpr (by linarith only [mass_half hr hm])
  have hu := (abs_le.mp ((half_error hp hr).trans he)).2
  linarith only [hu,dual_lower hr hm]

end
end Uniform


end A262954
