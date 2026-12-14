import R4ap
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

theorem mixed_trunc (r : ℕ → ℝ) (Z M : ℕ) :
    mixedSum r Z M M = ∑ d ∈ short Z M, w (factor r) d * tilted M (modulus d) := by
  symm
  apply sum_subset (filter_subset ..)
  intro d hd he
  have hh : M < modulus d := lt_of_not_ge fun h => he (mem_filter.mpr ⟨hd,h⟩)
  simp [tilted,harm,Nat.div_eq_of_lt hh,
    Nat.div_eq_of_lt (by omega : M < 8 * modulus d)]

theorem area_trunc (hm : 0 < M) (r : ℕ → ℝ) (Z : ℕ) :
    Straight.area (pool Z M) (factor r) (Real.log M) =
      ∑ d ∈ short Z M, w (factor r) d * (Real.log M - Real.log (modulus d)) := by
  unfold Straight.area
  rw [short,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  have hs := (mem_powerset.mp hd).trans (pool_sub ..)
  have he := Real.log_le_log_iff (by exact_mod_cast Straight.mod_val hs : (0:ℝ) < modulus d)
    (by exact_mod_cast hm : (0:ℝ) < M)
  rw [Nat.cast_le] at he
  rw [ramp,Straight.mod_height hs]
  split
  next h => rw [max_eq_left (sub_nonneg.mpr (he.mpr h))]
  next h => rw [max_eq_right (sub_nonpos.mpr (lt_of_not_ge (mt he.mp h)).le),mul_zero]

theorem model_error (hm : 0 < M) (hr : Suitable Z M r) :
    |mixedSum r Z M M - Straight.area (pool Z M) (factor r) (Real.log M)| ≤
      8*total r Z M/M := by
  rw [mixed_trunc,area_trunc hm,← sum_sub_distrib,total,mul_sum,sum_div]
  apply le_trans (abs_sum_le_sum_abs ..)
  refine sum_le_sum fun d hd => ?_
  have hs := (short_mem.mp hd).1
  have hv := Straight.mod_val (hs.trans (pool_sub ..))
  rw [← mul_sub,abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (tilt_bound hm hv) (abs_nonneg _))
  rw [abs_factor hr hs]
  exact le_of_eq (by field_simp)

theorem area_uniform (hz : 100 ≤ Z) (hl : 10000 ≤ Real.log Z) (hc : 4*C ≤ Real.log Z)
    (hm : Z ≤ M) (hr : Suitable Z M r) :
    1/16 ≤ Straight.area (pool Z M) (factor r) (Real.log M) := by
  have hp : 0 < M := by omega
  have he := (div_le_iff₀ (by positivity : 0 < (M:ℝ))).mpr
    (show 8*total r Z M ≤ 1/16*M by linarith only [total_small (by omega) hl hc hm hr])
  have hu := (abs_le.mp ((model_error hp hr).trans he)).2
  linarith only [hu,mixed_lower hz hr le_rfl hp]


open Sift
def roots (n Z p : ℕ) : ℝ :=
  if Z < p ∧ p%4=3 then (blocked n p).card else 0

theorem roots_ok (n Z M : ℕ) : Suitable Z M (roots n Z) := by
  intro p hp
  rw [roots]
  split
  next h =>
    have hh := bad_roots (Straight.mem_ps.mp hp).2.2 h.2 n
    interval_cases (blocked n p).card <;> simp [h.1,h.2]
  exact .inl rfl

theorem roots_factor (n : ℕ) (hp : p ∈ pool Z M) :
    factor (roots n Z) p = RedLog.negRate n p := by
  obtain ⟨_,h₁,_,h₂⟩ := mem_pool.mp hp
  rw [factor,roots,if_pos ⟨h₂,h₁⟩,RedLog.negRate,RedLog.rate,neg_div]

theorem uniform_prediction (hz : 100 ≤ Z) (hl : 10000 ≤ Real.log Z) (hc : 4*C ≤ Real.log Z)
    (hm : Z ≤ 8*n+1) : 1/16 ≤ RedLog.model n Z := by
  apply le_trans (area_uniform hz hl hc hm (roots_ok n Z _))
  exact le_of_eq (sum_congr rfl fun d hd => congrArg (· * ramp (RedLog.scale n) d)
    (prod_congr rfl fun p hp => roots_factor n (mem_powerset.mp hd hp)))

end
end Uniform


end A262954
