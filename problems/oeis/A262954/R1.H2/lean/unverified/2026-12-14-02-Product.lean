import Logs
namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem loss_sum (hn : n < 2^b) (hi : 8 ≤ i) (j : ℕ) :
    (∑ p ∈ slice i j, if p ∣ 8*n+1 then 16/(p:ℝ) else 0) ≤
      (b+3:ℝ)*(16/(2^i:ℕ)) := by
  let T := (slice i j).filter (· ∣ 8*n+1)
  have ht : T ⊆ (8*n+1).primeFactors := by
    intro p hp
    obtain ⟨hs,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(in_slice.mp hs).1,hd,by omega⟩
  rw [← sum_filter]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (card_le_card ht).trans (size_factors hn) : (T.card:ℝ) ≤ b+3)
    (by positivity : 0 ≤ 16/(↑(2^i:ℕ):ℝ)))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by exact_mod_cast (in_slice.mp (mem_filter.mp hp).1).2.1.le)

theorem log_sum (hn : n < 2^b) (hi : 8 ≤ i) (hP : 32+16*(b+3) ≤ 2^i)
    (hs : |drift (slice i j) n| ≤ 1)
    (f : ℕ → ℕ) (hf : ∀ p ∈ slice i j, 1 ≤ f p) :
    -2 ≤ ∑ p ∈ slice i j, Real.log (factor n p (f p)) := by
  have hp : 0 < 2^i := by positivity
  have hv := var_max (Q:=2^j) hp (show slice i j ⊆ Ioc (2^i) (2^j) from
    fun p h => mem_Ioc.mpr (in_slice.mp h).2)
  have ht (p) (h : p ∈ slice i j) := in_slice.mp h
  have hl (p) (h : p ∈ slice i j) : 8 ≤ p :=
    (hi.trans (Nat.le_of_lt (Nat.lt_two_pow_self))).trans (ht p h).2.1.le
  have hh (p) (h : p ∈ slice i j) : p ∈ primesTo (2^j) :=
    mem_primesTo.mpr ⟨(ht p h).2.2,(ht p h).1,by have := hl p h;omega⟩
  apply le_trans _ (sum_le_sum fun p h => log_bound (hh p h) (hl p h) (hf p h) n)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum]
  have he : 32 * (1/(↑(2^i:ℕ):ℝ))+(b+3:ℝ)*(16/(2^i:ℕ)) ≤ 1 := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ (by positivity),one_mul,mul_one,mul_comm (b+3:ℝ)]
    exact_mod_cast hP
  unfold drift at hs
  unfold variance at hv
  linarith only [he,loss_sum hn hi j,hv,(abs_le.mp hs).1]

theorem product_floor (hn : n < 2^b) (hi : 8 ≤ i) (hP : 32+16*(b+3) ≤ 2^i)
    (hs : |drift (slice i j) n| ≤ 1)
    (f : ℕ → ℕ) (hf : ∀ p ∈ slice i j, 1 ≤ f p) :
    (1:ℚ) ≤ 16*mass (primitiveWeight n) (slice i j) f := by
  let g (p : ℕ) := (factor n p (f p):ℝ)
  have hg (p) (h : p ∈ slice i j) : 0 < g p := by
    have hh : (0:ℚ) < factor n p (f p) := lt_of_lt_of_le
      (by norm_num : (0:ℚ)<1/5) (factor_lower (in_slice.mp h).1 _ _).1
    exact Rat.cast_pos.mpr hh
  have hp := prod_pos hg
  have he : -2 ≤ Real.log (∏ p ∈ slice i j,g p) := by
    rw [Real.log_prod (fun p h => (hg p h).ne')]
    exact log_sum hn hi hP hs f hf
  have hl := Real.exp_le_exp.mpr he
  rw [Real.exp_log hp,Real.exp_neg] at hl
  have hb : Real.exp 2 ≤ 16 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hu := (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mp hl
  rw [mul_comm] at hu
  have ht : (1:ℝ) ≤ 16*∏ p ∈ slice i j,g p :=
    hu.trans (mul_le_mul_of_nonneg_right hb hp.le)
  change (1:ℚ) ≤ 16*(∏ p ∈ slice i j,factor n p (f p))
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact ht
end
end A262954.Typical
