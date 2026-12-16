import Jcriterion
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def prolific (R Y : ℕ) := (Nat.primesLE Y).filter fun q => 40*R < (q-1).primeFactors.card

lemma prolific_mass {R Y : ℕ} (hr : 1 ≤ R) (hY : Y ≤ sizeR R)
    (hx : 1 ≤ Real.log (sizeR R)) (hu : logScale R ≤ 5*R) :
    Real.exp (10*R) * mass (prolific R Y) ≤ 1 := by
  let S := prolific R Y
  let f := fun q : ℕ => q-1
  have hs : S.image f ⊆ Icc 1 Y := by
    intro n hn
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hq).1
    have := hp.two_le
    unfold f
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hi : Set.InjOn f (S : Set ℕ) := by
    intro a ha b hb h
    have h1 := (Nat.mem_primesLE.mp (mem_filter.mp ha).1).2.two_le
    have h2 := (Nat.mem_primesLE.mp (mem_filter.mp hb).1).2.two_le
    unfold f at h
    omega
  have he := (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => binary_nn _)).trans (binary_sum Y)
  rw [sum_image hi] at he
  have h : (2:ℝ)^(40*R)*mass S ≤ (1+Real.log Y)^2 := by
    rw [mass,mul_sum]
    refine (sum_le_sum ?_).trans he
    intro q hq
    have h0 := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2.one_lt
    have h1 : 0 < q-1 := by omega
    rw [mul_one_div,binaryMass]
    unfold f
    refine le_trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (mem_filter.mp hq).2.le) (by positivity)) ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.cast_le.mpr (Nat.sub_le _ _))
  have h1 : 1+Real.log Y ≤ 1+Real.log (sizeR R) := by
    by_cases hy : Y = 0
    · simp [hy,log_nat_nonneg]
    exact add_le_add_right (Real.log_le_log (by positivity) (Nat.cast_le.mpr hY)) _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(40*R))
  rw [mul_one,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left
    (h.trans (pow_le_pow_left₀ (add_nonneg zero_le_one (log_nat_nonneg _)) h1 2))
    (Real.exp_pos _).le).trans ?_
  have h2 : 0 < 1+Real.log (sizeR R) := by linarith
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_exp, Real.log_pow,Real.log_pow]
  push_cast
  unfold logScale at hu
  have hr1 : (1:ℝ) ≤ R := by exact_mod_cast hr
  linarith [log_add_le hx,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) R)]

lemma prolific_light : Light fun R Y => (prolific R Y).biUnion (mults Y) := by
  intro C hc
  filter_upwards [light_factor hc,log_size_top.eventually (eventually_ge_atTop 1),loglog_upper,
    eventually_ge_atTop 1] with R hf hx hu hr Y _ hy
  have hh : (((prolific R Y).biUnion (mults Y)).card:ℝ) ≤ Y * mass (prolific R Y) := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum,mass,mul_sum]
    apply sum_le_sum
    intro q hq
    have hp := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2.pos
    have hc : (mults Y q).card ≤ Y / q := card_image_le.trans (Nat.card_multiples ..).le
    rw [mul_one_div,le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.le_div_iff_mul_le hp).mp hc
  refine (mul_le_mul hf hh (by positivity) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (prolific_mass hr hy hx hu)
#print axioms prolific_light

end OMA.A277312
