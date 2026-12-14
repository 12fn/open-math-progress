import concentration

open OMA.S_oeis_a234429 Finset Real
namespace A234429

lemma block_sum_real (f : ℕ → ℝ) (N : ℕ) :
    (∑ x ∈ range (N*10), f x) = ∑ n ∈ range N, ∑ d ∈ range 10, f (n*10+d) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ (n := N)]

lemma digit_exp_pair (u v : ℝ) (hv : v^2 ≤ 81) :
    exp (u*v) + exp (-(u*v)) ≤ 2*exp (81*u^2/2) := by
  have h := cosh_le_exp_half_sq (u*v)
  have h2 : (u*v)^2/2 ≤ 81*u^2/2 := by nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hv)]
  rw [cosh_eq] at h
  linarith [h.trans (Real.exp_le_exp.mpr h2)]

lemma digit_exp_bound (u : ℝ) :
    (∑ d ∈ range 10, exp (u*(2*(d:ℝ)-9))) ≤ 10*exp (81*u^2/2) := by
  have h1 := digit_exp_pair u 1 (by norm_num)
  have h3 := digit_exp_pair u 3 (by norm_num)
  have h5 := digit_exp_pair u 5 (by norm_num)
  have h7 := digit_exp_pair u 7 (by norm_num)
  have h9 := digit_exp_pair u 9 (by norm_num)
  norm_num [Finset.sum_range_succ] at *
  linarith

lemma block_exp_bound (k : ℕ) (u : ℝ) :
    (∑ n ∈ range (10^k), exp (u*(centered k n:ℝ))) ≤
      10^k*exp (k*(81*u^2/2)) := by
  induction k with
  | zero => simp [centered,digitSum]
  | succ k ih =>
    rw [pow_succ 10 k,block_sum_real]
    have hre (n : ℕ) (d : ℕ) (hd : d∈range 10) :
        exp (u*(centered (k+1) (n*10+d):ℝ)) =
        exp (u*(centered k n:ℝ))*exp (u*(2*(d:ℝ)-9)) := by
      rw [centered_append _ _ _ (mem_range.mp hd)]
      push_cast
      rw [mul_add,Real.exp_add]
    calc
      _ = ∑ n ∈ range (10^k), exp (u*(centered k n:ℝ)) *
          (∑ d ∈ range 10, exp (u*(2*(d:ℝ)-9))) := by
            apply sum_congr rfl
            intro n _
            rw [Finset.mul_sum]
            exact sum_congr rfl (hre n)
      _ = (∑ n ∈ range (10^k), exp (u*(centered k n:ℝ))) * (∑ d ∈ range 10, exp (u*(2*(d:ℝ)-9))) := by rw [Finset.sum_mul]
      _ ≤ (10^k*exp (k*(81*u^2/2)))*(10*exp (81*u^2/2)) := by
        exact mul_le_mul ih (digit_exp_bound u) (by positivity) (by positivity)
      _ = _ := by rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add,pow_succ]; ring

lemma abs_exp_le_pair {u : ℝ} (hu : 0≤u) (t : ℕ) (z : ℤ) (hz : t≤z.natAbs) :
    exp (u*t) ≤ exp (u*(z:ℝ))+exp ((-u)*(z:ℝ)) := by
  have ht : (t:ℤ)≤|z| := by rw [← Int.natCast_natAbs]; exact_mod_cast hz
  by_cases h : 0≤z
  · rw [abs_of_nonneg h] at ht
    have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast ht : (t:ℝ)≤z) hu)
    linarith [exp_pos ((-u)*(z:ℝ))]
  · rw [abs_of_neg (by omega)] at ht
    have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast ht : (t:ℝ) ≤ -(z:ℝ)) hu)
    rw [mul_neg,← neg_mul] at hh
    linarith [exp_pos (u*(z:ℝ))]

lemma block_exp_tail (k T : ℕ) (hk : 0<k) :
    ((badBlocks k T).card:ℝ) ≤ 2*10^k*exp (-(T:ℝ)^2/(162*k)) := by
  let u : ℝ := T/(81*k)
  have hu : 0≤u := by dsimp [u]; positivity
  let S := badBlocks k T
  have haux : (S.card:ℝ)*exp (u*T) ≤ 2*10^k*exp (k*(81*u^2/2)) := calc
    _ = ∑ _n ∈ S, exp (u*T) := by simp
    _ ≤ ∑ n ∈ S, (exp (u*(centered k n:ℝ))+exp ((-u)*(centered k n:ℝ))) := by
      exact sum_le_sum (fun n hn => abs_exp_le_pair hu T _ (mem_filter.mp hn).2)
    _ ≤ ∑ n ∈ range (10^k), (exp (u*(centered k n:ℝ))+exp ((-u)*(centered k n:ℝ))) :=
      sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (by intros; positivity)
    _ ≤ _ := by
      rw [sum_add_distrib]
      have h := block_exp_bound k (-u)
      rw [neg_sq] at h
      linarith [block_exp_bound k u]
  have hdiv := (le_div_iff₀ (exp_pos (u*T))).2 haux
  refine hdiv.trans_eq ?_
  rw [mul_div_assoc,← Real.exp_sub]
  congr 2
  dsimp [u]
  field_simp
  ring
end A234429
