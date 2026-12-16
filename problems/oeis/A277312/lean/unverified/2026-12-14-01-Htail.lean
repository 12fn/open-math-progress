import Houter
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma tilt_general {R m : ℕ} {K : ℝ} (hr : 1 < R) (hk : 0 ≤ K)
    (ht : K/Real.log R ≤ 1/10) (hs : Supported R m) :
    tiltCost (K/Real.log R) m ≤ 20*K*Real.exp (10*K) + 242 := by
  rw [tiltCost,← sum_filter_add_sum_filter_not _ (fun l => l ≤ R^10)]
  refine add_le_add (tilt_inner hr hk m) (le_trans ?_ (outer_sum hr ht hs.1 hs.2))
  exact sum_le_sum fun l _ => div_le_div_of_nonneg_right (sub_le_self _ zero_le_one)
    (by positivity)

lemma prime_tilt {K : ℝ} (hk : 0 ≤ K) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ R : ℕ in atTop, ∀ m : ℕ, 0 < m →
      tiltCost (K/Real.log R) m ≤ 20*K*Real.exp (10*K) + 242 →
      ∑ q ∈ Nat.primesLE (sizeR R),
        tilt (K/Real.log R) ((q-1).gcd m) / q ≤ D * R := by
  obtain ⟨A,hA,ha⟩ := ap_mass_exists
  refine ⟨A * Real.exp (8*(20*K*Real.exp (10*K)+242)),by positivity,?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ha,hlog.eventually (eventually_ge_atTop (10*K+1))] with R ha hr m hm hh
  change 10*K+1 ≤ Real.log R at hr
  have h0 : 0 < Real.log R := by linarith
  have ht : K/Real.log R ≤ 1/10 := (div_le_iff₀ h0).mpr (by linarith)
  have h := ap_product (by positivity) ht hm ha (by positivity) (Nat.coprime_one_right _) 1
    (by decide) (Nat.coprime_one_left _)
  simp only [apPrimes,one_dvd,filter_true,Nat.totient_one,Nat.cast_one,div_one,
    one_div,inv_mul_eq_div] at h
  rw [mul_right_comm]
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh (by norm_num))) (by positivity))

lemma supported_tilt {K : ℝ} (hk : 0 ≤ K) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ R : ℕ in atTop, ∀ m : ℕ, 0 < m → Supported R m →
      ∑ q ∈ Nat.primesLE (sizeR R),
        tilt (K/Real.log R) ((q-1).gcd m) / q ≤ D * R := by
  obtain ⟨D,hd,h⟩ := prime_tilt hk
  refine ⟨D,hd,?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,hlog.eventually (eventually_ge_atTop (10*K+1)),
    eventually_ge_atTop 2] with R ha hR hr m hm hs
  change 10*K+1 ≤ Real.log R at hR
  have h0 : 0 < Real.log R := by linarith
  exact ha _ hm (tilt_general hr hk ((div_le_iff₀ h0).mpr (by linarith)) hs)
#print axioms supported_tilt

end OMA.A277312
