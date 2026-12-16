import Ulog
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma reduced_bound {R p : ℕ} (he : scale p = R) (hp : 0 < p)
    (hr : 100 ≤ R) (hx : 1 ≤ Real.log (sizeR R)) (hu : logScale R ≤ 5*R)
    (hb : (R:ℝ)^2 ≤ divWidth R) :
    ((thirdList p (reducedBudget R p)).card:ℝ) ≤
      Real.exp (Real.log p/2 - divWidth R/2) := by
  refine (thirdList_bound p _).trans ?_
  rcases Nat.eq_zero_or_pos (reducedBudget R p) with h|h
  · rw [h,Nat.cast_zero,zero_mul]; exact (Real.exp_pos _).le
  have hm : 0 < smallLimit R p := Nat.pos_of_dvd_of_pos
    (show smallLimit R p ∣ reducedBudget R p from
      (dvd_mul_left ..).trans (dvd_mul_left ..)) h
  have hc := search_factor he hp (by omega) hx hu
  have hl := (Real.log_le_iff_le_exp (by positivity : 0 < (smallLimit R p:ℝ))).mpr
    (Nat.floor_le (Real.exp_pos ((Real.log p+1)/2 - divWidth R)).le)
  have hP := peers_pos R
  have h0 : (100:ℝ) ≤ R := by exact_mod_cast hr
  have h1 : Real.log (reducedBudget R p) ≤ (Real.log p)/2 - divWidth R +
      (7 + 5*R + (R:ℝ)^2/100) := by
    rw [reducedBudget,← mul_assoc,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
      Real.log_mul (by positivity) (by positivity)]
    linarith only [hl,hc]
  have h2 : Real.log (reducedBudget R p) ≤ Real.log (sizeR R) := by
    have h2 := scale_le p
    rw [he] at h2
    have h3 := Real.log_le_log (by positivity : (0:ℝ) < p)
      (Nat.cast_le.mpr (by omega : p ≤ sizeR R))
    nlinarith only [h3,hx,h0,h1,hb]
  have h3 : 0 < 1+Real.log (reducedBudget R p) :=
    add_pos_of_pos_of_nonneg one_pos (log_nat_nonneg _)
  have h4 := (Real.log_le_log h3 (add_le_add_right h2 1)).trans (log_add_le hx)
  change _ ≤ 1 + logScale R at h4
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Nat.cast_ofNat]
  nlinarith only [h1,h0,h4,hb,hu]

theorem reduced_regular :
    Regular fun R p =>
      ((thirdList p (reducedBudget R p)).card:ℝ) ≤
        Real.exp (Real.log p/2 - divWidth R/2) ∧
      ∀ k < p^2, k - carmichael k = p → k ∈ thirdList p (reducedBudget R p) := by
  apply (spaced_regular.and peers_scale).imp
  filter_upwards [width_quad,log_size_top.eventually (eventually_ge_atTop 1),
    loglog_upper,eventually_ge_atTop 100] with R hb hx hu hr p hp he hh
  have hr0 : 1 ≤ R := by omega
  have h2 := (level_ge R).trans_lt (scale_prime he hr0)
  exact ⟨reduced_bound he hp.pos hr hx hu hb,
    fun k hk hw => thirdList_mem hr0 hp h2 hk hw (hh.1 k hk hw) (hh.2 k hk hw)⟩
#print axioms reduced_regular
end OMA.A277312
