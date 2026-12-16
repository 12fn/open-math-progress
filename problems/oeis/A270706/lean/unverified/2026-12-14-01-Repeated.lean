import AvgFee
namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section
set_option exponentiation.threshold 5000

open Fine
def multiples (n X q : ℕ) := (range X).filter (fun i : ℕ => (q:ℤ) ∣ shift n (i+1))
def repeats (n t : ℕ) := (excess t 168).biUnion (fun p => multiples n (extent t) (p^2))
def defects (n t : ℕ) := (excess t 168).filter fun p => p ∣ discr n

lemma multiple_bound {n X q : ℕ} (hq : 0 < q) (hc : (rootsAt n q).card ≤ 4) :
    ((multiples n X q).card:ℝ) ≤ 4*((X:ℝ)/q)+4 := by
  have hh := (abs_le.mp (incidences_error hq n X 0)).2
  have h1 : incidences n q X 0 = ((multiples n X q).card:ℝ) := by
    simp only [incidences,hitShift,multiples,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,zero_add]
  rw [h1] at hh
  have h2 : ((rootsAt n q).card:ℝ) ≤ 4 := by exact_mod_cast hc
  linarith [mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ (X:ℝ)/q by positivity)]

lemma repeat_one {n t p : ℕ} (hp : p ∈ excess t 168) (ht : 1 < t) :
    ((multiples n (extent t) (p^2)).card:ℝ) ≤
      (4*(extent t:ℝ)/(t:ℝ)^4*(1/(p:ℝ)) + 4) +
      (if p ∣ discr n then 4*(extent t:ℝ)/(t:ℝ)^4 else 0) := by
  obtain ⟨_,hi,h5,hle⟩ := excess_spec.mp hp
  have hle' : (t:ℝ)^4 ≤ p := by exact_mod_cast hle.le
  split
  · have hs : multiples n (extent t) (p^2) ⊆ multiples n (extent t) p := by
      intro i h
      obtain ⟨hi,h⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hi, dvd_trans (by push_cast;exact dvd_pow_self _ (by decide)) h⟩
    have h := multiple_bound (X := extent t) hi.1.pos (roots_bound (n := n) hi.1 h5.le)
    have h' := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)).trans h
    have h2 : 4*((extent t:ℝ)/p) ≤ 4*(extent t:ℝ)/(t:ℝ)^4 := by rw [←mul_div_assoc];gcongr
    linarith [show (0:ℝ) ≤ 4*(extent t:ℝ)/(t:ℝ)^4*(1/(p:ℝ)) by positivity]
  · rename_i h
    apply (multiple_bound (by positivity) (good_roots hi.1 h 2)).trans
    rw [add_zero,Nat.cast_pow,←mul_div_assoc,mul_one_div,←div_mul_eq_div_div,sq (p:ℝ)]
    gcongr

lemma defect_size {n t : ℕ} (ht : 12000 ≤ t) (hn : n < t^2020) :
    (defects n t).card ≤ 4041 := by
  have hd : 0 < discr n := by unfold discr;positivity
  have hs : defects n t ⊆ (discr n).primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(excess_spec.mp (mem_filter.mp hp).1).2.1.1,
      (mem_filter.mp hp).2,hd.ne'⟩
  have hh : ∏ _p ∈ defects n t, t ≤ ∏ p ∈ defects n t, p := by
    apply prod_le_prod'
    intro p hp
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (excess_spec.mp (mem_filter.mp hp).1).2.2.2.le
  rw [prod_const] at hh
  have hd' := dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hs) (Nat.prod_primeFactors_dvd (discr n))
  exact (Nat.pow_le_pow_iff_right (show 1 < t by omega)).mp
    (hh.trans ((Nat.le_of_dvd hd hd').trans (discr_size ht hn)))



lemma repeat_bound {n t : ℕ} (ht : 100000 ≤ t) (hn : n < t^2020) :
    (repeats n t).card ≤ t^222 := by
  have h1 : 1 < t := by omega
  have h2 : (100000:ℝ) ≤ t := by exact_mod_cast ht
  have h3 : (1:ℝ) ≤ t := by linarith
  have hs : excess t 168 ⊆ Icc 1 (t^168) := by
    intro p hp
    exact mem_Icc.mpr ⟨(excess_spec.mp hp).2.1.1.pos,(excess_spec.mp hp).1⟩
  have hh : ((excess t 168).card:ℝ) ≤ (t:ℝ)^168 := by
    have := card_le_card hs
    simp at this
    exact_mod_cast this
  have hd : ((defects n t).card:ℝ) ≤ 4041 := by exact_mod_cast defect_size (by omega) hn
  have h := sum_le_sum (s := excess t 168) fun p hp => repeat_one (n := n) hp h1
  rw [←Nat.cast_sum,sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,←sum_filter,
    sum_const,nsmul_eq_mul,nsmul_eq_mul,←defects] at h
  have h0 := sum_recip hs
  rw [Nat.cast_pow,Real.log_pow] at h0
  have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ) < t by positivity)
  have hx : 4*(extent t:ℝ)/(t:ℝ)^4 = 20*(t:ℝ)^220 := by
    rw [extent,Nat.cast_mul,Nat.cast_pow]
    push_cast;field_simp;norm_num
  rw [hx] at h
  have h4 := (Nat.cast_le (α := ℝ) |>.mpr (show (repeats n t).card ≤
    ∑ p ∈ excess t 168, (multiples n (extent t) (p^2)).card from card_biUnion_le)).trans h
  rw [←Nat.cast_le (α := ℝ),Nat.cast_pow]
  apply h4.trans
  have h5 : ∑ p ∈ excess t 168, 1/(p:ℝ) ≤ 169*t := by push_cast at h0;linarith
  have h6 := pow_le_pow_right₀ h3 (by decide : 168 ≤ 221)
  have h7 := pow_le_pow_right₀ h3 (by decide : 220 ≤ 221)
  have h8 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (t:ℝ)^221)
  linarith [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 20*(t:ℝ)^220),
    mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 20*(t:ℝ)^220)]



end
end A270706.Sift
