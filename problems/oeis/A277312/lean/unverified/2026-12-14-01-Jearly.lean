import Jclass
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma peers_budget {R : ℕ} (hr : 1000 ≤ R) :
    Real.exp (10*R) * ((peers R:ℝ) * ((peers R:ℝ)^2+1) * peers R) ≤
      Real.exp ((R:ℝ)^2/8) := by
  have hp := peers_pos R
  have hR : (1000:ℝ) ≤ R := by exact_mod_cast hr
  let B := (peers R:ℝ)
  have h1 : 1 ≤ B := by unfold B; exact_mod_cast hp
  have h0 : 0 < B := by linarith
  refine le_trans (b:=Real.exp (10*R) * (2*B^4)) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    change B * (B^2+1) * B ≤ _
    nlinarith [one_le_pow₀ h1 (n:=2),sq_nonneg (B^2-1)]
  · rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_exp,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    unfold B
    nlinarith [(log_peers (by omega : 20 ≤ R)).2,Real.log_two_lt_d9]

lemma early_light : Light earlyMarks := by
  intro C hc
  filter_upwards [light_factor hc,loglog_upper,log_size_top.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1000] with R hf hu hx hr Y hY hy
  have hY0 : 0 < Y := by
    have h' := block_lower (show 1 ≤ R by omega)
    have := level_ge R
    omega
  have he := dense_count hy hY0 hx hu hr
  have hc' := Nat.cast_le (α:=ℝ) |>.mpr (early_card R Y)
  push_cast at hc'
  have hx' : 0 ≤ Real.log (sizeR R) := log_nat_nonneg _
  refine (mul_le_mul hf hc' (by positivity) (Real.exp_pos _).le).trans ?_
  linarith only [he,mul_le_mul_of_nonneg_right (peers_budget hr)
    (Nat.cast_nonneg (α:=ℝ) (denseRows R Y).card)]

lemma at_mark {R Y k : ℕ} {S : Finset ℕ} (hs : Squarefree k) (hS : S ⊆ k.primeFactors)
    (hc : S.card = R/1000) (hy : k ≤ Y)
    (hw : (R:ℝ)^2/4 ≤ ((carmichael k).primeFactors.card:ℝ))
    (hk : k ≤ peers R * carmichael k) : marker R k S ∈ allMarks R Y := by
  have h0 := Nat.pos_of_ne_zero hs.ne_zero
  have h1 := lam_pos h0
  have hd := carmichael_dvd_totient k
  have hv := Nat.mul_div_cancel' hd
  have hb : k.totient / carmichael k ≤ peers R := by
    apply Nat.le_of_mul_le_mul_left _ h1
    rw [hv,mul_comm]
    exact (Nat.totient_le k).trans hk
  have hb' : k*peers R / carmichael k ≤ peers R ^ 2 := by
    have hh := Nat.mul_le_mul_right (peers R) hk
    have hh' := Nat.div_mul_le_self (k*peers R) (carmichael k)
    apply Nat.le_of_mul_le_mul_right _ h1
    refine (hh'.trans hh).trans_eq ?_
    ring
  exact mem_product.mpr ⟨record_dense hs hS hc hy hw, mem_product.mpr
    ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.totient_pos.mpr h0) hd) h1,hb⟩,
      mem_Icc.mpr ⟨Nat.zero_le _,hb'⟩⟩⟩
#print axioms early_light

end OMA.A277312
