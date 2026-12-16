import AsymptoticBase
namespace A264946Proof
open PowerSeries
noncomputable section
lemma laurentEmbed_C (r : ℝ) : laurentEmbed (C r)=algebraMap ℝ LSeries r := by
  change HahnSeries.ofPowerSeries ℤ ℝ (C r)=_
  rw [HahnSeries.ofPowerSeries_C,LaurentSeries.algebraMap_apply]

lemma laurent_geom (r : ℝ) (hr : 1-algebraMap ℝ LSeries r*laurentT≠0) :
    laurentEmbed (mk (fun n => r^n))=1/(1-algebraMap ℝ LSeries r*laurentT) := by
  apply (eq_div_iff hr).mpr
  have h := congrArg laurentEmbed (geom_inverse r)
  simpa only [map_mul,map_sub,map_one,laurentEmbed_C,mul_comm,laurentT] using h
lemma laurent_geomTwo : laurentEmbed geomTwo=1/(1-2*laurentT) := by
  have hd : 1-2*laurentT≠0 := by intro h; apply laurent_nonzeros.2.1; linear_combination -h
  apply (eq_div_iff hd).mpr
  have h := congrArg laurentEmbed geomTwo_inverse
  simpa only [map_mul,map_sub,map_one,map_ofNat,laurentT] using h
lemma laurent_baseA_inverse : laurentEmbed (baseA⁻¹)=1/(1+2*laurentT+4*laurentT^2) := by
  have hA : 1+2*laurentT+4*laurentT^2≠0 := by convert laurent_nonzeros.2.2.2.2.2 using 1 <;> ring
  apply (eq_div_iff hA).mpr
  have h := congrArg laurentEmbed (PowerSeries.inv_mul_cancel baseA (by simp [baseA]))
  simpa only [baseA,map_mul,map_add,map_pow,map_one,map_ofNat,laurentT] using h

set_option maxHeartbeats 4000000 in
lemma arraySeries_decomposition :
    C 15*X^3*arraySeries=dominantShift+rationalShift+betaShift := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  have e1 : 1-algebraMap ℝ LSeries (-1)*laurentT=laurentT+1 := by
    rw [map_neg,map_one]
    ring
  have e2 : 1-algebraMap ℝ LSeries (-2)*laurentT=1+2*laurentT := by
    have hc : algebraMap ℝ LSeries (2:ℝ)=(2:LSeries) := map_natCast _ 2
    rw [map_neg,hc]
    ring
  have hm1 : 1-algebraMap ℝ LSeries (-1)*laurentT≠0 := by rw [e1]; exact h1
  have hm2 : 1-algebraMap ℝ LSeries (-2)*laurentT≠0 := by rw [e2]; simpa only [add_comm] using h3
  have hgeom1 := laurent_geom (-1) hm1
  have hgeom2 := laurent_geom (-2) hm2
  rw [e1,show laurentT+1=1+laurentT by ring] at hgeom1
  rw [e2] at hgeom2
  apply laurentEmbed_injective
  unfold dominantShift rationalShift betaShift geomMinusTwo
  rw [normalized_alpha,lower_alpha]
  simp only [dominantPolynomial,lowerPolynomial,rationalPolynomial,betaFPolynomial,betaHPolynomial,
    Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_pow,
    Polynomial.eval₂_neg,Polynomial.eval₂_X,Polynomial.eval₂_one,Polynomial.eval₂_ofNat,
    map_add,map_sub,map_mul,map_pow,map_neg,map_one,map_ofNat,laurentT,
    laurent_geomTwo,laurent_baseA_inverse,hgeom1,hgeom2,laurentEmbed_C]
  rw [arraySeries_initial,laurent_alpha]
  exact branch_algebra laurentT (branchF alphaPull) (branchH alphaPull)
    (branchF betaPull) (branchH betaPull) laurentT_ne_zero h1 h2 h3 hA
end
end A264946Proof
namespace A264946Proof
open PowerSeries Filter
open scoped Topology
noncomputable section
lemma CoeffLimit.of_C_mul {p : PowerSeries ℝ} {a c : ℝ} (hc : c≠0) (hp : CoeffLimit (C c*p) a) : CoeffLimit p (a/c) := by
  have h := hp.div_const c
  apply h.congr
  intro n
  simp only [coeff_C_mul]
  field_simp

lemma arraySeries_limit : CoeffLimit arraySeries (81*(Real.sqrt 3/(2*Real.pi))) := by
  have h := (dominantShift_limit.add rationalShift_bound.limit_zero).add betaShift_bound.limit_zero
  rw [←arraySeries_decomposition] at h
  simp only [add_zero] at h
  have hc : CoeffLimit (C 15*(X*(X*(X*arraySeries)))) (1215/512*(Real.sqrt 3/(2*Real.pi))) := by
    convert h using 1 <;> ring
  have hh := (hc.of_C_mul (by norm_num : (15:ℝ)≠0)).of_X_mul.of_X_mul.of_X_mul
  convert hh using 1 <;> ring

lemma counting_limit : Tendsto (fun n : ℕ => (n:ℝ)*OMA.S_oeis_a264946.a n/8^n) atTop
    (𝓝 ((3:ℝ)^(7/2:ℝ)/(32*Real.pi))) := by
  have hp : (3:ℝ)^(7/2:ℝ)=27*Real.sqrt 3 := by
    rw [show (7/2:ℝ)=3+(1/2) by norm_num,Real.rpow_add (by norm_num),←Real.sqrt_eq_rpow]
    norm_num
  have h := arraySeries_limit.div_const 48
  have he : 81*(Real.sqrt 3/(2*Real.pi))/48=(3:ℝ)^(7/2:ℝ)/(32*Real.pi) := by rw [hp]; ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [arraySeries_coeff n hn]
  ring

lemma counting_asymptotic : Asymptotics.IsEquivalent atTop (fun n : ℕ => (OMA.S_oeis_a264946.a n:ℝ))
      (fun n : ℕ => (3:ℝ)^(7/2:ℝ)*(2:ℝ)^(3*(n:ℝ)-5)/(Real.pi*n)) := by
  let K := (3:ℝ)^(7/2:ℝ)/(32*Real.pi)
  have hK : K≠0 := by dsimp [K]; positivity
  have h := counting_limit.div_const K
  change Tendsto _ atTop (𝓝 (K/K)) at h
  rw [div_self hK] at h
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pw : (2:ℝ)^(3*(n:ℝ)-5)=(8:ℝ)^n/32 := by
    rw [Real.rpow_sub (by norm_num),Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
    norm_num
  change ((n:ℝ)*OMA.S_oeis_a264946.a n/8^n)/K=(OMA.S_oeis_a264946.a n:ℝ)/_
  dsimp only
  rw [pw]
  dsimp [K]
  have hp : (3:ℝ)^(7/2:ℝ)≠0 := by positivity
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp [hp,hn',Real.pi_ne_zero] <;> ring
end
end A264946Proof

#print axioms A264946Proof.counting_asymptotic
