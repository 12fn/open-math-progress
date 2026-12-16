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
  trace_state
  exact branch_algebra laurentT (branchF alphaPull) (branchH alphaPull)
    (branchF betaPull) (branchH betaPull) laurentT_ne_zero h1 h2 h3 hA
end
end A264946Proof
