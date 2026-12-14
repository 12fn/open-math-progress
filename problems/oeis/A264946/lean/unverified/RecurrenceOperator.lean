namespace A264946Proof
open PowerSeries
noncomputable section
def operatorAction (s : PowerSeries ℝ) : PowerSeries ℝ :=
  operatorCoeff0 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[0]) s +
  operatorCoeff1 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1]) s +
  operatorCoeff2 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2]) s +
  operatorCoeff3 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3]) s +
  operatorCoeff4 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4]) s +
  operatorCoeff5 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5]) s +
  operatorCoeff6 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6]) s +
  operatorCoeff7 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7]) s +
  operatorCoeff8 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8]) s +
  operatorCoeff9 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9]) s +
  operatorCoeff10 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10]) s +
  operatorCoeff11 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11]) s +
  operatorCoeff12 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12]) s +
  operatorCoeff13 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13]) s
lemma laurentTheta_iter (p : PowerSeries ℝ) (j : ℕ) :
    (laurentTheta : LSeries → LSeries)^[j] (laurentEmbed p)=laurentEmbed ((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[j] p) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,laurentTheta_embed]

set_option maxHeartbeats 2000000 in
lemma arraySeries_operator : operatorAction arraySeries =
    -96768*X*(1032930540*X^6+303677248*X^5+79068360*X^4+3445600*X^3-3224455*X^2+2918400*X+3570848) := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  have ht := laurentT_ne_zero
  let f := branchF alphaPull
  let h := branchH alphaPull
  let g := branchF betaPull
  let k := branchH betaPull
  have df : laurentTheta f=pullJ0 laurentT*h := alpha_system.1
  have dh : laurentTheta h=pullJ0 laurentT*pullK0 laurentT*(h+2/9*f) := alpha_system.2
  have dg : laurentTheta g=pullJ1 laurentT*k := beta_system.1
  have dk : laurentTheta k=pullJ1 laurentT*pullK1 laurentT*(k+2/9*g) := beta_system.2
  have v0 : (laurentTheta : LSeries → LSeries)^[0] (laurentEmbed arraySeries)=certValue0 laurentT f h g k := arraySeries_initial
  have v1 : (laurentTheta : LSeries → LSeries)^[1] (laurentEmbed arraySeries)=certValue1 laurentT f h g k := by
    rw [show 1=0+1 from rfl,Function.iterate_succ_apply',v0]
    exact certStep0 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v2 : (laurentTheta : LSeries → LSeries)^[2] (laurentEmbed arraySeries)=certValue2 laurentT f h g k := by
    rw [show 2=1+1 from rfl,Function.iterate_succ_apply',v1]
    exact certStep1 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v3 : (laurentTheta : LSeries → LSeries)^[3] (laurentEmbed arraySeries)=certValue3 laurentT f h g k := by
    rw [show 3=2+1 from rfl,Function.iterate_succ_apply',v2]
    exact certStep2 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v4 : (laurentTheta : LSeries → LSeries)^[4] (laurentEmbed arraySeries)=certValue4 laurentT f h g k := by
    rw [show 4=3+1 from rfl,Function.iterate_succ_apply',v3]
    exact certStep3 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v5 : (laurentTheta : LSeries → LSeries)^[5] (laurentEmbed arraySeries)=certValue5 laurentT f h g k := by
    rw [show 5=4+1 from rfl,Function.iterate_succ_apply',v4]
    exact certStep4 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v6 : (laurentTheta : LSeries → LSeries)^[6] (laurentEmbed arraySeries)=certValue6 laurentT f h g k := by
    rw [show 6=5+1 from rfl,Function.iterate_succ_apply',v5]
    exact certStep5 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v7 : (laurentTheta : LSeries → LSeries)^[7] (laurentEmbed arraySeries)=certValue7 laurentT f h g k := by
    rw [show 7=6+1 from rfl,Function.iterate_succ_apply',v6]
    exact certStep6 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v8 : (laurentTheta : LSeries → LSeries)^[8] (laurentEmbed arraySeries)=certValue8 laurentT f h g k := by
    rw [show 8=7+1 from rfl,Function.iterate_succ_apply',v7]
    exact certStep7 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v9 : (laurentTheta : LSeries → LSeries)^[9] (laurentEmbed arraySeries)=certValue9 laurentT f h g k := by
    rw [show 9=8+1 from rfl,Function.iterate_succ_apply',v8]
    exact certStep8 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v10 : (laurentTheta : LSeries → LSeries)^[10] (laurentEmbed arraySeries)=certValue10 laurentT f h g k := by
    rw [show 10=9+1 from rfl,Function.iterate_succ_apply',v9]
    exact certStep9 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v11 : (laurentTheta : LSeries → LSeries)^[11] (laurentEmbed arraySeries)=certValue11 laurentT f h g k := by
    rw [show 11=10+1 from rfl,Function.iterate_succ_apply',v10]
    exact certStep10 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v12 : (laurentTheta : LSeries → LSeries)^[12] (laurentEmbed arraySeries)=certValue12 laurentT f h g k := by
    rw [show 12=11+1 from rfl,Function.iterate_succ_apply',v11]
    exact certStep11 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v13 : (laurentTheta : LSeries → LSeries)^[13] (laurentEmbed arraySeries)=certValue13 laurentT f h g k := by
    rw [show 13=12+1 from rfl,Function.iterate_succ_apply',v12]
    exact certStep12 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have hc := operator_certificate laurentT f h g k ht h1 h2 h3 h4 h8 hA
  rw [←v0,←v1,←v2,←v3,←v4,←v5,←v6,←v7,←v8,←v9,←v10,←v11,←v12,←v13] at hc
  simp only [laurentTheta_iter] at hc
  apply laurentEmbed_injective
  simpa only [operatorAction,operatorCoeff0,operatorCoeff1,operatorCoeff2,operatorCoeff3,operatorCoeff4,operatorCoeff5,operatorCoeff6,operatorCoeff7,operatorCoeff8,operatorCoeff9,operatorCoeff10,operatorCoeff11,operatorCoeff12,operatorCoeff13,map_add,map_sub,map_mul,map_pow,map_neg,map_one,map_ofNat,laurentT] using hc
end
end A264946Proof
