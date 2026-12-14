namespace A264946Proof
noncomputable section
variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
set_option maxHeartbeats 3000000 in
lemma cert_initial_algebra (t f h g k : K)
    (ht : t≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0) (hA : 4*t^2+2*t+1≠0) :
    finalMultiplier t*certValue0 t f h g k = finalR t+finalFA t*f+finalTA t*h+finalFB t*g+finalTB t*k := by
  dsimp [finalMultiplier,certValue0,finalR,finalFA,finalTA,finalFB,finalTB,betaPolynomial]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,h2,hp2,hA,h2n,hp2n,hAn]
  ring
end
end A264946Proof
