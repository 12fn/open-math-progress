namespace A264946Proof
open PowerSeries
noncomputable section
lemma arraySeries_initial : laurentEmbed arraySeries =
    certValue0 laurentT (branchF alphaPull) (branchH alphaPull) (branchF betaPull) (branchH betaPull) := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  have hd : 1-2*laurentT≠0 := by intro h; apply h2; linear_combination -h
  have he : 1+2*laurentT≠0 := by simpa [add_comm] using h3
  have hA' : 1+2*laurentT+4*laurentT^2≠0 := by convert hA using 1 <;> ring
  have hL : finalMultiplier laurentT≠0 := by
    unfold finalMultiplier
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ laurentT_ne_zero)) (pow_ne_zero _ hd)) (pow_ne_zero _ he)) (pow_ne_zero _ hA')
  apply mul_left_cancel₀ hL
  have h := congrArg laurentEmbed arraySeries_hypergeometric
  simp only [map_mul,map_add,map_finalMultiplier,map_finalR,map_finalFA,map_finalTA,map_finalFB,map_finalTB] at h
  rw [show finalMultiplier laurentT*laurentEmbed arraySeries = _ from h]
  exact (cert_initial_algebra _ _ _ _ _ laurentT_ne_zero h2 h3 hA).symm
end
end A264946Proof
