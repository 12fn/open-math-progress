-- lean/check.sh appends this to a copy of lean/Channel.lean and compiles it. Written by the referee.
/-- auditor restatement in raw terms, tau form of equation (2) of the paper. -/
example (a c : ℝ) (ha : 0 < a) (hb : a < 1) (hc : 0 < c) (hc' : c < a^2) :
    ∃ τ : ℝ, 0 < τ ∧
     Real.exp (2*τ/a)*(a^2-c)*(a-2) + 2*Real.exp (τ/a)*a*(a-τ*(a-1)) - a*(a^2-c) = 0 := by
  obtain ⟨r, ⟨⟨h0,h1⟩,h⟩, _⟩ := Channel.threshold ha hb hc hc'
  refine ⟨-a*Real.log r, ?_, ?_⟩
  · have := Real.log_neg h0 h1; nlinarith
  have e1 : Real.exp (-a*Real.log r/a) = r⁻¹ := by
    rw [show -a*Real.log r/a = -Real.log r by field_simp, Real.exp_neg, Real.exp_log h0]
  have e2 : Real.exp (2*(-a*Real.log r)/a) = r⁻¹^2 := by
    rw [show 2*(-a*Real.log r)/a = -Real.log r + -Real.log r by field_simp; ring, Real.exp_add, Real.exp_neg, Real.exp_log h0]; ring
  have hd : 0 < 2-a+a*r^2 := by
    have : 0 < 2-a := by linarith
    positivity
  unfold Channel.phi at h
  rw [div_eq_iff hd.ne'] at h
  rw [e1,e2]
  have hu : r*r⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  generalize r⁻¹ = u at hu ⊢
  generalize Real.log r = L at h ⊢
  linear_combination u^2*h + (2*a^2*u*(1-(1-a)*L) - (a^2-c)*a*(r*u+1))*(-1)*hu + 0*hu
example (a c q v : ℝ) (f g : ℝ → ℝ) (h : Channel.System a c q v f g) (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (1-p/a)*deriv f p + (g p - f p) ≤ v ∧ 1+(1-p/a)*deriv g p - (1-a)/a*(g p - f p) = v ∧
    (1-p)*f 0+p*g 0 - c ≤ f p ∧ (1-p)*f 1+p*g 1 ≤ g p := by
  obtain ⟨s,t,hs,ht,h1,h2,h3,h4,_⟩ := h p hp
  rw [hs.deriv, ht.deriv]; exact ⟨h1,h2,h3,h4⟩
