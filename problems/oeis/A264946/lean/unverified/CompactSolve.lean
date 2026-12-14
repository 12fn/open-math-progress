namespace A264946Proof
noncomputable section
variable {F : Type*} [Field F] [CharZero F]
lemma compact_from_relations (a f h u v w : F) (ha : a≠0)
    (h1 : a*u=9*a*f+(27*a-1)*h)
    (h2 : 6*a^2*v=18*a*f+(27*a-1)*h-12*a)
    (h3 : 30*a^2*w=6*a*(108*a+1)*f+(27*a-1)*(81*a+1)*h) :
    u=compactH1 a⁻¹ f h ∧ v=compactH2 a⁻¹ f h ∧ w=compactH3 a⁻¹ f h := by
  constructor
  · apply mul_left_cancel₀ ha
    rw [h1]
    dsimp [compactH1]
    field_simp
    ring
  constructor
  · apply mul_left_cancel₀ (show 6*a^2≠0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
    rw [h2]
    dsimp [compactH2]
    field_simp
    ring
  · apply mul_left_cancel₀ (show 30*a^2≠0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
    rw [h3]
    dsimp [compactH3]
    field_simp
    ring
end
end A264946Proof
