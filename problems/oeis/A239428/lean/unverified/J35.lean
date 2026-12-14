import J34
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

open Real (exp)

theorem high_bound (hl : n ≤ 32*d) :
    (1+16641*rho^repeats d)^n ≤ 3/2 := by
  let x := 16641*rho^repeats d
  have hx : 0 ≤ x := by unfold x rho;positivity
  have h₁ : 1+x ≤ exp x := by linarith only [Real.add_one_le_exp x]
  have ht : (n:ℝ)*x ≤ 1/3 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hl : (n:ℝ) ≤ 32*d) hx).trans (exponent d)
  apply (pow_le_pow_left₀ (by positivity) h₁ n).trans
  rw [← Real.exp_nat_mul]
  apply (Real.exp_le_exp.mpr ht).trans
  have h₂ := Real.add_one_le_exp (-(1/3))
  rw [Real.exp_neg] at h₂
  have hh : 1 ≤ 3/2*(exp (1/3))⁻¹ := by linarith
  exact (le_div_iff₀ (by positivity : (0:ℝ)<2)).mpr (by
    field_simp at hh
    linarith)

theorem mass_mu (ha : A.Nonempty) :
    (∑ z, ‖mu A z‖^2) * A.card = (P:ℝ) := by
  let v : ZMod P → ℂ := fun x => if x ∈ A then 1 else 0
  have hm (z : ZMod P) : mu A z * (A.card:ℂ) = Spectrum.synth v z := by
    have := card_pos.mpr ha
    rw [mu,div_mul_cancel₀ _ (by exact_mod_cast this.ne' : (A.card:ℂ) ≠ 0)]
    simp only [Spectrum.synth,v,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
    apply sum_congr rfl
    intro x hx
    rw [mul_comm]
  have hv : ∑ i, ‖v i‖^2 = (A.card:ℝ) := by
    have h (i) : ‖v i‖^2 = if i ∈ A then (1:ℝ) else 0 := by unfold v;split <;> simp
    simp [h]
  have he := Spectrum.parseval v
  simp only [← hm,norm_mul,Complex.norm_natCast,mul_pow,← sum_mul,hv] at he
  apply le_antisymm <;>
    apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)) <;>
    linarith only [he]

end
end A239428.Cyclic
