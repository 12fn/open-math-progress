import D48
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open AddChar ZMod

def synth (w : ZMod P → ℂ) (t : ZMod P) : ℂ :=
  ∑ z, w z * stdAddChar (z*t)

theorem orth (a : ZMod P) :
    ∑ t : ZMod P, stdAddChar (a*t) = if a=0 then (P:ℂ) else 0 := by
  split_ifs with h
  · simp only [h,zero_mul,map_zero_eq_one,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar P h)

theorem ortho (a b : ZMod P) :
    ∑ t : ZMod P, stdAddChar (a*t) * conj (stdAddChar (b*t)) =
      if a=b then (P:ℂ) else 0 := by
  simp only [← map_neg_eq_conj,← map_add_eq_mul,← neg_mul,← add_mul,← sub_eq_add_neg,
    orth,sub_eq_zero]

theorem energy {ι : Type*} [Fintype ι] (a : ι → ZMod P) (w : ι → ℂ) :
    ((∑ t : ZMod P, ‖∑ i, w i * stdAddChar (a i*t)‖^2 : ℝ):ℂ) =
      (P:ℂ) * ∑ i, ∑ j, if a j=a i then w j * conj (w i) else 0 := by
  simp only [Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,map_sum,map_mul,
    sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  calc
    _ = w j * conj (w i) * ∑ t : ZMod P, stdAddChar (a j*t)*conj (stdAddChar (a i*t)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      ring
    _ = _ := by rw [ortho];split <;> ring

theorem parseval (w : ZMod P → ℂ) :
    ∑ t : ZMod P, ‖synth w t‖^2 = P * ∑ i, ‖w i‖^2 := by
  apply Complex.ofReal_injective
  unfold synth
  rw [energy (fun i => i) w]
  simp [Complex.mul_conj,Complex.sq_norm]

end

end A239428.Spectrum
