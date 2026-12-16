import D49
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open AddChar ZMod

def coeff (A : Finset ℕ) (Y : ℕ) (z : ZMod P) :=
  ((log Y:ℝ):ℂ)^2 / (P:ℂ) * ∑ x ∈ A, stdAddChar (z*(-(x:ZMod P)))

def power (A : Finset ℕ) (Y : ℕ) (z : ZMod P) : ℝ := ‖coeff A Y z‖^2

theorem expansion {ι : Type*} (I : Finset ι) (F : ι → ZMod P) (Y : ℕ) (t : ZMod P) :
    synth (fun z => (((log Y:ℝ):ℂ)^2/(P:ℂ))^2 *
      ∑ x ∈ I, stdAddChar (z*(-F x))) t =
      (((log Y^4/P*(I.filter fun x => F x=t).card : ℝ)):ℂ) := by
  unfold synth
  simp only [mul_assoc,sum_mul,← map_add_eq_mul,← mul_add]
  rw [← mul_sum,sum_comm]
  have h (x : ι) : ∑ z : ZMod P, stdAddChar (z*(-F x+t)) =
      if F x=t then (P:ℂ) else 0 := by
    simp_rw [mul_comm _ (-F x+t)]
    simp only [orth,neg_add_eq_zero]
  simp_rw [h]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  push_cast
  have hp : (P:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne P
  field_simp

theorem sum_series (A : Finset ℕ) (Y : ℕ) (t : ZMod P) :
    synth (fun z => coeff A Y z ^ 2) t = (counts A Y t:ℂ) := by
  rw [counts,sums,← expansion]
  congr 1
  funext z
  rw [coeff,mul_pow,sq (∑ _ ∈ A,_)]
  simp only [sum_product,sum_mul,mul_sum,← map_add_eq_mul,← mul_add,neg_add]
  rw [sum_comm]

theorem corr_series (A : Finset ℕ) (Y : ℕ) (t : ZMod P) :
    synth (fun z => (power A Y z:ℂ)) t = (corr A Y t:ℂ) := by
  rw [corr,differences,← expansion]
  congr 1
  funext z
  rw [power,Complex.sq_norm,← Complex.mul_conj,coeff,map_mul,map_div₀,map_pow,
    Complex.conj_ofReal,map_natCast,map_sum,mul_mul_mul_comm,← sq]
  simp only [sum_product,sum_mul,mul_sum,← map_neg_eq_conj,← map_add_eq_mul,← mul_neg,
    ← mul_add,neg_neg,neg_sub]
  rw [sum_comm]
  simp_rw [sub_eq_neg_add]

end

end A239428.Spectrum
