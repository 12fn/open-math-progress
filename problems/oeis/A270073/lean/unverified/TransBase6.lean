import JumpMain6
namespace FourSquareRefinement.Transfer
open Finset Real Weight
open scoped ArithmeticFunction
variable {N M A B X L i j n : ℕ} {f g h r : ArithmeticFunction ℝ}

noncomputable def twistLog (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => log n*f n,by simp⟩

noncomputable def kernel (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => Λ n*f n,by simp⟩

lemma deriv (f g : ArithmeticFunction ℝ) :
    twistLog (f*g)=twistLog f*g+f*twistLog g := by
  ext n
  rw [ArithmeticFunction.add_apply,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  change log n*((f*g) n)=_
  rw [ArithmeticFunction.mul_apply,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨d,i⟩ h
  simp only [twistLog,ArithmeticFunction.coe_mk]
  obtain ⟨rfl,hp⟩ := Nat.mem_divisorsAntidiagonal.mp h
  have hh := mul_ne_zero_iff.mp hp
  rw [Nat.cast_mul,log_mul (by exact_mod_cast hh.1) (by exact_mod_cast hh.2)]
  ring

lemma log_eq (hf : ∀ a b : ℕ, f (a*b)=f a*f b) : twistLog f=kernel f*f := by
  ext n
  rw [ArithmeticFunction.mul_apply]
  simp only [twistLog,ArithmeticFunction.coe_mk,kernel]
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (Λ a*f a)*f b),
    ← ArithmeticFunction.vonMangoldt_sum,sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [mul_assoc,← hf,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]

noncomputable def base : ArithmeticFunction ℝ :=
  ⟨chi,by simp [chi]⟩

lemma base_one : base 1=1 := by simp [base,chi]

lemma base_unit : IsUnit base :=
  ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr (by rw [base_one];exact isUnit_one)

lemma quotient (f : ArithmeticFunction ℝ) : ∃ h, f=h*base := by
  obtain ⟨u,hu⟩ := base_unit
  exact ⟨f*↑u⁻¹,by rw [← hu,mul_assoc,Units.inv_mul,mul_one]⟩

lemma quotient_log (hf : ∀ a b : ℕ, f (a*b)=f a*f b) (he : f=h*base) :
    twistLog h=h*(kernel f-kernel base) := by
  have hh := log_eq hf
  rw [he,deriv,log_eq (f:=base) chi_mul,← he] at hh
  apply base_unit.mul_left_cancel
  rw [he] at hh ⊢
  linear_combination hh

end FourSquareRefinement.Transfer
