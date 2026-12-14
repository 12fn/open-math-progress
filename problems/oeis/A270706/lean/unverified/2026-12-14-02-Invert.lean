import Ram
namespace A270706
open Finset ArithmeticFunction
open scoped ArithmeticFunction
noncomputable section

def ramAF (m : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun d => ram d m, by simp [ram,nums]⟩

lemma ram_moebius (q : ℕ) (m : ℤ) :
    ram q m = ∑ z ∈ q.divisorsAntidiagonal,
      (if (z.1:ℤ) ∣ m then (z.1:ℝ) else 0)*(moebius z.2:ℝ) := by
  have he : ((ramAF m * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) *
      (moebius : ArithmeticFunction ℝ)) = ramAF m := by
    rw [mul_assoc,coe_zeta_mul_coe_moebius,mul_one]
  change ramAF m q = _
  rw [←he,ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro z hz
  have hz0 := (Nat.mem_divisorsAntidiagonal.mp hz)
  have h : 0 < z.1 := by
    by_contra! hh
    have h0 : z.1 = 0 := by omega
    exact hz0.2 (by rw [←hz0.1,h0,zero_mul])
  rw [coe_mul_zeta_apply]
  change (∑ d ∈ z.1.divisors, ram d m)*_ = _
  rw [ram_div h]
  rfl

end
end A270706
#print axioms A270706.ram_moebius
