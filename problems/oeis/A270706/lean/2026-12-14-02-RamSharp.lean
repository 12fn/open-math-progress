import Invert
import Residue
namespace A270706
open Finset ArithmeticFunction
open scoped ArithmeticFunction
noncomputable section

def ramCost (n q : ℕ) : ℝ :=
  ∑ i ∈ q.divisorsAntidiagonal, ((rootsAt n i.1).card:ℝ) / i.2

lemma ramCost_pos (n q : ℕ) : 0 ≤ ramCost n q := sum_nonneg fun _ _ => by positivity

lemma prim_inv (n q : ℕ) : primitiveAF n q =
    ∑ i ∈ q.divisorsAntidiagonal, ((rootsAt n i.1).card:ℝ)*(moebius i.2:ℝ) := by
  rw [primitiveAF,ArithmeticFunction.mul_apply]
  rfl

def signedSegment (n q X : ℕ) (A : ℤ) : ℝ :=
  ∑ i ∈ range X, ram q (shift n (A+i+1))

lemma segment_inv (n q X : ℕ) (A : ℤ) :
    signedSegment n q X A = ∑ z ∈ q.divisorsAntidiagonal,
      z.1 * incidences n z.1 X A * (moebius z.2:ℝ) := by
  unfold signedSegment
  simp_rw [ram_moebius]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  simp only [incidences,hit,mul_sum,sum_mul,mul_ite,mul_one,mul_zero]

lemma factor_pos {q : ℕ} {z : ℕ × ℕ} (hz : z ∈ q.divisorsAntidiagonal) :
    0 < z.1 ∧ 0 < z.2 ∧ (q:ℝ) = z.1*(z.2:ℝ) := by
  obtain ⟨he,hq⟩ := Nat.mem_divisorsAntidiagonal.mp hz
  have hp : 0 < z.1*z.2 := he.symm ▸ Nat.pos_of_ne_zero hq
  exact ⟨Nat.pos_of_mul_pos_right hp,Nat.pos_of_mul_pos_left hp,by exact_mod_cast he.symm⟩

lemma signed_segment_bound (n q X : ℕ) (A : ℤ) :
    |signedSegment n q X A - X*primitiveAF n q| ≤ q*ramCost n q := by
  rw [segment_inv,prim_inv,ramCost,mul_sum,←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro z hz
  obtain ⟨h1,h2,he⟩ := factor_pos hz
  have h1' : 0 < (z.1:ℝ) := by positivity
  have h2' : 0 < (z.2:ℝ) := by positivity
  have hμ : |(moebius z.2:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  let r : ℝ := (rootsAt n z.1).card
  let w := incidences n z.1 X A
  change |z.1*w*(moebius z.2:ℝ)-X*(r*(moebius z.2:ℝ))| ≤ q*(r/z.2)
  rw [show (z.1:ℝ)*w*(moebius z.2:ℝ)-X*(r*(moebius z.2:ℝ)) =
      z.1*(w-r*(X/z.1:ℝ))*(moebius z.2:ℝ) by field_simp,
    abs_mul,abs_mul,Nat.abs_cast,he]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (incidences_error h1 n X A)
    h1'.le) hμ (abs_nonneg _) (by positivity))
  unfold r
  exact le_of_eq (by field_simp)

end
end A270706
