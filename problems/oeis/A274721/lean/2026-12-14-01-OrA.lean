import Check4
namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

def lin (a b : ℂ) : ℂ[X] := C a + C b * X

def block (N i : ℕ) (a b c d : ℂ) := (lin a b)^i * (lin c d)^(N-i)
def P (N e : ℕ) := block N e 1 (-1) 1 1

theorem degree_block (hi : i ≤ N) (a b c d : ℂ) :
    (block N i a b c d).natDegree ≤ N := by
  have small (u v : ℂ) : (lin u v).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  apply natDegree_mul_le.trans
  rw [natDegree_pow,natDegree_pow]
  simpa [Nat.add_sub_of_le hi] using Nat.add_le_add (Nat.mul_le_mul_left i (small a b))
    (Nat.mul_le_mul_left (N-i) (small c d))

theorem lin_coeff (a b : ℂ) (N h : ℕ) :
    ((lin a b)^N).coeff h = N.choose h * b^h * a^(N-h) := by
  rw [lin,add_comm,add_pow,finsetSum_coeff]
  by_cases hh : h ≤ N
  · rw [Finset.sum_eq_single_of_mem h (Finset.mem_range.mpr (by omega))]
    · simp only [mul_pow,← map_pow,← C_eq_natCast]
      rw [mul_assoc, mul_assoc,coeff_C_mul,← map_mul,coeff_X_pow_mul',if_pos le_rfl]
      rw [Nat.sub_self,coeff_C,if_pos rfl]
      ring
    · intro l _ ne
      simp only [mul_pow,← map_pow,← C_eq_natCast]
      rw [mul_assoc,mul_assoc,coeff_C_mul,← map_mul,coeff_X_pow_mul']
      split
      · rw [coeff_C, if_neg (by omega),mul_zero]
      · rw [mul_zero]
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul,zero_mul]
    apply Finset.sum_eq_zero
    intro l hl
    have lt := Finset.mem_range.mp hl
    simp only [mul_pow,← map_pow,← C_eq_natCast]
    rw [mul_assoc,mul_assoc,coeff_C_mul,← map_mul,coeff_X_pow_mul',if_pos (by omega),
      coeff_C,if_neg (by omega),mul_zero]

theorem weighted (N h : ℕ) (a b c d x y : ℂ) :
    ∑ i ∈ Finset.range (N+1), (N.choose i : ℂ) * x^i * y^(N-i) *
      (block N i a b c d).coeff h =
      (N.choose h : ℂ) * (x*b+y*d)^h * (x*a+y*c)^(N-h) := by
  rw [← lin_coeff]
  have id1 : lin (x*a+y*c) (x*b+y*d) = C x * lin a b + C y * lin c d := by
    simp only [lin,map_add,map_mul]
    ring
  rw [id1,add_pow,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow,mul_pow,← map_pow,← map_pow,← C_eq_natCast]
  rw [show C (x^i) * lin a b^i * (C (y^(N-i)) * lin c d^(N-i)) * C (N.choose i:ℂ) =
    C ((N.choose i:ℂ)*x^i*y^(N-i)) * block N i a b c d by
      simp only [map_mul,block];ring,coeff_C_mul]

theorem p_eval (N e : ℕ) (z : ℂ) :
    (P N e).eval z = (1-z)^e * (1+z)^(N-e) := by
  simp [P,block,lin,sub_eq_add_neg]

theorem p_real (N e h : ℕ) : conj ((P N e).coeff h) = (P N e).coeff h := by
  rw [← coeff_map]
  simp [P,block,lin]

theorem ortho (hh : h ≤ N) :
    ∑ e ∈ Finset.range (N+1), (N.choose e : ℝ) * ‖(P N e).coeff h‖^2 =
      2^N * (N.choose h:ℝ) := by
  have a : ∑ e ∈ Finset.range (N+1),
      C ((N.choose e:ℂ)*(P N e).coeff h) * P N e =
      C ((2:ℂ)^N * N.choose h) * X^h := by
    apply Polynomial.funext
    intro z
    rw [eval_finsetSum]
    simp only [eval_mul,eval_C,p_eval,eval_pow,eval_X]
    have t := weighted N h 1 (-1) 1 1 (1-z) (1+z)
    rw [show (1-z)*(-1)+(1+z)*1 = 2*z by ring,
      show (1-z)*1+(1+z)*1 = 2 by ring,mul_pow] at t
    rw [show (2:ℂ)^N = 2^h*2^(N-h) by rw [← pow_add,Nat.add_sub_of_le hh]]
    convert t using 1
    · apply Finset.sum_congr rfl
      intro i _
      unfold P
      ring
    · ring
  have b := congrArg (fun f : ℂ[X] => f.coeff h) a
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow,if_true,mul_one] at b
  apply Complex.ofReal_injective
  push_cast
  refine Eq.trans ?_ b
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc,← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,p_real]

end
end OMA.A274721.Rotation
