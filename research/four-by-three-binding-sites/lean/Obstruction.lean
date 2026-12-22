import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Binding
variable {K : Type*} [Field K]

theorem triple {a b c d e f u v w : K}
    (h₁ : a*u + b*v + c*w = 0) (h₂ : d*u + e*v + f*w = 0)
    (hu : u ≠ 0) (hm : b*f - c*e ≠ 0) :
    v/u = (c*d-a*f)/(b*f-c*e) ∧ w/u = (a*e-b*d)/(b*f-c*e) := by
  constructor
  · apply (div_eq_div_iff hu hm).2
    linear_combination f*h₁ - c*h₂
  · apply (div_eq_div_iff hu hm).2
    linear_combination -e*h₁ + b*h₂

variable {E : Type*} [AddCommGroup E] {I T D : Type*}
  [Fintype T] [Fintype I] [DecidableEq I] [Nonempty I] [Fintype D]

/-- For each shifted row and term, put its coefficient in the designated
column, multiplying by the known value of the exponent difference. -/
def lifted (coeff : I → T → K) (dest : I → T → I)
    (rel : I → T → D → ℤ) (known : D → K) : Matrix I I K :=
  Matrix.of fun i j => ∑ t ∈ Finset.univ.filter (fun t => dest i t = j),
    coeff i t * ∏ d, known d ^ rel i t d

/-- No common torus solution whose characters take the specified values. -/
theorem obstruction (coeff : I → T → K) (dest : I → T → I)
    (rel : I → T → D → ℤ) (known : D → K)
    (basis : D → E) (shift col : I → E) (term : T → E)
    (relations : ∀ i t, shift i + term t =
      col (dest i t) + ∑ d, rel i t d • basis d)
    (nonsingular : (lifted coeff dest rel known).det ≠ 0)
    (X : E → K) (nonzero : ∀ a, X a ≠ 0)
    (mul : ∀ a b, X (a+b) = X a * X b)
    (values : ∀ d, X (basis d) = known d)
    (equations : ∀ i, ∑ t, coeff i t * X (term t) = 0) : False := by
  classical
  have one : X 0 = 1 := by
    apply mul_left_cancel₀ (nonzero 0)
    rw [← mul, zero_add, mul_one]
  have nat (n : ℕ) (a : E) : X (n • a) = X a ^ n := by
    induction n with
    | zero => simp [one]
    | succ n ih => rw [succ_nsmul, mul, ih, pow_succ]
  have power (n : ℤ) (a : E) : X (n • a) = X a ^ n := by
    cases n with
    | ofNat n => simpa using nat n a
    | negSucc n =>
      have inv (b : E) : X (-b) = (X b)⁻¹ := by
        apply mul_left_cancel₀ (nonzero b)
        rw [← mul, add_neg_cancel, one, mul_inv_cancel₀ (nonzero b)]
      rw [Int.negSucc_eq, neg_smul, inv, ← Nat.cast_succ, natCast_zsmul, nat, zpow_neg, zpow_natCast]
  have eval (g : D → ℤ) (s : Finset D) :
      X (∑ d ∈ s, g d • basis d) = ∏ d ∈ s, known d ^ g d := by
    induction s using Finset.induction_on with
    | empty => simp [one]
    | @insert d s hd ih =>
      rw [Finset.sum_insert hd, Finset.prod_insert hd, mul, ih, power, values]
  let M := lifted coeff dest rel known
  have ker : M.mulVec (fun j => X (col j)) = 0 := by
    ext i
    change ∑ j, (∑ t ∈ Finset.univ.filter (fun t => dest i t = j),
      coeff i t * ∏ d, known d ^ rel i t d) * X (col j) = 0
    calc
      _ = ∑ j, ∑ t ∈ Finset.univ.filter (fun t => dest i t = j),
          X (shift i) * (coeff i t * X (term t)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t ht
        have hj := (Finset.mem_filter.mp ht).2
        have h := congrArg X (relations i t)
        rw [hj, mul, mul, eval] at h
        rw [mul_left_comm (X (shift i)), h]
        ring
      _ = 0 := by
        rw [Finset.sum_fiberwise, ← Finset.mul_sum, equations, mul_zero]
  have inj := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 nonsingular))
  let j : I := Classical.arbitrary I
  exact nonzero (col j) (congrFun (inj (ker.trans M.mulVec_zero.symm)) j)

#print axioms triple
#print axioms obstruction
end Binding
