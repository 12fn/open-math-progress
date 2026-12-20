import Verify

namespace UPB

/-- Necessary conditions on square roots of outcome probabilities
for unnormalized inputs. -/
def Feasible (A B : Row → Row → ℤ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (p : Row → Ω → ℝ),
    (∀ i, ∑ w, p i w ^ 2 = (A i i : ℝ)) ∧
    (∀ i j, (|A i j| : ℤ) ≤ (∑ w, p i w * p j w : ℝ)) ∧
    (∀ i j, i ≠ j → B i j ≠ 0 → ∀ w, p i w = 0 ∨ p j w = 0)

lemma localBound (a b c d : ℝ) (u : a = 0 ∨ d = 0) (v : b = 0 ∨ c = 0) :
    2 * (a*b + a*c + b*d + c*d) ≤ a^2 + b^2 + c^2 + d^2 := by
  have ad : a*d = 0 := mul_eq_zero.mpr u
  have bc : b*c = 0 := mul_eq_zero.mpr v
  nlinarith only [ad, bc, sq_nonneg (a + d - (b + c))]

def violated (A B : Row → Row → ℤ) (a b c d : Row) : Prop :=
  a ≠ d ∧ b ≠ c ∧ B a d ≠ 0 ∧ B b c ≠ 0 ∧
  A a a + A b b + A c c + A d d < 2 * (|A a b| + |A a c| + |A b d| + |A c d|)

instance (A B : Row → Row → ℤ) (a b c d : Row) : Decidable (violated A B a b c d) := by
  unfold violated; infer_instance

lemma obstruction (A B : Row → Row → ℤ) (a b c d : Row) (h : violated A B a b c d) :
    ¬ Feasible A B := by
  rintro ⟨Ω, inst, p, diag, lower, exclude⟩
  obtain ⟨u,v,s,t,gt⟩ := h
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun w _ =>
    localBound _ _ _ _ (exclude a d u s w) (exclude b c v t w))
  rw [← Finset.mul_sum] at bound
  simp only [Finset.sum_add_distrib, diag] at bound
  have strict := (Int.cast_lt (R := ℝ)).mpr gt
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at strict
  linarith only [bound, strict, lower a b, lower a c, lower b d, lower c d]

theorem neither : ¬ Feasible (gram bad [1,2,3,4]) (gram bad [5,6,7]) ∧
    ¬ Feasible (gram bad [5,6,7]) (gram bad [1,2,3,4]) := by
  exact ⟨obstruction _ _ 0 1 7 8 (by decide +kernel),
         obstruction _ _ 0 2 3 7 (by decide +kernel)⟩
end UPB
#print axioms UPB.neither
