import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

open Real Function
namespace HillFrames
noncomputable section

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- First and second columns of a rotation in the frame x,y. -/
def first (x y : E) (a : ℝ) := cos a • x + sin a • y
def second (x y : E) (a : ℝ) := -sin a • x + cos a • y

/-- V denotes the inverse return. -/
theorem backward (V : E →ₗ[ℝ] E) (x y : E) (θ : ℝ)
    (hx : V x = first x y (-θ)) (hy : V y = second x y (-θ))
    (d : ℕ) (s : ℝ) :
    V^[d] (first x y s) = first x y (s - d * θ) ∧
    V^[d] (second x y s) = second x y (s - d * θ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih.1, ih.2, Nat.cast_succ,
      show s - (d + 1 : ℝ) * θ = (s - d * θ) + (-θ) by ring]
    simp only [first, second, map_add, map_smul, hx, hy, cos_add, sin_add]
    constructor <;> module

/-- The two columns after pulling back by half the return angle and
shooting forwards are signed eigenvectors of the target reverser.
The last two identities give both possible forbidden components. -/
theorem endpoint (V A : E →ₗ[ℝ] E) (B : F →ₗ[ℝ] F) (H : E →ₗ[ℝ] F)
    (x y : E) (θ : ℝ) (d : ℕ)
    (hx : V x = first x y (-θ)) (hy : V y = second x y (-θ))
    (ax : A x = x) (ay : A y = -y)
    (rev : ∀ z, B (H z) = H (V^[d] (A z))) :
    let a := d * θ / 2
    let b := H (first x y (-a))
    let c := H (second x y (-a))
    B b = b ∧ B c = -c ∧ H x = cos a • b + sin a • c ∧
    (1/2:ℝ) • (H x - B (H x)) = sin a • c ∧
    (1/2:ℝ) • (H x + B (H x)) = cos a • b := by
  let a := d * θ / 2
  have ang : a - d * θ = -a := by dsimp [a]; ring
  have neg (n : ℕ) (z : E) : V^[n] (-z) = -V^[n] z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, map_neg]
  have af : A (first x y (-a)) = first x y a := by
    simp [first, ax, ay]
  have as' : A (second x y (-a)) = -second x y a := by
    simp only [second, map_add, map_smul, ax, ay, sin_neg, cos_neg]
    module
  have eb : B (H (first x y (-a))) = H (first x y (-a)) := by
    rw [rev, af, (backward V x y θ hx hy d a).1, ang]
  have ec : B (H (second x y (-a))) = -H (second x y (-a)) := by
    rw [rev, as', neg, (backward V x y θ hx hy d a).2, ang, map_neg]
  have split : H x = cos a • H (first x y (-a)) + sin a • H (second x y (-a)) := by
    simp only [first, second, cos_neg, sin_neg, map_add, map_smul]
    calc
      H x = (sin a ^ 2 + cos a ^ 2) • H x := by rw [sin_sq_add_cos_sq, one_smul]
      _ = _ := by module
  refine ⟨eb, ec, split, ?_, ?_⟩
  all_goals
    rw [split, map_add, map_smul, map_smul, eb, ec]
    unfold a
    module

/-- The two off-block slopes must agree for different eigenvalues:
Ω((1,0,0,k),(0,1,l,0)) = l - k. -/
theorem swap {s t k l : ℝ} (gap : s ≠ t)
    (adjoint : s * (l - k) = t * (l - k)) : l = k := by
  have h : (s-t)*(l-k) = 0 := by rw [sub_mul, adjoint, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr gap))

end
end HillFrames
#print axioms HillFrames.backward
#print axioms HillFrames.endpoint
#print axioms HillFrames.swap
