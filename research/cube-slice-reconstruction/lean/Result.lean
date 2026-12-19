import Section

noncomputable section
namespace Cube

def chart {c : ℕ} (f : E → Fin c → ℝ)
    (add : ∀ x y i, f (x+y) i - f 0 i = (f x i - f 0 i) + (f y i - f 0 i))
    (scale : ∀ (t : ℝ) x i, f (t • x) i - f 0 i = t * (f x i - f 0 i)) :
    Chart c :=
  let d : E →ₗ[ℝ] (Fin c → ℝ) := {
    toFun := fun x => f x - f 0
    map_add' := fun x y => funext (add x y)
    map_smul' := fun t x => funext (scale t x) }
  let g : E →ᵃ[ℝ] (Fin c → ℝ) := AffineMap.mk' f d 0 (by
    intro x
    rw [vsub_eq_sub, vadd_eq_add, sub_zero]
    exact (sub_add_cancel (f x) (f 0)).symm)
  (AffineMap.id ℝ E).prod g

local macro "affine_arith" : tactic =>
  `(tactic| (intros; rename_i i; fin_cases i <;> simp <;> ring))

def a2 : Chart 2 :=
  chart (fun p => ![p 1 - p 2 + p 3, (1 + p 0 + p 2 - p 3)/2])
    (by affine_arith) (by affine_arith)
def b2 : Chart 2 :=
  chart (fun p => ![(p 0 + 2*p 1 + p 2)/2, p 0 + p 2 + p 3 - 1])
    (by affine_arith) (by affine_arith)
def a3 : Chart 3 :=
  chart (fun p => ![p 1 - p 2 + p 3, (1 + p 0 + p 2 - p 3)/2, 1/2])
    (by affine_arith) (by affine_arith)
def b3 : Chart 3 :=
  chart (fun p => ![(p 0 + 2*p 1 + p 2)/2, p 0 + p 2 + p 3 - 1, 1/2])
    (by affine_arith) (by affine_arith)

local macro "check_box" : tactic =>
  `(tactic| (
    refine ⟨fun _ => rfl, ?_⟩
    intro x
    simp [box, region, U, LP, LQ, a2, b2, a3, b3, chart, Fin.forall_fin_succ, AffineMap.mk']
    constructor <;> intro h <;> repeat' first | constructor | linarith))

theorem fitA2 : Fits a2 LP := by check_box
theorem fitB2 : Fits b2 LQ := by check_box
theorem fitA3 : Fits a3 LP := by check_box
theorem fitB3 : Fits b3 LQ := by check_box

/-- Negative answer to Question 7.3 in both codimensions. -/
theorem question73 : Failure 2 ∧ Failure 3 :=
  ⟨failureOf fitA2 fitB2, failureOf fitA3 fitB3⟩

#print axioms question73
end Cube
