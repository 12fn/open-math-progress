import Plane
namespace Pent
noncomputable section
open Real

/-- Two roof normals at ±36° and two lower normals at ±108° from the positive
vertical, together with the downward normal. All offsets are the apothem. -/
def unitPentagon : Set Point :=
  let θ := π/5
  let d := 1/(2*tan θ)
  {q | -q.2 ≤ d ∧
    -sin (2*θ)*q.1 - cos (2*θ)*q.2 ≤ d ∧
    sin (2*θ)*q.1 - cos (2*θ)*q.2 ≤ d ∧
    -sin θ*q.1 + cos θ*q.2 ≤ d ∧
    sin θ*q.1 + cos θ*q.2 ≤ d}

lemma cosE : G*cos (π/5) = 1 := by
  rw [cos_pi_div_five]
  unfold G
  rw [rt]
  linarith [sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

lemma sinE : G*sin (π/5) = r := by
  have h : 0 < G*sin (π/5) :=
    mul_pos Gp (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos]))
  have e : (G*sin (π/5))^2 = r^2 := by
    have eq := congrArg (· ^ 2) cosE
    linarith only [eq, G2, congrArg (G^2 * ·) (sin_sq_add_cos_sq (π/5))]
  nlinarith [rp]

lemma tanE : tan (π/5) = r := by
  have cp : 0 < cos (π/5) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  rw [tan_eq_sin_div_cos, div_eq_iff cp.ne']
  apply mul_left_cancel₀ Gp.ne'
  linarith only [sinE, congrArg (· * r) cosE]

lemma sin2E : (r+p)*sin (2*(π/5)) = 1 := by
  have eq : 2*r*(r+p) = G^2 := by linarith [pEq,G2]
  rw [sin_two_mul]
  apply mul_left_cancel₀ (pow_ne_zero 2 Gp.ne')
  calc
    _ = 2*r*(r+p)*(G*cos (π/5)) := by
      linarith only [congrArg (· * (2*(r+p)*G*cos (π/5))) sinE]
    _ = _ := by rw [cosE,eq]

lemma cos2E : (r+p)*cos (2*(π/5)) = p := by
  rw [cos_two_mul]
  apply mul_left_cancel₀ (pow_ne_zero 2 Gp.ne')
  linarith only [congrArg (· * (r+p)) (congrArg (· ^ 2) cosE),
    congrArg (· * (r+2*p)) G2, congrArg (· * r) pEq]

theorem board_eq : unitPentagon = board := by
  ext q
  simp only [unitPentagon, Set.mem_ofPred_eq, board, tanE, ← show R = 1/(2*r) from rfl]
  have k : 0 < r+p := by linarith [rp,p0]
  refine and_congr_right fun _ => and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · rw [← mul_le_mul_iff_right₀ k, mul_sub, ← mul_assoc, mul_neg, sin2E, ← mul_assoc, cos2E, D]
    simp
  · rw [← mul_le_mul_iff_right₀ k, mul_sub, ← mul_assoc, sin2E, ← mul_assoc, cos2E, D]
    simp
  · rw [← mul_le_mul_iff_right₀ Gp, mul_add, ← mul_assoc, mul_neg, sinE, ← mul_assoc, cosE, T]
    simp
  · rw [← mul_le_mul_iff_right₀ Gp, mul_add, ← mul_assoc, sinE, ← mul_assoc, cosE, T]
    simp
end
end Pent
