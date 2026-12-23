import LorenzStable
set_option maxHeartbeats 4000000
namespace LorenzMean

/-- General even quartic in `X`, `D = Y - X`, `W = 1 - Z`, with coefficients `c`. -/
noncomputable def G4 (c : ℕ → ℝ) (X D W : ℝ) : ℝ := D^4*(c 7) + D^3*X*(c 11) + D^2*W^2*(c 6) + D^2*W*(c 5) + D^2*X^2*(c 15) + D^2*(c 4) + D*W^2*X*(c 10) + D*W*X*(c 9) + D*X^3*(c 16) + D*X*(c 8) + W^4*(c 3) + W^3*(c 2) + W^2*X^2*(c 14) + W^2*(c 1) + W*X^2*(c 13) + W*(c 0) + X^4*(c 17) + X^2*(c 12)
noncomputable def G4X (c : ℕ → ℝ) (X D W : ℝ) : ℝ := D^3*(c 11) + 2*D^2*X*(c 15) + D*W^2*(c 10) + D*W*(c 9) + 3*D*X^2*(c 16) + D*(c 8) + 2*W^2*X*(c 14) + 2*W*X*(c 13) + 4*X^3*(c 17) + 2*X*(c 12)
noncomputable def G4D (c : ℕ → ℝ) (X D W : ℝ) : ℝ := 4*D^3*(c 7) + 3*D^2*X*(c 11) + 2*D*W^2*(c 6) + 2*D*W*(c 5) + 2*D*X^2*(c 15) + 2*D*(c 4) + W^2*X*(c 10) + W*X*(c 9) + X^3*(c 16) + X*(c 8)
noncomputable def G4W (c : ℕ → ℝ) (X D W : ℝ) : ℝ := 2*D^2*W*(c 6) + D^2*(c 5) + 2*D*W*X*(c 10) + D*X*(c 9) + 4*W^3*(c 3) + 3*W^2*(c 2) + 2*W*X^2*(c 14) + 2*W*(c 1) + X^2*(c 13) + (c 0)
/-- Derivative of `G4 c` along the scaled flow. -/
noncomputable def LG (s b q : ℝ) (c : ℕ → ℝ) (X D W : ℝ) : ℝ :=
  G4X c X D W * (s * D) + G4D c X D W * (q * X * W - (s + 1) * D)
    - G4W c X D W * (b * (X ^ 2 - 1 + X * D + W))

lemma LG_lin (s b q : ℝ) (c e : ℕ → ℝ) (l X D W : ℝ) :
    LG s b q (fun i => c i + l * e i) X D W = LG s b q c X D W + l * LG s b q e X D W := by
  simp only [LG, G4X, G4D, G4W]; ring

/-- The link identity: the gap is a multiple of `ω² φ² - φ'²` plus a derivative. -/
lemma link {s b q d : ℝ} (hs : 0 < s) (hb : 0 < b) (hq : 0 < q) (hd : 0 < d) (hdd : d = 2 * s - b)
    (hn : 0 < s - b - 1) :
    ∃ c : ℕ → ℝ, ∀ X D W : ℝ, 1 - X ^ 2 * (1 - W) =
      b * (s - b - 1) / (2 * s * (s + 1) * d ^ 2) *
        (2 * s * b * (s + 1) / (s - b - 1) * (X ^ 2 - 1 + 2 * s / b * W) ^ 2
          - (2 * s * (X ^ 2 - 1 + W)) ^ 2) + LG s b q c X D W := by
  have hs1 : s + 1 ≠ 0 := by positivity
  obtain ⟨c, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17⟩ : ∃ c : ℕ → ℝ, c 0 = 2*s*(-b^2 - b*s - 3*b + 2*s^2 + 2*s)/(b*d^2*(s + 1)) ∧ c 1 = s*(b^2 - b*s + b + 2*s^2 + 2*s)/(b*d^2*(s + 1)) ∧ c 2 = 0 ∧ c 3 = 0 ∧ c 4 = s/(q*(s + 1)) ∧ c 5 = 0 ∧ c 6 = 0 ∧ c 7 = 0 ∧ c 8 = 2/q ∧ c 9 = 0 ∧ c 10 = 0 ∧ c 11 = 0 ∧ c 12 = (-b^2*q*s + b^2*s^2 + 2*b^2*s + b^2 - b*q*s^2 - 3*b*q*s - 4*b*s^3 - 8*b*s^2 - 4*b*s + 2*q*s^3 + 2*q*s^2 + 4*s^4 + 8*s^3 + 4*s^2)/(q*s*d^2*(s + 1)) ∧ c 13 = -(-3*b*s - b + 2*s^2 - 2*s)/(d^2*(s + 1)) ∧ c 14 = 0 ∧ c 15 = 0 ∧ c 16 = 0 ∧ c 17 = -b*(-3*b*s - b + 2*s^2 - 2*s)/(4*s*d^2*(s + 1)) := ⟨fun i => match i with | 0 => 2*s*(-b^2 - b*s - 3*b + 2*s^2 + 2*s)/(b*d^2*(s + 1)) | 1 => s*(b^2 - b*s + b + 2*s^2 + 2*s)/(b*d^2*(s + 1)) | 2 => 0 | 3 => 0 | 4 => s/(q*(s + 1)) | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 2/q | 9 => 0 | 10 => 0 | 11 => 0 | 12 => (-b^2*q*s + b^2*s^2 + 2*b^2*s + b^2 - b*q*s^2 - 3*b*q*s - 4*b*s^3 - 8*b*s^2 - 4*b*s + 2*q*s^3 + 2*q*s^2 + 4*s^4 + 8*s^3 + 4*s^2)/(q*s*d^2*(s + 1)) | 13 => -(-3*b*s - b + 2*s^2 - 2*s)/(d^2*(s + 1)) | 14 => 0 | 15 => 0 | 16 => 0 | 17 => -b*(-3*b*s - b + 2*s^2 - 2*s)/(4*s*d^2*(s + 1)) | _ => 0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨c, fun X D W => ?_⟩
  have e0 : b * (s - b - 1) / (2 * s * (s + 1) * d ^ 2) *
        (2 * s * b * (s + 1) / (s - b - 1) * (X ^ 2 - 1 + 2 * s / b * W) ^ 2
          - (2 * s * (X ^ 2 - 1 + W)) ^ 2) = (b ^ 2 * (X ^ 2 - 1 + 2 * s / b * W) ^ 2
          - 2 * s * b * (s - b - 1) / (s + 1) * (X ^ 2 - 1 + W) ^ 2) / d ^ 2 := by
    have := hn.ne'
    field_simp
  rw [e0]
  obtain ⟨v, hv⟩ : ∃ v, s = v * b := ⟨s / b, by field_simp⟩
  have r0 : -2*(d^2)⁻¹*(s+1)⁻¹*b^2*s + 2*(d^2)⁻¹*(s+1)⁻¹*b*s^2 - 2*(d^2)⁻¹*(s+1)⁻¹*b*s - (d^2)⁻¹*b^2 - b*(c 0) + 1 = 0 := by
    rw [g0]; field_simp <;> (try rw [hdd]) <;> ring
  have r1 : 4*(d^2)⁻¹*(s+1)⁻¹*b^2*s - 4*(d^2)⁻¹*(s+1)⁻¹*b*s^2 + 4*(d^2)⁻¹*(s+1)⁻¹*b*s + 4*(d^2)⁻¹*b^2*v + b*(c 0) - 2*b*(c 1) = 0 := by
    have hv2 : v = s / b := by rw [hv]; field_simp
    rw [hv2, g0, g1]; field_simp <;> (try rw [hdd]) <;> ring
  have r2 : -2*(d^2)⁻¹*(s+1)⁻¹*b^2*s + 2*(d^2)⁻¹*(s+1)⁻¹*b*s^2 - 2*(d^2)⁻¹*(s+1)⁻¹*b*s - 4*(d^2)⁻¹*b^2*v^2 + 2*b*(c 1) - 3*b*(c 2) = 0 := by
    have hv2 : v = s / b := by rw [hv]; field_simp
    rw [hv2, g1, g2]; field_simp <;> (try rw [hdd]) <;> ring
  have r3 : 3*b*(c 2) - 4*b*(c 3) = 0 := by
    rw [g2, g3]; field_simp <;> (try rw [hdd]) <;> ring
  have r4 : 4*b*(c 3) = 0 := by
    rw [g3]; field_simp <;> (try rw [hdd]) <;> ring
  have r5 : -b*(c 5) + 2*(c 4)*s + 2*(c 4) - (c 8)*s = 0 := by
    rw [g4, g5, g8]; field_simp <;> (try rw [hdd]) <;> ring
  have r6 : b*(c 5) - 2*b*(c 6) + 2*(c 5)*s + 2*(c 5) - (c 9)*s = 0 := by
    rw [g5, g6, g9]; field_simp <;> (try rw [hdd]) <;> ring
  have r7 : 2*b*(c 6) - (c 10)*s + 2*(c 6)*s + 2*(c 6) = 0 := by
    rw [g6, g10]; field_simp <;> (try rw [hdd]) <;> ring
  have r8 : -(c 11)*s + 4*(c 7)*s + 4*(c 7) = 0 := by
    rw [g7, g11]; field_simp <;> (try rw [hdd]) <;> ring
  have r9 : b*(c 0) - b*(c 9) - 2*(c 12)*s + (c 8)*s + (c 8) = 0 := by
    rw [g0, g8, g9, g12]; field_simp <;> (try rw [hdd]) <;> ring
  have r10 : 2*b*(c 1) - 2*b*(c 10) + b*(c 9) - 2*(c 13)*s - 2*(c 4)*q + (c 9)*s + (c 9) = 0 := by
    rw [g1, g4, g9, g10, g13]; field_simp <;> (try rw [hdd]) <;> ring
  have r11 : 2*b*(c 10) + 3*b*(c 2) + (c 10)*s + (c 10) - 2*(c 14)*s - 2*(c 5)*q = 0 := by
    rw [g2, g5, g10, g14]; field_simp <;> (try rw [hdd]) <;> ring
  have r12 : 4*b*(c 3) - 2*(c 6)*q = 0 := by
    rw [g3, g6]; field_simp <;> (try rw [hdd]) <;> ring
  have r13 : b*(c 5) + 3*(c 11)*s + 3*(c 11) - 2*(c 15)*s = 0 := by
    rw [g5, g11, g15]; field_simp <;> (try rw [hdd]) <;> ring
  have r14 : 2*b*(c 6) - 4*(c 7)*q = 0 := by
    rw [g6, g7]; field_simp <;> (try rw [hdd]) <;> ring
  have r15 : 4*(d^2)⁻¹*(s+1)⁻¹*b^2*s - 4*(d^2)⁻¹*(s+1)⁻¹*b*s^2 + 4*(d^2)⁻¹*(s+1)⁻¹*b*s + 2*(d^2)⁻¹*b^2 + b*(c 0) - b*(c 13) - 1 = 0 := by
    rw [g0, g13]; field_simp <;> (try rw [hdd]) <;> ring
  have r16 : -4*(d^2)⁻¹*(s+1)⁻¹*b^2*s + 4*(d^2)⁻¹*(s+1)⁻¹*b*s^2 - 4*(d^2)⁻¹*(s+1)⁻¹*b*s - 4*(d^2)⁻¹*b^2*v + 2*b*(c 1) + b*(c 13) - 2*b*(c 14) - (c 8)*q + 1 = 0 := by
    have hv2 : v = s / b := by rw [hv]; field_simp
    rw [hv2, g1, g8, g13, g14]; field_simp <;> (try rw [hdd]) <;> ring
  have r17 : 2*b*(c 14) + 3*b*(c 2) - (c 9)*q = 0 := by
    rw [g2, g9, g14]; field_simp <;> (try rw [hdd]) <;> ring
  have r18 : 4*b*(c 3) - (c 10)*q = 0 := by
    rw [g3, g10]; field_simp <;> (try rw [hdd]) <;> ring
  have r19 : b*(c 5) + b*(c 9) + 2*(c 15)*s + 2*(c 15) - 3*(c 16)*s = 0 := by
    rw [g5, g9, g15, g16]; field_simp <;> (try rw [hdd]) <;> ring
  have r20 : 2*b*(c 10) + 2*b*(c 6) - 3*(c 11)*q = 0 := by
    rw [g6, g10, g11]; field_simp <;> (try rw [hdd]) <;> ring
  have r21 : b*(c 13) + b*(c 9) + (c 16)*s + (c 16) - 4*(c 17)*s = 0 := by
    rw [g9, g13, g16, g17]; field_simp <;> (try rw [hdd]) <;> ring
  have r22 : 2*b*(c 10) + 2*b*(c 14) - 2*(c 15)*q = 0 := by
    rw [g10, g14, g15]; field_simp <;> (try rw [hdd]) <;> ring
  have r23 : -2*(d^2)⁻¹*(s+1)⁻¹*b^2*s + 2*(d^2)⁻¹*(s+1)⁻¹*b*s^2 - 2*(d^2)⁻¹*(s+1)⁻¹*b*s - (d^2)⁻¹*b^2 + b*(c 13) = 0 := by
    rw [g13]; field_simp <;> (try rw [hdd]) <;> ring
  have r24 : 2*b*(c 14) - (c 16)*q = 0 := by
    rw [g14, g16]; field_simp <;> (try rw [hdd]) <;> ring
  have e1 : 2 * s / b = 2 * v := by rw [hv]; field_simp
  rw [e1]
  clear g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 hdd e0 e1 hn
  simp only [LG, G4X, G4D, G4W]
  subst hv
  linear_combination (1) * r0 + (W) * r1 + (W^2) * r2 + (W^3) * r3 + (W^4) * r4 + (D^2) * r5 + (D^2*W) * r6 + (D^2*W^2) * r7 + (D^4) * r8 + (D*X) * r9 + (D*W*X) * r10 + (D*W^2*X) * r11 + (D*W^3*X) * r12 + (D^3*X) * r13 + (D^3*W*X) * r14 + (X^2) * r15 + (W*X^2) * r16 + (W^2*X^2) * r17 + (W^3*X^2) * r18 + (D^2*X^2) * r19 + (D^2*W*X^2) * r20 + (D*X^3) * r21 + (D*W*X^3) * r22 + (X^4) * r23 + (W*X^4) * r24

end LorenzMean
