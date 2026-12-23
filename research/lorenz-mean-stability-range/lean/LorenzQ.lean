import LorenzL
set_option maxHeartbeats 4000000
namespace LorenzMean
lemma quartic {s b q k mu H P Th : ℝ} (hs : 0 < s) (hb : 0 < b) (hq : 0 < q)
    (h1 : -H*b*q*(2*s - b)*(2*b^2 + b*q + b*s + 9*b + 2*q*s + q - 7*s + 7) + 2*P*b*s*(2*b*(k - 2*s)*(b - s + 1) + mu*(b - 4*s - 2)) + 12*q*s^3*(2*s - b) = 0)
    (h3 : -H*q*(2*s - b)*(3*b*q - b*s + 5*b + q*s - 2*q + 4*s + 4) - 2*P*s*(4*b*(k - 2*s)*(s + 1) - mu*(3*b - 2*s + 4)) = 0)
    (hT : (-12*b*q*s^3*(2*s - b)*(s + 1)) * Th + (-b*(2*s - b)*(2*H*b^5*q*s + 2*H*b^5*q + H*b^4*q^2*s + H*b^4*q^2 + H*b^4*q*s^2 + 10*H*b^4*q*s + 9*H*b^4*q - H*b^3*q^2*s^2 + 6*H*b^3*q^2*s + H*b^3*q^2 - 7*H*b^3*q*s^3 - 15*H*b^3*q*s^2 - H*b^3*q*s + 7*H*b^3*q + 3*H*b^2*q^3*s^2 + 3*H*b^2*q^3*s + H*b^2*q^2*s^3 - 10*H*b^2*q^2*s^2 + H*b^2*q^2*s - 6*H*b^2*q*s^4 - 26*H*b^2*q*s^3 - 34*H*b^2*q*s^2 - 14*H*b^2*q*s - 6*H*b*q^2*s^4 - 12*H*b*q^2*s^3 - 6*H*b*q^2*s^2 + 4*P*b^4*k*s^2 + 4*P*b^4*k*s - 8*P*b^4*s^3 - 8*P*b^4*s^2 + 4*P*b^3*k*s^3 + 8*P*b^3*k*s^2 + 4*P*b^3*k*s + 2*P*b^3*mu*s^2 + 2*P*b^3*mu*s - 8*P*b^3*s^4 - 16*P*b^3*s^3 - 8*P*b^3*s^2 + 6*P*b^2*mu*q*s^2 + 6*P*b^2*mu*q*s - 10*P*b^2*mu*s^3 - 8*P*b^2*mu*s^2 + 2*P*b^2*mu*s - 12*P*b*mu*s^4 - 24*P*b*mu*s^3 - 12*P*b*mu*s^2 - 12*b^2*q*s^4 - 12*b^2*q*s^3 + 12*k^2*q*s^4 + 12*k^2*q*s^3 - 24*mu*q*s^4 - 24*mu*q*s^3)) = 0) :
    ∃ c : ℕ → ℝ, ∀ X D W : ℝ,
      (H*b^2*q^2 + 2*P*b^2*mu + mu^2) * (X ^ 2 - 1 + 2 * s / b * W) ^ 2 - Th * (2 * s * (X ^ 2 - 1 + W)) ^ 2 - LG s b q c X D W =
      (-2 * s * ((2 * s - b) * X * D - b * (X ^ 2 - 1 + W)) - k * (2 * s * (X ^ 2 - 1 + W)) + mu * (X ^ 2 - 1 + 2 * s / b * W)) ^ 2 + 2 * (2 * s - b) * b * (-2 * s * ((2 * s - b) * X * D - b * (X ^ 2 - 1 + W)) - k * (2 * s * (X ^ 2 - 1 + W)) + mu * (X ^ 2 - 1 + 2 * s / b * W)) * (P * W ^ 2)
        + H * (2 * s - b) ^ 2 * (q * W ^ 2 + b * D ^ 2) * (q * W ^ 2 + D ^ 2) := by
  obtain ⟨c, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17⟩ : ∃ c : ℕ → ℝ, c 0 = (H*b^2*q^2 + 2*P*b^2*mu - 4*Th*s^2 - 4*b^2*s^2 + 8*b*k*s^2 - 4*b*mu*s - 4*k^2*s^2 + 4*k*mu*s)/b ∧ c 1 = -(-H*b^3*q^2 + 4*H*b^2*q^2*s - 2*P*b^3*mu + 8*P*b^2*mu*s - 4*Th*b*s^2 - 4*b^3*s^2 + 8*b^2*k*s^2 - 4*b*k^2*s^2 - 8*b*mu*s^2 + 8*k*mu*s^2)/(2*b^2) ∧ c 2 = (2*s - b)*(-H*b*q^2 + 2*H*q^2*s + 4*P*b^2*s - 4*P*b*k*s + 4*P*mu*s)/(3*b) ∧ c 3 = H*q^2*(2*s - b)^2/(4*b) ∧ c 4 = -(2*s - b)*(2*H*b^5*q + H*b^4*q^2 + H*b^4*q*s + 9*H*b^4*q - 4*H*b^3*q^2*s + H*b^3*q^2 - 7*H*b^3*q*s^2 - 8*H*b^3*q*s + 7*H*b^3*q + 3*H*b^2*q^3*s + 7*H*b^2*q^2*s^2 + H*b^2*q^2*s - 6*H*b^2*q*s^3 - 20*H*b^2*q*s^2 - 14*H*b^2*q*s - 6*H*b*q^2*s^3 - 6*H*b*q^2*s^2 + 4*P*b^4*k*s - 8*P*b^4*s^2 + 4*P*b^3*k*s^2 + 4*P*b^3*k*s + 2*P*b^3*mu*s - 8*P*b^3*s^3 - 8*P*b^3*s^2 + 6*P*b^2*mu*q*s - 10*P*b^2*mu*s^2 + 2*P*b^2*mu*s - 12*P*b*mu*s^3 - 12*P*b*mu*s^2 + 12*Th*q*s^3 - 12*b^2*q*s^3 + 12*k^2*q*s^3 - 24*mu*q*s^3)/(6*b*q^2*s) ∧ c 5 = (2*s - b)*(-2*H*b^2*q - H*b*q^2 + 4*H*b*q*s + 2*H*b*q + 2*H*q^2*s - 4*H*q*s - 4*P*b*k*s + 8*P*b*s^2 + 4*P*mu*s)/(3*q) ∧ c 6 = H*q*(2*s - b)^2/2 ∧ c 7 = H*b*(2*s - b)^2/4 ∧ c 8 = -b*(2*s - b)*(-2*H*b^2*q - H*b*q^2 + H*b*q*s - 7*H*b*q + 2*H*q^2*s + 6*H*q*s^2 + 14*H*q*s - 4*P*b*k*s + 8*P*b*s^2 + 4*P*mu*s)/(3*q*s) ∧ c 9 = (2*s - b)*(-2*H*b^3*q - H*b^2*q^2 + H*b^2*q*s - 7*H*b^2*q - H*b*q^2*s + 6*H*b*q*s^2 + 14*H*b*q*s + 6*H*q^2*s^2 - 4*P*b^2*k*s + 8*P*b^2*s^2 - 2*P*b*mu*s + 12*P*mu*s^2)/(3*q*s) ∧ c 10 = H*q*(2*s - b)^2 ∧ c 11 = H*b*(2*s - b)^2 ∧ c 12 = (-2*H*b^5*q - H*b^4*q^2 + 3*H*b^4*q*s - 9*H*b^4*q - H*b^3*q^2 + 9*H*b^3*q*s^2 + 26*H*b^3*q*s - 7*H*b^3*q + 3*H*b^2*q^3*s + 12*H*b^2*q^2*s^2 + 4*H*b^2*q^2*s - 8*H*b^2*q*s^3 + 4*H*b^2*q*s^2 + 28*H*b^2*q*s - 16*H*b*q^2*s^3 - 4*H*b*q^2*s^2 - 12*H*b*q*s^4 - 40*H*b*q*s^3 - 28*H*b*q*s^2 - 4*P*b^4*k*s + 8*P*b^4*s^2 + 4*P*b^3*k*s^2 - 4*P*b^3*k*s - 2*P*b^3*mu*s - 8*P*b^3*s^3 + 8*P*b^3*s^2 + 8*P*b^2*k*s^3 + 8*P*b^2*k*s^2 + 6*P*b^2*mu*q*s + 20*P*b^2*mu*s^2 + 4*P*b^2*mu*s - 16*P*b^2*s^4 - 16*P*b^2*s^3 - 32*P*b*mu*s^3 - 8*P*b*mu*s^2 - 12*Th*q*s^3 + 12*b^2*q*s^3 - 48*b*q*s^4 - 12*k^2*q*s^3 + 12*k*mu*q*s^2 + 48*k*q*s^4 - 24*mu*q*s^3)/(6*q*s^2) ∧ c 13 = -(H*b^2*q^2 + 2*P*b^2*mu - 4*Th*s^2 - 4*b^2*s^2 + 8*b*k*s^2 - 4*b*mu*s - 4*k^2*s^2 + 4*k*mu*s)/b ∧ c 14 = (2*s - b)*(-2*H*b^2*q - H*b*q^2 + H*b*q*s - 7*H*b*q + 2*H*q^2*s + 6*H*q*s^2 + 14*H*q*s - 4*P*b*k*s + 8*P*b*s^2 + 4*P*mu*s)/(6*s) ∧ c 15 = b*(2*s - b)*(-2*H*b^2*q - H*b*q^2 - 5*H*b*q*s - 7*H*b*q + 2*H*q^2*s + 18*H*q*s^2 + 14*H*q*s - 4*P*b*k*s + 8*P*b*s^2 + 4*P*mu*s)/(6*q*s) ∧ c 16 = b*(2*s - b)*(-2*H*b^2*q - H*b*q^2 + H*b*q*s - 7*H*b*q + 2*H*q^2*s + 6*H*q*s^2 + 14*H*q*s - 4*P*b*k*s + 8*P*b*s^2 + 4*P*mu*s)/(3*q*s) ∧ c 17 = -(-2*H*b^5*q - H*b^4*q^2 + 3*H*b^4*q*s - 9*H*b^4*q - H*b^3*q^2 + 9*H*b^3*q*s^2 + 26*H*b^3*q*s - 7*H*b^3*q + 3*H*b^2*q^3*s + 12*H*b^2*q^2*s^2 + 4*H*b^2*q^2*s - 8*H*b^2*q*s^3 + 4*H*b^2*q*s^2 + 28*H*b^2*q*s - 16*H*b*q^2*s^3 - 4*H*b*q^2*s^2 - 12*H*b*q*s^4 - 40*H*b*q*s^3 - 28*H*b*q*s^2 - 4*P*b^4*k*s + 8*P*b^4*s^2 + 4*P*b^3*k*s^2 - 4*P*b^3*k*s - 2*P*b^3*mu*s - 8*P*b^3*s^3 + 8*P*b^3*s^2 + 8*P*b^2*k*s^3 + 8*P*b^2*k*s^2 + 6*P*b^2*mu*q*s + 20*P*b^2*mu*s^2 + 4*P*b^2*mu*s - 16*P*b^2*s^4 - 16*P*b^2*s^3 - 32*P*b*mu*s^3 - 8*P*b*mu*s^2 - 12*Th*q*s^3 + 12*b^2*q*s^3 - 48*b*q*s^4 - 12*k^2*q*s^3 + 12*k*mu*q*s^2 + 48*k*q*s^4 - 24*mu*q*s^3)/(12*q*s^2) := ⟨fun i => match i with | 0 => (H*b^2*q^2 + 2*P*b^2*mu - 4*Th*s^2 - 4*b^2*s^2 + 8*b*k*s^2 - 4*b*mu*s - 4*k^2*s^2 + 4*k*mu*s)/b | 1 => -(-H*b^3*q^2 + 4*H*b^2*q^2*s - 2*P*b^3*mu + 8*P*b^2*mu*s - 4*Th*b*s^2 - 4*b^3*s^2 + 8*b^2*k*s^2 - 4*b*k^2*s^2 - 8*b*mu*s^2 + 8*k*mu*s^2)/(2*b^2) | 2 => (2*s - b)*(-H*b*q^2 + 2*H*q^2*s + 4*P*b^2*s - 4*P*b*k*s + 4*P*mu*s)/(3*b) | 3 => H*q^2*(2*s - b)^2/(4*b) | 4 => -(2*s - b)*(2*H*b^5*q + H*b^4*q^2 + H*b^4*q*s + 9*H*b^4*q - 4*H*b^3*q^2*s + H*b^3*q^2 - 7*H*b^3*q*s^2 - 8*H*b^3*q*s + 7*H*b^3*q + 3*H*b^2*q^3*s + 7*H*b^2*q^2*s^2 + H*b^2*q^2*s - 6*H*b^2*q*s^3 - 20*H*b^2*q*s^2 - 14*H*b^2*q*s - 6*H*b*q^2*s^3 - 6*H*b*q^2*s^2 + 4*P*b^4*k*s - 8*P*b^4*s^2 + 4*P*b^3*k*s^2 + 4*P*b^3*k*s + 2*P*b^3*mu*s - 8*P*b^3*s^3 - 8*P*b^3*s^2 + 6*P*b^2*mu*q*s - 10*P*b^2*mu*s^2 + 2*P*b^2*mu*s - 12*P*b*mu*s^3 - 12*P*b*mu*s^2 + 12*Th*q*s^3 - 12*b^2*q*s^3 + 12*k^2*q*s^3 - 24*mu*q*s^3)/(6*b*q^2*s) | 5 => (2*s - b)*(-2*H*b^2*q - H*b*q^2 + 4*H*b*q*s + 2*H*b*q + 2*H*q^2*s - 4*H*q*s - 4*P*b*k*s + 8*P*b*s^2 + 4*P*mu*s)/(3*q) | 6 => H*q*(2*s - b)^2/2 | 7 => H*b*(2*s - b)^2/4 | 8 => -b*(2*s - b)*(-2*H*b^2*q - H*b*q^2 + H*b*q*s - 7*H*b*q + 2*H*q^2*s + 6*H*q*s^2 + 14*H*q*s - 4*P*b*k*s + 8*P*b*s^2 + 4*P*mu*s)/(3*q*s) | 9 => (2*s - b)*(-2*H*b^3*q - H*b^2*q^2 + H*b^2*q*s - 7*H*b^2*q - H*b*q^2*s + 6*H*b*q*s^2 + 14*H*b*q*s + 6*H*q^2*s^2 - 4*P*b^2*k*s + 8*P*b^2*s^2 - 2*P*b*mu*s + 12*P*mu*s^2)/(3*q*s) | 10 => H*q*(2*s - b)^2 | 11 => H*b*(2*s - b)^2 | 12 => (-2*H*b^5*q - H*b^4*q^2 + 3*H*b^4*q*s - 9*H*b^4*q - H*b^3*q^2 + 9*H*b^3*q*s^2 + 26*H*b^3*q*s - 7*H*b^3*q + 3*H*b^2*q^3*s + 12*H*b^2*q^2*s^2 + 4*H*b^2*q^2*s - 8*H*b^2*q*s^3 + 4*H*b^2*q*s^2 + 28*H*b^2*q*s - 16*H*b*q^2*s^3 - 4*H*b*q^2*s^2 - 12*H*b*q*s^4 - 40*H*b*q*s^3 - 28*H*b*q*s^2 - 4*P*b^4*k*s + 8*P*b^4*s^2 + 4*P*b^3*k*s^2 - 4*P*b^3*k*s - 2*P*b^3*mu*s - 8*P*b^3*s^3 + 8*P*b^3*s^2 + 8*P*b^2*k*s^3 + 8*P*b^2*k*s^2 + 6*P*b^2*mu*q*s + 20*P*b^2*mu*s^2 + 4*P*b^2*mu*s - 16*P*b^2*s^4 - 16*P*b^2*s^3 - 32*P*b*mu*s^3 - 8*P*b*mu*s^2 - 12*Th*q*s^3 + 12*b^2*q*s^3 - 48*b*q*s^4 - 12*k^2*q*s^3 + 12*k*mu*q*s^2 + 48*k*q*s^4 - 24*mu*q*s^3)/(6*q*s^2) | 13 => -(H*b^2*q^2 + 2*P*b^2*mu - 4*Th*s^2 - 4*b^2*s^2 + 8*b*k*s^2 - 4*b*mu*s - 4*k^2*s^2 + 4*k*mu*s)/b | 14 => (2*s - b)*(-2*H*b^2*q - H*b*q^2 + H*b*q*s - 7*H*b*q + 2*H*q^2*s + 6*H*q*s^2 + 14*H*q*s - 4*P*b*k*s + 8*P*b*s^2 + 4*P*mu*s)/(6*s) | 15 => b*(2*s - b)*(-2*H*b^2*q - H*b*q^2 - 5*H*b*q*s - 7*H*b*q + 2*H*q^2*s + 18*H*q*s^2 + 14*H*q*s - 4*P*b*k*s + 8*P*b*s^2 + 4*P*mu*s)/(6*q*s) | 16 => b*(2*s - b)*(-2*H*b^2*q - H*b*q^2 + H*b*q*s - 7*H*b*q + 2*H*q^2*s + 6*H*q*s^2 + 14*H*q*s - 4*P*b*k*s + 8*P*b*s^2 + 4*P*mu*s)/(3*q*s) | 17 => -(-2*H*b^5*q - H*b^4*q^2 + 3*H*b^4*q*s - 9*H*b^4*q - H*b^3*q^2 + 9*H*b^3*q*s^2 + 26*H*b^3*q*s - 7*H*b^3*q + 3*H*b^2*q^3*s + 12*H*b^2*q^2*s^2 + 4*H*b^2*q^2*s - 8*H*b^2*q*s^3 + 4*H*b^2*q*s^2 + 28*H*b^2*q*s - 16*H*b*q^2*s^3 - 4*H*b*q^2*s^2 - 12*H*b*q*s^4 - 40*H*b*q*s^3 - 28*H*b*q*s^2 - 4*P*b^4*k*s + 8*P*b^4*s^2 + 4*P*b^3*k*s^2 - 4*P*b^3*k*s - 2*P*b^3*mu*s - 8*P*b^3*s^3 + 8*P*b^3*s^2 + 8*P*b^2*k*s^3 + 8*P*b^2*k*s^2 + 6*P*b^2*mu*q*s + 20*P*b^2*mu*s^2 + 4*P*b^2*mu*s - 16*P*b^2*s^4 - 16*P*b^2*s^3 - 32*P*b*mu*s^3 - 8*P*b*mu*s^2 - 12*Th*q*s^3 + 12*b^2*q*s^3 - 48*b*q*s^4 - 12*k^2*q*s^3 + 12*k*mu*q*s^2 + 48*k*q*s^4 - 24*mu*q*s^3)/(12*q*s^2) | _ => 0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨c, fun X D W => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, s = v * b := ⟨s / b, by field_simp⟩
  have r0 : H*b^2*q^2 + 2*P*b^2*mu - 4*Th*s^2 - 4*b^2*s^2 - b*(c 0) + 8*b*k*s^2 - 4*b*mu*s - 4*k^2*s^2 + 4*k*mu*s = 0 := by
    rw [g0]; field_simp; ring
  have r1 : -4*H*b^2*q^2*v - 8*P*b^2*mu*v + 8*Th*s^2 + 8*b^2*s^2 + b*(c 0) - 2*b*(c 1) - 16*b*k*s^2 + 8*b*mu*s*v + 4*b*mu*s + 8*k^2*s^2 - 8*k*mu*s*v - 4*k*mu*s = 0 := by
    have hv2 : v = s / b := by rw [hv]; field_simp
    rw [hv2, g0, g1]; field_simp; ring
  have r2 : 4*H*b^2*q^2*v^2 - 4*P*b^3*s + 4*P*b^2*k*s + 8*P*b^2*mu*v^2 - 2*P*b^2*mu + 8*P*b^2*s^2 - 8*P*b*k*s^2 + 4*P*b*mu*s - 4*Th*s^2 - 4*b^2*s^2 + 2*b*(c 1) - 3*b*(c 2) + 8*b*k*s^2 - 8*b*mu*s*v - 4*k^2*s^2 + 8*k*mu*s*v = 0 := by
    have hv2 : v = s / b := by rw [hv]; field_simp
    rw [hv2, g1, g2]; field_simp; ring
  have r3 : 4*P*b^3*s - 4*P*b^2*k*s + 4*P*b^2*mu*v - 8*P*b^2*s^2 + 8*P*b*k*s^2 - 8*P*b*mu*s*v + 3*b*(c 2) - 4*b*(c 3) = 0 := by
    have hv2 : v = s / b := by rw [hv]; field_simp
    rw [hv2, g2, g3]; field_simp; ring
  have r4 : -H*b^2*q^2 + 4*H*b*q^2*s - 4*H*q^2*s^2 + 4*b*(c 3) = 0 := by
    rw [g3]; field_simp; ring
  have r5 : -b*(c 5) + 2*(c 4)*s + 2*(c 4) - (c 8)*s = 0 := by
    have e : -b*(c 5) + 2*(c 4)*s + 2*(c 4) - (c 8)*s = (1/(3*b^2*q^2*s)) * ((-12*b*q*s^3*(2*s - b)*(s + 1)) * Th + (-b*(2*s - b)*(2*H*b^5*q*s + 2*H*b^5*q + H*b^4*q^2*s + H*b^4*q^2 + H*b^4*q*s^2 + 10*H*b^4*q*s + 9*H*b^4*q - H*b^3*q^2*s^2 + 6*H*b^3*q^2*s + H*b^3*q^2 - 7*H*b^3*q*s^3 - 15*H*b^3*q*s^2 - H*b^3*q*s + 7*H*b^3*q + 3*H*b^2*q^3*s^2 + 3*H*b^2*q^3*s + H*b^2*q^2*s^3 - 10*H*b^2*q^2*s^2 + H*b^2*q^2*s - 6*H*b^2*q*s^4 - 26*H*b^2*q*s^3 - 34*H*b^2*q*s^2 - 14*H*b^2*q*s - 6*H*b*q^2*s^4 - 12*H*b*q^2*s^3 - 6*H*b*q^2*s^2 + 4*P*b^4*k*s^2 + 4*P*b^4*k*s - 8*P*b^4*s^3 - 8*P*b^4*s^2 + 4*P*b^3*k*s^3 + 8*P*b^3*k*s^2 + 4*P*b^3*k*s + 2*P*b^3*mu*s^2 + 2*P*b^3*mu*s - 8*P*b^3*s^4 - 16*P*b^3*s^3 - 8*P*b^3*s^2 + 6*P*b^2*mu*q*s^2 + 6*P*b^2*mu*q*s - 10*P*b^2*mu*s^3 - 8*P*b^2*mu*s^2 + 2*P*b^2*mu*s - 12*P*b*mu*s^4 - 24*P*b*mu*s^3 - 12*P*b*mu*s^2 - 12*b^2*q*s^4 - 12*b^2*q*s^3 + 12*k^2*q*s^4 + 12*k^2*q*s^3 - 24*mu*q*s^4 - 24*mu*q*s^3))) := by
      rw [g4, g5, g8]; field_simp; ring
    rw [e, hT, mul_zero]
  have r6 : b*(c 5) - 2*b*(c 6) + 2*(c 5)*s + 2*(c 5) - (c 9)*s = 0 := by
    have e : b*(c 5) - 2*b*(c 6) + 2*(c 5)*s + 2*(c 5) - (c 9)*s = ((2*s - b)/(3*q)) * (-H*q*(2*s - b)*(3*b*q - b*s + 5*b + q*s - 2*q + 4*s + 4) - 2*P*s*(4*b*(k - 2*s)*(s + 1) - mu*(3*b - 2*s + 4))) := by
      rw [g5, g6, g9]; field_simp; ring
    rw [e, h3, mul_zero]
  have r7 : -H*b^3*q + 4*H*b^2*q*s - H*b^2*q - 4*H*b*q*s^2 + 4*H*b*q*s - 4*H*q*s^2 + 2*b*(c 6) - (c 10)*s + 2*(c 6)*s + 2*(c 6) = 0 := by
    rw [g6, g10]; field_simp; ring
  have r8 : -H*b^3 + 4*H*b^2*s - 4*H*b*s^2 - (c 11)*s + 4*(c 7)*s + 4*(c 7) = 0 := by
    rw [g7, g11]; field_simp; ring
  have r9 : 8*b^2*s^2 + b*(c 0) - b*(c 9) - 8*b*k*s^2 + 4*b*mu*s - 16*b*s^3 - 2*(c 12)*s + (c 8)*s + (c 8) + 16*k*s^3 - 8*mu*s^2 = 0 := by
    rw [g0, g8, g9, g12]; field_simp; ring
  have r10 : -8*b^2*s^2 + 2*b*(c 1) - 2*b*(c 10) + b*(c 9) + 8*b*k*s^2 - 8*b*mu*s*v + 16*b*s^3 - 2*(c 13)*s - 2*(c 4)*q + (c 9)*s + (c 9) - 16*k*s^3 + 16*mu*s^2*v = 0 := by
    have hv2 : v = s / b := by rw [hv]; field_simp
    rw [hv2, g1, g4, g9, g10, g13]; field_simp; ring
  have r11 : 4*P*b^3*s - 16*P*b^2*s^2 + 16*P*b*s^3 + 2*b*(c 10) + 3*b*(c 2) + (c 10)*s + (c 10) - 2*(c 14)*s - 2*(c 5)*q = 0 := by
    rw [g2, g5, g10, g14]; field_simp; ring
  have r12 : 4*b*(c 3) - 2*(c 6)*q = 0 := by
    rw [g3, g6]; field_simp; ring
  have r13 : b*(c 5) + 3*(c 11)*s + 3*(c 11) - 2*(c 15)*s = 0 := by
    rw [g5, g11, g15]; field_simp; ring
  have r14 : 2*b*(c 6) - 4*(c 7)*q = 0 := by
    rw [g6, g7]; field_simp; ring
  have r15 : -2*H*b^2*q^2 - 4*P*b^2*mu + 8*Th*s^2 + 8*b^2*s^2 + b*(c 0) - b*(c 13) - 16*b*k*s^2 + 8*b*mu*s + 8*k^2*s^2 - 8*k*mu*s = 0 := by
    rw [g0, g13]; field_simp; ring
  have r16 : 4*H*b^2*q^2*v + 8*P*b^2*mu*v - 8*Th*s^2 - 8*b^2*s^2 + 2*b*(c 1) + b*(c 13) - 2*b*(c 14) + 16*b*k*s^2 - 8*b*mu*s*v - 4*b*mu*s - (c 8)*q - 8*k^2*s^2 + 8*k*mu*s*v + 4*k*mu*s = 0 := by
    have hv2 : v = s / b := by rw [hv]; field_simp
    rw [hv2, g1, g8, g13, g14]; field_simp; ring
  have r17 : 4*P*b^3*s - 4*P*b^2*k*s + 2*P*b^2*mu - 8*P*b^2*s^2 + 8*P*b*k*s^2 - 4*P*b*mu*s + 2*b*(c 14) + 3*b*(c 2) - (c 9)*q = 0 := by
    rw [g2, g9, g14]; field_simp; ring
  have r18 : 4*b*(c 3) - (c 10)*q = 0 := by
    rw [g3, g10]; field_simp; ring
  have r19 : -4*b^2*s^2 + b*(c 5) + b*(c 9) + 16*b*s^3 + 2*(c 15)*s + 2*(c 15) - 3*(c 16)*s - 16*s^4 = 0 := by
    have e : -4*b^2*s^2 + b*(c 5) + b*(c 9) + 16*b*s^3 + 2*(c 15)*s + 2*(c 15) - 3*(c 16)*s - 16*s^4 = (-(2*s - b)/(3*q*s)) * (-H*b*q*(2*s - b)*(2*b^2 + b*q + b*s + 9*b + 2*q*s + q - 7*s + 7) + 2*P*b*s*(2*b*(k - 2*s)*(b - s + 1) + mu*(b - 4*s - 2)) + 12*q*s^3*(2*s - b)) := by
      rw [g5, g9, g15, g16]; field_simp; ring
    rw [e, h1, mul_zero]
  have r20 : 2*b*(c 10) + 2*b*(c 6) - 3*(c 11)*q = 0 := by
    rw [g6, g10, g11]; field_simp; ring
  have r21 : -8*b^2*s^2 + b*(c 13) + b*(c 9) + 8*b*k*s^2 - 4*b*mu*s + 16*b*s^3 + (c 16)*s + (c 16) - 4*(c 17)*s - 16*k*s^3 + 8*mu*s^2 = 0 := by
    rw [g9, g13, g16, g17]; field_simp; ring
  have r22 : 2*b*(c 10) + 2*b*(c 14) - 2*(c 15)*q = 0 := by
    rw [g10, g14, g15]; field_simp; ring
  have r23 : H*b^2*q^2 + 2*P*b^2*mu - 4*Th*s^2 - 4*b^2*s^2 + b*(c 13) + 8*b*k*s^2 - 4*b*mu*s - 4*k^2*s^2 + 4*k*mu*s = 0 := by
    rw [g13]; field_simp; ring
  have r24 : 2*b*(c 14) - (c 16)*q = 0 := by
    rw [g14, g16]; field_simp; ring
  have e1 : 2 * s / b = 2 * v := by rw [hv]; field_simp
  rw [e1]
  clear g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 h1 h3 hT e1
  simp only [LG, G4X, G4D, G4W]
  subst hv
  linear_combination (1) * r0 + (W) * r1 + (W^2) * r2 + (W^3) * r3 + (W^4) * r4 + (D^2) * r5 + (D^2*W) * r6 + (D^2*W^2) * r7 + (D^4) * r8 + (D*X) * r9 + (D*W*X) * r10 + (D*W^2*X) * r11 + (D*W^3*X) * r12 + (D^3*X) * r13 + (D^3*W*X) * r14 + (X^2) * r15 + (W*X^2) * r16 + (W^2*X^2) * r17 + (W^3*X^2) * r18 + (D^2*X^2) * r19 + (D^2*W*X^2) * r20 + (D*X^3) * r21 + (D*W*X^3) * r22 + (X^4) * r23 + (W*X^4) * r24

end LorenzMean
