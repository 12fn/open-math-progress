import Sp_k1
import Sp_g1
import Sp_g2
import Sp_k3
import Lorenz_fD
import Lorenz_fH
import Lorenz_fS
import Lorenz_fP
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
namespace LorenzMean

/-- The parameters `H, p` of the certificate satisfy the two linear equations; the four sign conditions hold. -/
lemma params {b n x : ℝ} (hb : 3 / 10 ≤ b) (hn : 0 < n) (hnb : n ≤ b + 1) (hx : 0 < x) (hx1 : x ≤ 1)
    {s q k mu : ℝ} (hs : s = b + 1 + n) (hq : q = x * (b + n + 2) * (2 * b + n + 2) / n)
    (hk : k = 2 * s * (x - 1)) (hmu : mu = s * b * (s + 1) * (3 - x) / n) :
    ∃ H P Th : ℝ, -H*b*q*(2*s - b)*(2*b^2 + b*q + b*s + 9*b + 2*q*s + q - 7*s + 7) + 2*P*b*s*(2*b*(k - 2*s)*(b - s + 1) + mu*(b - 4*s - 2)) + 12*q*s^3*(2*s - b) = 0 ∧ -H*q*(2*s - b)*(3*b*q - b*s + 5*b + q*s - 2*q + 4*s + 4) - 2*P*s*(4*b*(k - 2*s)*(s + 1) - mu*(3*b - 2*s + 4)) = 0 ∧ (-12*b*q*s^3*(2*s - b)*(s + 1)) * Th + (-b*(2*s - b)*(2*H*b^5*q*s + 2*H*b^5*q + H*b^4*q^2*s + H*b^4*q^2 + H*b^4*q*s^2 + 10*H*b^4*q*s + 9*H*b^4*q - H*b^3*q^2*s^2 + 6*H*b^3*q^2*s + H*b^3*q^2 - 7*H*b^3*q*s^3 - 15*H*b^3*q*s^2 - H*b^3*q*s + 7*H*b^3*q + 3*H*b^2*q^3*s^2 + 3*H*b^2*q^3*s + H*b^2*q^2*s^3 - 10*H*b^2*q^2*s^2 + H*b^2*q^2*s - 6*H*b^2*q*s^4 - 26*H*b^2*q*s^3 - 34*H*b^2*q*s^2 - 14*H*b^2*q*s - 6*H*b*q^2*s^4 - 12*H*b*q^2*s^3 - 6*H*b*q^2*s^2 + 4*P*b^4*k*s^2 + 4*P*b^4*k*s - 8*P*b^4*s^3 - 8*P*b^4*s^2 + 4*P*b^3*k*s^3 + 8*P*b^3*k*s^2 + 4*P*b^3*k*s + 2*P*b^3*mu*s^2 + 2*P*b^3*mu*s - 8*P*b^3*s^4 - 16*P*b^3*s^3 - 8*P*b^3*s^2 + 6*P*b^2*mu*q*s^2 + 6*P*b^2*mu*q*s - 10*P*b^2*mu*s^3 - 8*P*b^2*mu*s^2 + 2*P*b^2*mu*s - 12*P*b*mu*s^4 - 24*P*b*mu*s^3 - 12*P*b*mu*s^2 - 12*b^2*q*s^4 - 12*b^2*q*s^3 + 12*k^2*q*s^4 + 12*k^2*q*s^3 - 24*mu*q*s^4 - 24*mu*q*s^3)) = 0 ∧ 0 < H ∧ b ^ 2 * P ^ 2 < H * q ^ 2 ∧
      0 < H*b^2*q^2 + 2*P*b^2*mu + mu^2 ∧ H*b^2*q^2 + 2*P*b^2*mu + mu^2 ≤ 2 * s * b * (s + 1) / n * Th := by
  have hb0 : 0 < b := by linarith
  have hD := fD_pos hb hn hnb hx hx1
  have hF := fH_pos hb hn hnb hx hx1
  have hP := fP_pos hb hn hnb hx hx1
  have hS := fS_pos hb hn hnb hx hx1
  have hs0 : 0 < s := by rw [hs]; positivity
  have hq0 : 0 < q := by rw [hq]; positivity
  have hd : 2 * s - b ≠ 0 := by rw [hs]; have : 0 < 2 * (b + 1 + n) - b := by linarith
                                exact this.ne'
  have hs1 : s + 1 ≠ 0 := by positivity
  have hmu0 : 0 < mu := by rw [hmu]; have : 0 < 3 - x := by linarith
                           positivity
  obtain ⟨H, hH⟩ : ∃ H, H = 4 * n * (b + n + 1) ^ 3 * (b + n + 2) * fH b n x / (b * fD b n x) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = 2 * n * (b + n + 1) * (b + 2 * n + 2) * (8*b^3*x + 14*b^2*n*x - b^2*n + 22*b^2*x + 7*b*n^2*x - b*n^2 + 19*b*n*x + 8*b*n + 10*b*x + n^3*x + 3*n^2*x + 4*n^2 + 8*n - 4*x) / (b ^ 2 * fD b n x) := ⟨_, rfl⟩
  obtain ⟨P, hPq⟩ : ∃ P, P = p * q := ⟨_, rfl⟩
  have hH0 : 0 < H := by rw [hH]; positivity
  have key1 : H - b ^ 2 * p ^ 2 = 4 * n * (b + n + 1) ^ 2 / b ^ 2 * fP b n x / fD b n x ^ 2 := by
    exact sp_k1 hb0 hn hx hD hs hq hk hmu hs0 hq0 hd hs1 hH hp hPq
  have key2 : 0 < H - b ^ 2 * p ^ 2 := by rw [key1]; positivity
  have hT1 : (-12*b*q*s^3*(2*s - b)*(s + 1)) ≠ 0 := by
    simp only [neg_mul, ne_eq, neg_eq_zero]; positivity
  have hLa : 0 < H*b^2*q^2 + 2*P*b^2*mu + mu^2 := by
    have : H*b^2*q^2 + 2*P*b^2*mu + mu^2 = (mu + b ^ 2 * P) ^ 2 + b ^ 2 * q ^ 2 * (H - b ^ 2 * p ^ 2) := by rw [hPq]; ring
    rw [this]; positivity
  refine ⟨H, P, -(-b*(2*s - b)*(2*H*b^5*q*s + 2*H*b^5*q + H*b^4*q^2*s + H*b^4*q^2 + H*b^4*q*s^2 + 10*H*b^4*q*s + 9*H*b^4*q - H*b^3*q^2*s^2 + 6*H*b^3*q^2*s + H*b^3*q^2 - 7*H*b^3*q*s^3 - 15*H*b^3*q*s^2 - H*b^3*q*s + 7*H*b^3*q + 3*H*b^2*q^3*s^2 + 3*H*b^2*q^3*s + H*b^2*q^2*s^3 - 10*H*b^2*q^2*s^2 + H*b^2*q^2*s - 6*H*b^2*q*s^4 - 26*H*b^2*q*s^3 - 34*H*b^2*q*s^2 - 14*H*b^2*q*s - 6*H*b*q^2*s^4 - 12*H*b*q^2*s^3 - 6*H*b*q^2*s^2 + 4*P*b^4*k*s^2 + 4*P*b^4*k*s - 8*P*b^4*s^3 - 8*P*b^4*s^2 + 4*P*b^3*k*s^3 + 8*P*b^3*k*s^2 + 4*P*b^3*k*s + 2*P*b^3*mu*s^2 + 2*P*b^3*mu*s - 8*P*b^3*s^4 - 16*P*b^3*s^3 - 8*P*b^3*s^2 + 6*P*b^2*mu*q*s^2 + 6*P*b^2*mu*q*s - 10*P*b^2*mu*s^3 - 8*P*b^2*mu*s^2 + 2*P*b^2*mu*s - 12*P*b*mu*s^4 - 24*P*b*mu*s^3 - 12*P*b*mu*s^2 - 12*b^2*q*s^4 - 12*b^2*q*s^3 + 12*k^2*q*s^4 + 12*k^2*q*s^3 - 24*mu*q*s^4 - 24*mu*q*s^3)) / (-12*b*q*s^3*(2*s - b)*(s + 1)), ?_, ?_, ?_, hH0, ?_, hLa, ?_⟩
  · exact sp_g1 hb0 hn hx hD hs hq hk hmu hs0 hq0 hd hs1 hH hp hPq
  · exact sp_g2 hb0 hn hx hD hs hq hk hmu hs0 hq0 hd hs1 hH hp hPq
  · field_simp; ring
  · rw [hPq]; have := mul_pos key2 (pow_pos hq0 2); nlinarith
  · have key3 : 2 * s * b * (s + 1) / n * (-(-b*(2*s - b)*(2*H*b^5*q*s + 2*H*b^5*q + H*b^4*q^2*s + H*b^4*q^2 + H*b^4*q*s^2 + 10*H*b^4*q*s + 9*H*b^4*q - H*b^3*q^2*s^2 + 6*H*b^3*q^2*s + H*b^3*q^2 - 7*H*b^3*q*s^3 - 15*H*b^3*q*s^2 - H*b^3*q*s + 7*H*b^3*q + 3*H*b^2*q^3*s^2 + 3*H*b^2*q^3*s + H*b^2*q^2*s^3 - 10*H*b^2*q^2*s^2 + H*b^2*q^2*s - 6*H*b^2*q*s^4 - 26*H*b^2*q*s^3 - 34*H*b^2*q*s^2 - 14*H*b^2*q*s - 6*H*b*q^2*s^4 - 12*H*b*q^2*s^3 - 6*H*b*q^2*s^2 + 4*P*b^4*k*s^2 + 4*P*b^4*k*s - 8*P*b^4*s^3 - 8*P*b^4*s^2 + 4*P*b^3*k*s^3 + 8*P*b^3*k*s^2 + 4*P*b^3*k*s + 2*P*b^3*mu*s^2 + 2*P*b^3*mu*s - 8*P*b^3*s^4 - 16*P*b^3*s^3 - 8*P*b^3*s^2 + 6*P*b^2*mu*q*s^2 + 6*P*b^2*mu*q*s - 10*P*b^2*mu*s^3 - 8*P*b^2*mu*s^2 + 2*P*b^2*mu*s - 12*P*b*mu*s^4 - 24*P*b*mu*s^3 - 12*P*b*mu*s^2 - 12*b^2*q*s^4 - 12*b^2*q*s^3 + 12*k^2*q*s^4 + 12*k^2*q*s^3 - 24*mu*q*s^4 - 24*mu*q*s^3)) / (-12*b*q*s^3*(2*s - b)*(s + 1))) - (H*b^2*q^2 + 2*P*b^2*mu + mu^2) =
        (1 - x) * (b * (b + n + 1) * (b + n + 2) / n ^ 2 * fS b n x / fD b n x) := by
      exact sp_k3 hb0 hn hx hD hs hq hk hmu hs0 hq0 hd hs1 hH hp hPq
    have : 0 ≤ (1 - x) * (b * (b + n + 1) * (b + n + 2) / n ^ 2 * fS b n x / fD b n x) := by
      have : 0 ≤ 1 - x := by linarith
      positivity
    linarith

end LorenzMean
