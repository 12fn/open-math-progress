import Lorenz_fD
import Lorenz_fH
import Lorenz_fS
import Lorenz_fP
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
namespace LorenzMean

lemma sp_g1 {b n x : ℝ} (hb0 : 0 < b) (hn : 0 < n) (hx : 0 < x) (hD : 0 < fD b n x)
    {s q k mu : ℝ} (hs : s = b + 1 + n) (hq : q = x * (b + n + 2) * (2 * b + n + 2) / n)
    (hk : k = 2 * s * (x - 1)) (hmu : mu = s * b * (s + 1) * (3 - x) / n)
    (hs0 : 0 < s) (hq0 : 0 < q) (hd : 2 * s - b ≠ 0) (hs1 : s + 1 ≠ 0)
    {H p P : ℝ} (hH : H = 4 * n * (b + n + 1) ^ 3 * (b + n + 2) * fH b n x / (b * fD b n x)) (hp : p = 2 * n * (b + n + 1) * (b + 2 * n + 2) * (8*b^3*x + 14*b^2*n*x - b^2*n + 22*b^2*x + 7*b*n^2*x - b*n^2 + 19*b*n*x + 8*b*n + 10*b*x + n^3*x + 3*n^2*x + 4*n^2 + 8*n - 4*x) / (b ^ 2 * fD b n x)) (hPq : P = p * q) :
    -H*b*q*(2*s - b)*(2*b^2 + b*q + b*s + 9*b + 2*q*s + q - 7*s + 7) + 2*P*b*s*(2*b*(k - 2*s)*(b - s + 1) + mu*(b - 4*s - 2)) + 12*q*s^3*(2*s - b) = 0 := by
  rw [hPq, hH, hp, hk, hmu, hq, hs]; field_simp; unfold fD fD0 fD1 fD2 fH fH0 fH1; ring

end LorenzMean
