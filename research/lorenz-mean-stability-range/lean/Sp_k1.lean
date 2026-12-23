import Lorenz_fD
import Lorenz_fH
import Lorenz_fS
import Lorenz_fP
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
namespace LorenzMean

lemma sp_k1 {b n x : ℝ} (hb0 : 0 < b) (hn : 0 < n) (hx : 0 < x) (hD : 0 < fD b n x)
    {s q k mu : ℝ} (hs : s = b + 1 + n) (hq : q = x * (b + n + 2) * (2 * b + n + 2) / n)
    (hk : k = 2 * s * (x - 1)) (hmu : mu = s * b * (s + 1) * (3 - x) / n)
    (hs0 : 0 < s) (hq0 : 0 < q) (hd : 2 * s - b ≠ 0) (hs1 : s + 1 ≠ 0)
    {H p P : ℝ} (hH : H = 4 * n * (b + n + 1) ^ 3 * (b + n + 2) * fH b n x / (b * fD b n x)) (hp : p = 2 * n * (b + n + 1) * (b + 2 * n + 2) * (8*b^3*x + 14*b^2*n*x - b^2*n + 22*b^2*x + 7*b*n^2*x - b*n^2 + 19*b*n*x + 8*b*n + 10*b*x + n^3*x + 3*n^2*x + 4*n^2 + 8*n - 4*x) / (b ^ 2 * fD b n x)) (hPq : P = p * q) :
    H - b ^ 2 * p ^ 2 = 4 * n * (b + n + 1) ^ 2 / b ^ 2 * fP b n x / fD b n x ^ 2 := by
  rw [hH, hp]; field_simp; unfold fP fP0 fP1 fP2 fP3 fD fD0 fD1 fD2 fH fH0 fH1; ring

end LorenzMean
