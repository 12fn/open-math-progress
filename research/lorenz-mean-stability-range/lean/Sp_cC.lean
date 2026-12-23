import Lorenz_fD
import Lorenz_fH
import Lorenz_fS
import Lorenz_fP
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
namespace LorenzMean

lemma sp_cC {b n x : ℝ} (hb0 : 0 < b) (hn : 0 < n) (hx : 0 < x) (hD : 0 < fD b n x)
    {s q k mu : ℝ} (hs : s = b + 1 + n) (hq : q = x * (b + n + 2) * (2 * b + n + 2) / n)
    (hk : k = 2 * s * (x - 1)) (hmu : mu = s * b * (s + 1) * (3 - x) / n)
    (hs0 : 0 < s) (hq0 : 0 < q) (hd : 2 * s - b ≠ 0) (hs1 : s + 1 ≠ 0)
     :
    (2*b^3*s^2 + 2*b^3*s - 2*b*k^2*s^2 - 2*b*k^2*s + 4*b*mu*s^2 + 4*b*mu*s - mu^2*n)/n = -b*(b + n + 1)*(b + n + 2)*(b^3*x^2 - 2*b^3*x - 3*b^3 + 10*b^2*n*x^2 - 20*b^2*n*x + 3*b^2*x^2 - 6*b^2*x - 9*b^2 + 17*b*n^2*x^2 - 34*b*n^2*x + 13*b*n^2 + 19*b*n*x^2 - 38*b*n*x + 7*b*n + 2*b*x^2 - 4*b*x - 6*b + 8*n^3*x^2 - 16*n^3*x + 8*n^3 + 16*n^2*x^2 - 32*n^2*x + 16*n^2 + 8*n*x^2 - 16*n*x + 8*n)/n^2 := by
  simp only [hk, hmu, hq, hs]; rw [hs] at hd hs1; field_simp; ring

end LorenzMean
