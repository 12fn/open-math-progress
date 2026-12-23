import Lorenz_fD
import Lorenz_fH
import Lorenz_fS
import Lorenz_fP
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
namespace LorenzMean

lemma sp_cB {b n x : ℝ} (hb0 : 0 < b) (hn : 0 < n) (hx : 0 < x) (hD : 0 < fD b n x)
    {s q k mu : ℝ} (hs : s = b + 1 + n) (hq : q = x * (b + n + 2) * (2 * b + n + 2) / n)
    (hk : k = 2 * s * (x - 1)) (hmu : mu = s * b * (s + 1) * (3 - x) / n)
    (hs0 : 0 < s) (hq0 : 0 < q) (hd : 2 * s - b ≠ 0) (hs1 : s + 1 ≠ 0)
     :
    -b^2*(2*b^3*k*s + 2*b^3*k - 4*b^3*s^2 - 4*b^3*s + 2*b^2*k*s^2 + 4*b^2*k*s + 2*b^2*k + b^2*mu*s + b^2*mu - 4*b^2*s^3 - 8*b^2*s^2 - 4*b^2*s + 3*b*mu*q*s + 3*b*mu*q - 5*b*mu*s^2 - 4*b*mu*s + b*mu + 6*mu*n*q*s - 6*mu*s^3 - 12*mu*s^2 - 6*mu*s)/(3*n*q*s) = b^3*(3*b^3*x^2 - 9*b^3*x + 12*b^2*n*x^2 - 41*b^2*n*x + 15*b^2*n + 12*b^2*x^2 - 36*b^2*x + 15*b*n^2*x^2 - 60*b*n^2*x + 41*b*n^2 + 30*b*n*x^2 - 106*b*n*x + 48*b*n + 12*b*x^2 - 36*b*x + 6*n^3*x^2 - 24*n^3*x + 18*n^3 + 18*n^2*x^2 - 72*n^2*x + 54*n^2 + 12*n*x^2 - 48*n*x + 36*n)/(3*n^2*x) := by
  simp only [hk, hmu, hq, hs]; rw [hs] at hd hs1; field_simp; ring

end LorenzMean
