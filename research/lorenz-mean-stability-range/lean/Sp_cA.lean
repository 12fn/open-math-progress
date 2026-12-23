import Lorenz_fD
import Lorenz_fH
import Lorenz_fS
import Lorenz_fP
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
namespace LorenzMean

lemma sp_cA {b n x : ℝ} (hb0 : 0 < b) (hn : 0 < n) (hx : 0 < x) (hD : 0 < fD b n x)
    {s q k mu : ℝ} (hs : s = b + 1 + n) (hq : q = x * (b + n + 2) * (2 * b + n + 2) / n)
    (hk : k = 2 * s * (x - 1)) (hmu : mu = s * b * (s + 1) * (3 - x) / n)
    (hs0 : 0 < s) (hq0 : 0 < q) (hd : 2 * s - b ≠ 0) (hs1 : s + 1 ≠ 0)
     :
    -b^2*(2*b^4*s + 2*b^4 + b^3*q*s + b^3*q + b^3*s^2 + 10*b^3*s + 9*b^3 - b^2*q*s^2 + 6*b^2*q*s + b^2*q - 7*b^2*s^3 - 15*b^2*s^2 - b^2*s + 7*b^2 + 3*b*q^2*s^2 + 3*b*q^2*s + b*q*s^3 - 10*b*q*s^2 + b*q*s - 6*b*s^4 - 26*b*s^3 - 34*b*s^2 - 14*b*s + 6*n*q^2*s^2 - 6*q*s^4 - 12*q*s^3 - 6*q*s^2)/(6*n*s^2) = -b^2*(b + n + 2)*(b + 2*n + 2)*(2*b + n + 2)*(6*b^4*x^2 + 21*b^3*n*x^2 - 5*b^3*n*x + 24*b^3*x^2 + 27*b^2*n^2*x^2 - 12*b^2*n^2*x - 5*b^2*n^2 + 63*b^2*n*x^2 - 27*b^2*n*x + 30*b^2*x^2 + 15*b*n^3*x^2 - 10*b*n^3*x - 3*b*n^3 + 54*b*n^2*x^2 - 40*b*n^2*x - 10*b*n^2 + 54*b*n*x^2 - 34*b*n*x + 12*b*x^2 + 3*n^4*x^2 - 3*n^4*x + 15*n^3*x^2 - 15*n^3*x + 24*n^2*x^2 - 24*n^2*x + 12*n*x^2 - 12*n*x)/(6*n^3*(b + n + 1)^2) := by
  simp only [hk, hmu, hq, hs]; rw [hs] at hd hs1; field_simp; ring

end LorenzMean
