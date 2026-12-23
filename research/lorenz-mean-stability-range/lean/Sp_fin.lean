import Lorenz_fD
import Lorenz_fH
import Lorenz_fS
import Lorenz_fP
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
namespace LorenzMean

lemma sp_fin {b n x : ℝ} (hb0 : 0 < b) (hn : 0 < n) (hx : 0 < x) (hD : 0 < fD b n x) {q : ℝ} (hq : q = x * (b + n + 2) * (2 * b + n + 2) / n)
    {H p P : ℝ} (hH : H = 4 * n * (b + n + 1) ^ 3 * (b + n + 2) * fH b n x / (b * fD b n x)) (hp : p = 2 * n * (b + n + 1) * (b + 2 * n + 2) * (8*b^3*x + 14*b^2*n*x - b^2*n + 22*b^2*x + 7*b*n^2*x - b*n^2 + 19*b*n*x + 8*b*n + 10*b*x + n^3*x + 3*n^2*x + 4*n^2 + 8*n - 4*x) / (b ^ 2 * fD b n x)) (hPq : P = p * q) :
    H * (-b^2*(b + n + 2)*(b + 2*n + 2)*(2*b + n + 2)*(6*b^4*x^2 + 21*b^3*n*x^2 - 5*b^3*n*x + 24*b^3*x^2 + 27*b^2*n^2*x^2 - 12*b^2*n^2*x - 5*b^2*n^2 + 63*b^2*n*x^2 - 27*b^2*n*x + 30*b^2*x^2 + 15*b*n^3*x^2 - 10*b*n^3*x - 3*b*n^3 + 54*b*n^2*x^2 - 40*b*n^2*x - 10*b*n^2 + 54*b*n*x^2 - 34*b*n*x + 12*b*x^2 + 3*n^4*x^2 - 3*n^4*x + 15*n^3*x^2 - 15*n^3*x + 24*n^2*x^2 - 24*n^2*x + 12*n*x^2 - 12*n*x)/(6*n^3*(b + n + 1)^2)) + P * (b^3*(3*b^3*x^2 - 9*b^3*x + 12*b^2*n*x^2 - 41*b^2*n*x + 15*b^2*n + 12*b^2*x^2 - 36*b^2*x + 15*b*n^2*x^2 - 60*b*n^2*x + 41*b*n^2 + 30*b*n*x^2 - 106*b*n*x + 48*b*n + 12*b*x^2 - 36*b*x + 6*n^3*x^2 - 24*n^3*x + 18*n^3 + 18*n^2*x^2 - 72*n^2*x + 54*n^2 + 12*n*x^2 - 48*n*x + 36*n)/(3*n^2*x)) + (-b*(b + n + 1)*(b + n + 2)*(b^3*x^2 - 2*b^3*x - 3*b^3 + 10*b^2*n*x^2 - 20*b^2*n*x + 3*b^2*x^2 - 6*b^2*x - 9*b^2 + 17*b*n^2*x^2 - 34*b*n^2*x + 13*b*n^2 + 19*b*n*x^2 - 38*b*n*x + 7*b*n + 2*b*x^2 - 4*b*x - 6*b + 8*n^3*x^2 - 16*n^3*x + 8*n^3 + 16*n^2*x^2 - 32*n^2*x + 16*n^2 + 8*n*x^2 - 16*n*x + 8*n)/n^2) = (1 - x) * (b * (b + n + 1) * (b + n + 2) / n ^ 2 * fS b n x / fD b n x) := by
  rw [hPq, hH, hp, hq]; field_simp; unfold fD fD0 fD1 fD2 fH fH0 fH1 fS fS0 fS1 fS2 fS3; ring

end LorenzMean
