import Lorenz_fD
import Lorenz_fH
import Lorenz_fS
import Lorenz_fP
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
namespace LorenzMean

lemma sp_lin {b n x s q k mu : ℝ} (H P : ℝ) (hb0 : b ≠ 0) (hn : n ≠ 0) (hq0 : q ≠ 0) (hs0 : s ≠ 0) (hd : 2 * s - b ≠ 0) (hs1 : s + 1 ≠ 0) :
    2 * s * b * (s + 1) / n * (-(-b*(2*s - b)*(2*H*b^5*q*s + 2*H*b^5*q + H*b^4*q^2*s + H*b^4*q^2 + H*b^4*q*s^2 + 10*H*b^4*q*s + 9*H*b^4*q - H*b^3*q^2*s^2 + 6*H*b^3*q^2*s + H*b^3*q^2 - 7*H*b^3*q*s^3 - 15*H*b^3*q*s^2 - H*b^3*q*s + 7*H*b^3*q + 3*H*b^2*q^3*s^2 + 3*H*b^2*q^3*s + H*b^2*q^2*s^3 - 10*H*b^2*q^2*s^2 + H*b^2*q^2*s - 6*H*b^2*q*s^4 - 26*H*b^2*q*s^3 - 34*H*b^2*q*s^2 - 14*H*b^2*q*s - 6*H*b*q^2*s^4 - 12*H*b*q^2*s^3 - 6*H*b*q^2*s^2 + 4*P*b^4*k*s^2 + 4*P*b^4*k*s - 8*P*b^4*s^3 - 8*P*b^4*s^2 + 4*P*b^3*k*s^3 + 8*P*b^3*k*s^2 + 4*P*b^3*k*s + 2*P*b^3*mu*s^2 + 2*P*b^3*mu*s - 8*P*b^3*s^4 - 16*P*b^3*s^3 - 8*P*b^3*s^2 + 6*P*b^2*mu*q*s^2 + 6*P*b^2*mu*q*s - 10*P*b^2*mu*s^3 - 8*P*b^2*mu*s^2 + 2*P*b^2*mu*s - 12*P*b*mu*s^4 - 24*P*b*mu*s^3 - 12*P*b*mu*s^2 - 12*b^2*q*s^4 - 12*b^2*q*s^3 + 12*k^2*q*s^4 + 12*k^2*q*s^3 - 24*mu*q*s^4 - 24*mu*q*s^3)) / (-12*b*q*s^3*(2*s - b)*(s + 1))) - (H*b^2*q^2 + 2*P*b^2*mu + mu^2) = H * (-b^2*(2*b^4*s + 2*b^4 + b^3*q*s + b^3*q + b^3*s^2 + 10*b^3*s + 9*b^3 - b^2*q*s^2 + 6*b^2*q*s + b^2*q - 7*b^2*s^3 - 15*b^2*s^2 - b^2*s + 7*b^2 + 3*b*q^2*s^2 + 3*b*q^2*s + b*q*s^3 - 10*b*q*s^2 + b*q*s - 6*b*s^4 - 26*b*s^3 - 34*b*s^2 - 14*b*s + 6*n*q^2*s^2 - 6*q*s^4 - 12*q*s^3 - 6*q*s^2)/(6*n*s^2)) + P * (-b^2*(2*b^3*k*s + 2*b^3*k - 4*b^3*s^2 - 4*b^3*s + 2*b^2*k*s^2 + 4*b^2*k*s + 2*b^2*k + b^2*mu*s + b^2*mu - 4*b^2*s^3 - 8*b^2*s^2 - 4*b^2*s + 3*b*mu*q*s + 3*b*mu*q - 5*b*mu*s^2 - 4*b*mu*s + b*mu + 6*mu*n*q*s - 6*mu*s^3 - 12*mu*s^2 - 6*mu*s)/(3*n*q*s)) + ((2*b^3*s^2 + 2*b^3*s - 2*b*k^2*s^2 - 2*b*k^2*s + 4*b*mu*s^2 + 4*b*mu*s - mu^2*n)/n) := by
  field_simp; ring

end LorenzMean
