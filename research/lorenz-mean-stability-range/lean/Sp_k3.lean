import Sp_cA
import Sp_cB
import Sp_cC
import Sp_lin
import Sp_fin
import Lorenz_fD
import Lorenz_fH
import Lorenz_fS
import Lorenz_fP
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
namespace LorenzMean

lemma sp_k3 {b n x : ℝ} (hb0 : 0 < b) (hn : 0 < n) (hx : 0 < x) (hD : 0 < fD b n x)
    {s q k mu : ℝ} (hs : s = b + 1 + n) (hq : q = x * (b + n + 2) * (2 * b + n + 2) / n)
    (hk : k = 2 * s * (x - 1)) (hmu : mu = s * b * (s + 1) * (3 - x) / n)
    (hs0 : 0 < s) (hq0 : 0 < q) (hd : 2 * s - b ≠ 0) (hs1 : s + 1 ≠ 0)
     {H p P : ℝ} (hH : H = 4 * n * (b + n + 1) ^ 3 * (b + n + 2) * fH b n x / (b * fD b n x)) (hp : p = 2 * n * (b + n + 1) * (b + 2 * n + 2) * (8*b^3*x + 14*b^2*n*x - b^2*n + 22*b^2*x + 7*b*n^2*x - b*n^2 + 19*b*n*x + 8*b*n + 10*b*x + n^3*x + 3*n^2*x + 4*n^2 + 8*n - 4*x) / (b ^ 2 * fD b n x)) (hPq : P = p * q) :
    2 * s * b * (s + 1) / n * (-(-b*(2*s - b)*(2*H*b^5*q*s + 2*H*b^5*q + H*b^4*q^2*s + H*b^4*q^2 + H*b^4*q*s^2 + 10*H*b^4*q*s + 9*H*b^4*q - H*b^3*q^2*s^2 + 6*H*b^3*q^2*s + H*b^3*q^2 - 7*H*b^3*q*s^3 - 15*H*b^3*q*s^2 - H*b^3*q*s + 7*H*b^3*q + 3*H*b^2*q^3*s^2 + 3*H*b^2*q^3*s + H*b^2*q^2*s^3 - 10*H*b^2*q^2*s^2 + H*b^2*q^2*s - 6*H*b^2*q*s^4 - 26*H*b^2*q*s^3 - 34*H*b^2*q*s^2 - 14*H*b^2*q*s - 6*H*b*q^2*s^4 - 12*H*b*q^2*s^3 - 6*H*b*q^2*s^2 + 4*P*b^4*k*s^2 + 4*P*b^4*k*s - 8*P*b^4*s^3 - 8*P*b^4*s^2 + 4*P*b^3*k*s^3 + 8*P*b^3*k*s^2 + 4*P*b^3*k*s + 2*P*b^3*mu*s^2 + 2*P*b^3*mu*s - 8*P*b^3*s^4 - 16*P*b^3*s^3 - 8*P*b^3*s^2 + 6*P*b^2*mu*q*s^2 + 6*P*b^2*mu*q*s - 10*P*b^2*mu*s^3 - 8*P*b^2*mu*s^2 + 2*P*b^2*mu*s - 12*P*b*mu*s^4 - 24*P*b*mu*s^3 - 12*P*b*mu*s^2 - 12*b^2*q*s^4 - 12*b^2*q*s^3 + 12*k^2*q*s^4 + 12*k^2*q*s^3 - 24*mu*q*s^4 - 24*mu*q*s^3)) / (-12*b*q*s^3*(2*s - b)*(s + 1))) - (H*b^2*q^2 + 2*P*b^2*mu + mu^2) =
        (1 - x) * (b * (b + n + 1) * (b + n + 2) / n ^ 2 * fS b n x / fD b n x) := by
  rw [sp_lin (x := x) H P hb0.ne' hn.ne' hq0.ne' hs0.ne' hd hs1, sp_cA hb0 hn hx hD hs hq hk hmu hs0 hq0 hd hs1, sp_cB hb0 hn hx hD hs hq hk hmu hs0 hq0 hd hs1, sp_cC hb0 hn hx hD hs hq hk hmu hs0 hq0 hd hs1]
  exact sp_fin hb0 hn hx hD hq hH hp hPq

end LorenzMean
