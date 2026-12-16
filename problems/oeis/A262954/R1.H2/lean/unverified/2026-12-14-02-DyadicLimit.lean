import DyadicBins

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open Taper (Choice)
open MainWeight (root)

open SplitSieve (primes mem_primes primes_mono g)
open RedLog (pool mem_pool)
open RootMoment (drift bias)

def volume (k : ℕ) : ℝ := (12^(2*k+9)+6)*(2*k+26)
def threshold (k Z : ℕ) (u : ℝ) := u/(256*volume k*(log Z)^2)

theorem volume_pos (k : ℕ) : 0<volume k := by unfold volume;positivity

theorem dyadic_log (hx : 0<X) :
    2*((Nat.log 2 X:ℝ)+1) ≤ 6*(1+log X) := by
  have hh : (2:ℝ)^(Nat.log 2 X)≤X := by exact_mod_cast Nat.pow_log_le_self 2 hx.ne'
  have ht := log_le_log (by positivity) hh
  rw [log_pow] at ht
  linarith only [ht,log_nonneg (by exact_mod_cast hx : (1:ℝ)≤X),
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X))]

theorem scale_upper (h : Season Z k) (hz : 0<Z) (hx : 0<X) (hl : X≤Z^(16+(2*k+9))) :
    1+log X ≤ (2*k+26:ℝ)*log Z := by
  have ht := log_le_log (show (0:ℝ)<X by positivity) (Nat.cast_le.mpr hl)
  rw [Nat.cast_pow,log_pow] at ht
  push_cast at ht
  linarith only [ht,h.log_pos]

theorem bin_total (e : Choice n Z k) (h : Season Z k) (hx : 0<X)
    (hl : X≤Z^(16+(2*k+9))) :
    2*((Nat.log 2 X:ℝ)+1)+potential n X ≤ volume k*log Z*reserve n (Z^16) := by
  have hz := e.pos
  have hp : 0≤1+log X := by linarith [log_nonneg (show (1:ℝ)≤X by exact_mod_cast hx)]
  have ht := scale_upper h hz hx hl
  have hh := reserve_power hz h.log_pos hl n
  have hc := (potential_upper hx n).trans (mul_le_mul hh ht hp
    (mul_nonneg (by positivity) (reserve_nn _ _)))
  have hv := mul_le_mul ht (reserve_one (pow_pos hz 16) n) (by norm_num) (hp.trans ht)
  unfold volume
  linarith only [hc,hv,dyadic_log hx]

theorem threshold_prod (hp : 0<log Z) (k : ℕ) (u v t : ℝ) :
    threshold k Z u * v * (volume k*log Z*t) = v*t*u/(256*log Z) := by
  have hv := volume_pos k
  unfold threshold
  field_simp

end
end A262954.LogMean

