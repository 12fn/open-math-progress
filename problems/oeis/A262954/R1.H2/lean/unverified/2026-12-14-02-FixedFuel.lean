import FixedBand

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

theorem fixed_logs (hz : 0<Z) (hk : 13≤k) (hc : 49+2*SplitSieve.surplus≤log Z) :
    6*log Z ≤ ∑ p∈fixed Z k, SplitSieve.g p*log p := by
  have hh : Z^(2*k-7)≤Z^(2*k) := Nat.pow_le_pow_right hz (by omega)
  rw [fixed,Uniform.pool_sdiff,sum_sdiff_eq_sub (primes_mono hh)]
  have hl := SplitSieve.g_lower (show 0<Z^(2*k) by positivity)
  have hu := SplitSieve.g_sum (show 0<Z^(2*k-7) by positivity)
  rw [Nat.cast_pow,log_pow] at hl hu
  rw [Nat.cast_sub (by omega)] at hu
  push_cast at hu hl
  linarith only [hu,hl,hc]

theorem fixed_recips (hz : 0<Z) (hk : 13≤k) (hc : 49+2*SplitSieve.surplus≤log Z) :
    1/(k:ℝ) ≤ ∑ p∈fixed Z k, (1:ℝ)/p := by
  have hp : 0<log Z := by linarith [SplitSieve.surplus_nn]
  have hk' : 0<k := by omega
  have hh : ∑ p∈fixed Z k, SplitSieve.g p*log p ≤
      4*k*log Z * ∑ p∈fixed Z k, (1:ℝ)/p := by
    rw [mul_sum]
    apply sum_le_sum
    intro p h
    obtain ⟨hr,_,h₁,_⟩ := mem_pool.mp h
    have hm := log_le_log (show (0:ℝ)<p by exact_mod_cast hr.pos) (Nat.cast_le.mpr h₁)
    rw [Nat.cast_pow,log_pow] at hm
    push_cast at hm
    apply (mul_le_mul_of_nonneg_left hm (show 0≤SplitSieve.g p by unfold SplitSieve.g;positivity)).trans_eq
    unfold SplitSieve.g;ring
  apply le_of_mul_le_mul_left _ (show 0<4*k*log Z by positivity)
  rw [show 4*k*log Z*(1/k)=4*log Z by field_simp]
  exact (show 4*log Z≤6*log Z by linarith).trans ((fixed_logs hz hk hc).trans hh)

theorem red_bias (hp : p.Prime) (hr : p%4=3) (n : ℕ) :
    (1:ℝ)/p ≤ surplus n p/p + bias p n := by
  have h := surplus_at hp n 0
  rw [zero_add,pow_one,if_pos hr,if_pos hr] at h
  rw [RootMoment.bias,h,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  split <;> linarith [Nat.cast_nonneg (α:=ℝ) (blocked n p).card]

theorem fixed_bias (hz : 0<Z) (hk : 13≤k) (hc : 49+2*SplitSieve.surplus≤log Z) (n : ℕ) :
    1/(k:ℝ) ≤ fuel n (fixed Z k)+drift (fixed Z k) n := by
  rw [fuel,drift,← sum_add_distrib]
  apply (fixed_recips hz hk hc).trans
  exact sum_le_sum fun _ h => red_bias (mem_pool.mp h).1 (mem_pool.mp h).2.1 n

end
end A262954.LogMean

