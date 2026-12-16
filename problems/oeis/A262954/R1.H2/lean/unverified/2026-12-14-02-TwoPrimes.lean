import QuietZone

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

variable {K C E F : ℕ}

def density8 (Z i : ℕ) :=
    ∑ p∈lowerPrimes Z with p%8=i, (1:ℝ)/p

theorem density_sum (h : Season Z k) (hz : 1<Z) :
    5/14 ≤ density8 Z 3 + density8 Z 7 := by
  have h₁ := SplitSieve.g_lower (show 0<Z^7 by positivity)
  have h₂ := SplitSieve.g_sum (by omega : 0<Z)
  have he : 5*log Z ≤ ∑ p∈pool Z (Z^7),SplitSieve.g p*log p := by
    rw [Uniform.pool_sdiff,sum_sdiff_eq_sub (primes_mono (Nat.le_self_pow (by decide) _))]
    rw [Nat.cast_pow,log_pow] at h₁
    push_cast at h₁
    linarith only [h₁,h₂,h.primes]
  have hh : density8 Z 3+density8 Z 7=∑ p∈pool Z (Z^7),(1:ℝ)/p := by
    have hs : pool Z (Z^7) = (lowerPrimes Z).filter (fun p => p%4=3) := by
      ext p
      rw [mem_pool,lowerPrimes,mem_filter,mem_filter,mem_Ioc]
      tauto
    rw [density8,density8,hs,sum_filter,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    split_ifs <;> first | omega | ring
  rw [hh]
  have hp : 0<log Z := by linarith only [h.log_pos]
  apply le_of_mul_le_mul_left _ (by positivity : 0<14*log Z)
  rw [mul_sum]
  apply (show 14*log Z*(5/14)≤5*log Z by linarith).trans (he.trans ?_)
  apply sum_le_sum
  intro p hp
  obtain ⟨hr,_,hl,_⟩ := mem_pool.mp hp
  have hl' := log_le_log (show (0:ℝ)<p by exact_mod_cast hr.pos) (Nat.cast_le.mpr hl)
  rw [Nat.cast_pow,log_pow] at hl'
  push_cast at hl'
  apply (mul_le_mul_of_nonneg_left hl'
    (show 0≤SplitSieve.g p by unfold SplitSieve.g;positivity)).trans_eq
  unfold SplitSieve.g;ring

theorem density_diff (hz : 1<Z) :
    |2*density8 Z 3-2*density8 Z 7| ≤ 4*Eight.limit/log Z := by
  have he : 2*density8 Z 3-2*density8 Z 7 =
      ∑ p∈Straight.ps Z (Z^7),Eight.model p := by
    rw [density8,density8,sum_filter,sum_filter,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    unfold Eight.model Eight.symb
    simp only [if_true,Bool.false_eq_true,if_false]
    split_ifs <;> first | omega | ring
  rw [he]
  exact Eight.model_sum hz _

end
end A262954.LogMean

