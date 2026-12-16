import FixedTest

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

def exceptions (Z k : ℕ) := (range (Z^(4*k+9))).filter (abnormal Z k)
def factor (k : ℕ) := 64 * RootMoment.coef 1 * (2*(k:ℝ))^2

theorem exceptions_mem (e : Choice n Z k) (ha : abnormal Z k n) :
    n∈exceptions Z k := mem_filter.mpr ⟨mem_range.mpr (by have := e.max;omega),ha⟩

theorem exceptional_count (hz : 0<Z) (hk : 13≤k) :
    ((exceptions Z k).card:ℝ) ≤ factor k * (Z:ℝ)^(2*k+16) := by
  have hg : RootMoment.Grid (Z^(2*k)) (Z^(4*k+9)) (2*1) :=
    ⟨by positivity,by rw [← pow_mul];exact Nat.pow_le_pow_right hz (by omega)⟩
  have hs : fixed Z k ⊆ primes (Z^(2*k)) := by
    rw [fixed,Uniform.pool_sdiff]
    exact sdiff_subset
  have ht : fixed Z k ⊆ Ioc (Z^(2*k-7)) (Z^(2*k)) := by
    intro p hp
    obtain ⟨_,_,h₁,h₂⟩ := mem_pool.mp hp
    exact mem_Ioc.mpr ⟨h₂,h₁⟩
  have hl : ∑ _i∈exceptions Z k,(1/(2*(k:ℝ)))^(2*1) ≤
      ∑ i∈range (Z^(4*k+9)), drift (fixed Z k) i^(2*1) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show exceptions Z k ⊆ range (Z^(4*k+9)) from filter_subset ..)
      (fun _ _ _ => sq_nonneg _))
    exact sum_le_sum fun _ hi => pow_le_pow_left₀ (by positivity) (mem_filter.mp hi).2 _
  have ha := (hl.trans (RootMoment.major hg hs)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (RootMoment.var_nn _) (RootMoment.var_max (by positivity) ht) 1)
    (mul_nonneg (by positivity) (RootMoment.coef_pos _).le))
  have hk' : 0<k := by omega
  rw [sum_const,nsmul_eq_mul,Nat.cast_pow,Nat.cast_pow,pow_one,div_pow,one_pow,
    ← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at ha
  apply ha.trans_eq
  rw [factor,show 4*k+9=2*k+16+(2*k-7) by omega,pow_add]
  field_simp
  <;> ring

end
end A262954.LogMean

