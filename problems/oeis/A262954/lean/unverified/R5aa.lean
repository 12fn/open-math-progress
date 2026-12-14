import R5z
open OMA.S_oeis_a262954
namespace A262954
namespace RootMoment
open Finset Sift SplitSieve
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P₀ Q U L d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}
variable {R j₁ j₂ : ℕ}
set_option exponentiation.threshold 2048

def interval (R a b : ℕ) := pool (R^a) (R^b)
def slice (R j : ℕ) := interval R j (j+1)

theorem split_inter (hr : 1 ≤ R) (ha : a ≤ b) (hb : b ≤ k) (f : ℕ → ℝ) :
    ∑ p ∈ interval R a k, f p =
    (∑ p ∈ interval R a b, f p) + ∑ p ∈ interval R b k, f p := by
  simp only [interval,Uniform.pool_sdiff,sum_sdiff_eq_sub
    (primes_mono (Nat.pow_le_pow_right hr ha)),sum_sdiff_eq_sub
    (primes_mono (Nat.pow_le_pow_right hr hb)),sum_sdiff_eq_sub
    (primes_mono (Nat.pow_le_pow_right hr (ha.trans hb)))]
  ring

theorem drift_split (hr : 1 ≤ R) (ha : a ≤ b) (hb : b ≤ k) (n : ℕ) :
    drift (interval R a k) n =
    drift (interval R a b) n + drift (interval R b k) n :=
  split_inter hr ha hb _

theorem drift_low (hr : 1 ≤ R) (ha : a ≤ b)
    (hx : ∀ j ∈ Ico a b, drift (slice R j) n ≤ 0.00001) :
    drift (interval R a b) n ≤ (b:ℝ)*0.00001 := by
  induction b,ha using Nat.le_induction with
  | base =>
    simp only [interval,Uniform.pool_sdiff,sdiff_self,drift,sum_empty]
    positivity
  | succ j hj ih =>
    rw [drift_split hr hj j.le_succ,Nat.cast_add,Nat.cast_one]
    have he := ih fun t ht => hx t (mem_Ico.mpr
      ⟨(mem_Ico.mp ht).1, (mem_Ico.mp ht).2.trans j.lt_succ_self⟩)
    have hu : drift (interval R j (j+1)) n ≤ 0.00001 :=
      hx j (mem_Ico.mpr ⟨hj,j.lt_succ_self⟩)
    linarith only [he,hu]

def recips (R a b : ℕ) := ∑ p ∈ interval R a b, (1:ℝ)/p

theorem worst (R a b n : ℕ) : drift (interval R a b) n ≤ recips R a b := by
  refine sum_le_sum fun p hp => ?_
  have he : p ∈ primes (R^b) := by
    obtain ⟨h₁,h₂,h₃,_⟩ := mem_pool.mp hp
    exact mem_primes.mpr ⟨h₁,h₂,h₃⟩
  exact (le_abs_self _).trans (bias_bound he n)

theorem recips_upper (hr : 0 < R) (hz : 100000*D ≤ Real.log R)
    (ha : 1 ≤ a) (hb : a ≤ b) {u : ℝ} (hu : (b:ℝ) ≤ u*a) :
    2*recips R a b ≤ Real.log u + 0.00002 := by
  have hy : 0 < R^a := pow_pos hr _
  have hl : 100000*D ≤ Real.log (R^a:ℕ) :=
    hz.trans (Real.log_le_log (by exact_mod_cast hr)
      (by exact_mod_cast Nat.le_self_pow (by omega : a ≠ 0) R))
  have hh := Nat.pow_le_pow_right hr hb
  have ht : 0 < Real.log (R^a:ℕ) := by linarith [D_ge]
  have hv : Real.log (R^b:ℕ) ≤ u * Real.log (R^a:ℕ) := by
    rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu (by linarith [D_ge])
  have hp := ht.trans_le (Real.log_le_log (by exact_mod_cast hy)
    (by exact_mod_cast hh : ((R^a:ℕ):ℝ) ≤ ↑(R^b:ℕ)))
  have hs : 0 < u := pos_of_mul_pos_left (hp.trans_le hv) ht.le
  have he := Real.log_le_log hp hv
  rw [Real.log_mul hs.ne' ht.ne'] at he
  have hc : 2*SplitSieve.C/Real.log (R^a:ℕ) ≤ 0.00002 := by
    rw [div_le_iff₀ ht]; unfold D at hl; linarith
  have hw : 2*recips R a b = SplitSieve.R (R^b) - SplitSieve.R (R^a) := by
    rw [recips,interval,Uniform.pool_sdiff,sum_sdiff_eq_sub (primes_mono hh),mul_sub]
    simp only [SplitSieve.R,g,mul_sum,← mul_div_assoc,mul_one]
  linarith only [he,hc,hw,R_bound hy ht hh]


theorem log_42 : Real.log 4.2 ≤ 1.44 := by
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.05)
  rw [show (4.2:ℝ) = 2^2*1.05 by norm_num,Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow,Nat.cast_ofNat]
  linarith only [ht,Real.log_two_lt_d9]

def order (j : ℕ) := if j<115 then 4 else if j<164 then 3 else if j<246 then 2 else 1

def useful := (Ico 100 164 ∪ Ico 172 246 ∪ Ico 344 420 : Finset ℕ)

theorem useful_spec : j ∈ useful ↔
    100 ≤ j ∧ j < 164 ∨ 172 ≤ j ∧ j < 246 ∨ 344 ≤ j ∧ j < 420 := by
  simp only [useful,mem_union,mem_Ico,or_assoc]

theorem rate_tame (hr : 0 < R) (hz : 100000*D ≤ Real.log R)
    (hs : ∀ j ∈ useful, drift (slice R j) n ≤ 0.00001) :
    ∑ p ∈ interval R 100 420, rate n p ≤ 0.99 := by
  have h₀ := recips_upper hr hz (a:=100) (b:=420) (u:=4.2)
    (by decide) (by decide) (by norm_num)
  have h₁ := recips_upper hr hz (a:=164) (b:=172) (u:=1.05)
    (by decide) (by decide) (by norm_num)
  have h₂ := recips_upper hr hz (a:=246) (b:=344) (u:=1.4)
    (by decide) (by decide) (by norm_num)
  have h₃ := drift_low (n:=n) hr (by decide : 100 ≤ 164)
    fun _ hj => hs _ (useful_spec.mpr (.inl (mem_Ico.mp hj)))
  have h₄ := drift_low (n:=n) hr (by decide : 172 ≤ 246)
    fun _ hj => hs _ (useful_spec.mpr (.inr (.inl (mem_Ico.mp hj))))
  have h₅ := drift_low (n:=n) hr (by decide : 344 ≤ 420)
    fun _ hj => hs _ (useful_spec.mpr (.inr (.inr (mem_Ico.mp hj))))
  have he : ∑ p ∈ interval R 100 420, rate n p =
      drift (interval R 100 420) n + recips R 100 420 := by
    simp only [drift,bias_eq,sum_sub_distrib,recips,sub_add_cancel]
  rw [he,drift_split hr (by decide : 100 ≤ 164) (by decide),
    drift_split hr (by decide : 164 ≤ 172) (by decide),
    drift_split hr (by decide : 172 ≤ 246) (by decide),
    drift_split hr (by decide : 246 ≤ 344) (by decide)]
  push_cast at h₃ h₄ h₅
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,worst R 164 172 n,worst R 246 344 n,log_42,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.05),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.4)]

end
end RootMoment



end A262954
