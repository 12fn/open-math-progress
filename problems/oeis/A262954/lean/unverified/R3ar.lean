import R3aq
open OMA.S_oeis_a262954
namespace A262954

namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

open Sift DivSum Bilinear
variable {H j m r k : ℕ}
variable {s i : ℕ}

def delta (n Z : ℕ) : ℝ := (density (blocked n) (primesTo Z):ℚ)

theorem sieve_primes (n Z : ℕ) (p : ℕ) (hp : p ∈ primesTo Z) :
    Sift.Valid (blocked n) p ∧ p ≠ 2 ∧ p ≤ Z := by
  obtain ⟨hl,hpr,ht⟩ := mem_primesTo.mp hp
  exact ⟨block_valid hpr ht,ht,hl⟩

theorem delta_pos (n Z : ℕ) : 0 < delta n Z := by
  unfold delta
  exact_mod_cast density_pos (fun p hp => (sieve_primes n Z p hp).1)

theorem delta_lower (n j : ℕ) : 1 ≤ 2^(120*j) * delta n (cutoff j) := by
  unfold delta
  exact_mod_cast density_lower j (sieve_primes n _)

theorem survive (n : ℕ) (hm : Rough (cutoff j) m) (hr : r < m)
    (hh : m*(cutoff j)^(256+s) ≤ H) :
    (2:ℝ)^s * |(#{i ∈ candidates n H (primesTo (cutoff j)) | i%m=r}:ℝ) -
       (len m H r:ℝ) * delta n (cutoff j)| ≤
       2^241 * (len m H r:ℝ) * delta n (cutoff j) := by
  have hc (p : ℕ) (hp : p ∈ primesTo (cutoff j)) : p.Coprime (2*m) := by
    obtain ⟨hl,hpr,ht⟩ := mem_primesTo.mp hp
    exact ((Nat.coprime_primes hpr Nat.prime_two).mpr ht).mul_right
      (hpr.coprime_iff_not_dvd.mpr (fun h => (hm _ hpr h).not_ge hl))
  have he := sieve_bound j (sieve_primes n _) (phase n+2*r) (2*m) (len m H r) s hc
    (len_lower (by omega) hh)
  unfold estimate at he
  rw [candidates,filter_class hr,delta]
  exact_mod_cast he

theorem progression_size (hm : 0 < m) (hh : m*(cutoff j)^(256+s) ≤ H) :
    (2:ℝ)^s ≤ H/(m:ℝ) := by
  have hz : 2 ≤ cutoff j := cutoff_le _
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast le_trans (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left hz s).trans
    (Nat.pow_le_pow_right (by omega) (by omega : s ≤ 256+s)))) hh


theorem survive' (n : ℕ) (hm : Rough (cutoff j) m) (hr : r < m)
    (hh : m*(cutoff j)^(256+s) ≤ H) :
    |(#{i ∈ candidates n H (primesTo (cutoff j)) | i%m=r}:ℝ) -
       H/(m:ℝ) * delta n (cutoff j)| ≤
       2^243/2^s * (H/(m:ℝ)) * delta n (cutoff j) := by
  have he := survive n hm hr hh
  have ht := progression_size (by omega) hh
  have hd := (delta_pos n (cutoff j)).le
  have hl := len_real (H:=H) (r:=r) (by omega : 0 < m)
  have hv := abs_sub_le (#{i ∈ candidates n H (primesTo (cutoff j)) | i%m=r}:ℝ)
    ((len m H r:ℝ)*delta n (cutoff j)) (H/(m:ℝ)*delta n (cutoff j))
  rw [← sub_mul,abs_mul,abs_of_nonneg hd] at hv
  have hj := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=s)
  have hk : (len m H r:ℝ) ≤ 2*(H/(m:ℝ)) := by linarith only [hj,ht,(abs_le.mp hl).2]
  have hh' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hl hd) (by positivity : (0:ℝ) ≤ 2^s)
  have hb := mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ 2^s)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^s)
  rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ (by positivity : (2:ℝ)^s ≠ 0)]
  linarith only [hh',hb,he,mul_le_mul_of_nonneg_right ht hd,
    mul_le_mul_of_nonneg_right hk hd,mul_nonneg (zero_le_one.trans (hj.trans ht)) hd]


theorem rough_odd (hz : 2 ≤ Z) (hm : Rough Z m) : m%2=1 := by
  have h : ¬2 ∣ m := fun hd => (hm 2 Nat.prime_two hd).not_ge hz
  omega

theorem survive_point (n : ℕ) (hm : Rough (cutoff j) m) (hr : r < m)
    (hh : m*(cutoff j)^(256+s) ≤ H) :
    |(#{i ∈ candidates n H (primesTo (cutoff j)) | point n i%m=r}:ℝ) -
       H/(m:ℝ) * delta n (cutoff j)| ≤
       2^243/2^s * (H/(m:ℝ)) * delta n (cutoff j) := by
  obtain ⟨b,hb,he⟩ := index_residue (a:=phase n)
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (rough_odd (cutoff_le j) hm))) hr
  simp only [point,he]
  exact survive' n hm hb hh

theorem survive_block (n : ℕ) (hm : Rough (cutoff j) m)
    (hh : m*(cutoff j)^(256+s) ≤ H) :
    |(#{i ∈ candidates n H (primesTo (cutoff j)) | point n i%m ∈ blocked n m}:ℝ) -
       (blocked n m).card * (H/(m:ℝ) * delta n (cutoff j))| ≤
       (blocked n m).card * (2^243/2^s * (H/(m:ℝ)) * delta n (cutoff j)) := by
  rw [← sum_card_fiberwise_eq_card_filter,Nat.cast_sum,← nsmul_eq_mul,← sum_const,
    ← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  exact le_trans (abs_sum_le_sum_abs ..) (sum_le_sum fun _ hr =>
    survive_point n hm (mem_range.mp (mem_filter.mp hr).1) hh)

end
end Straight

end A262954
