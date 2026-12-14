import R4bv
open OMA.S_oeis_a262954
namespace A262954
namespace Moments
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open RedLog (pool mem_pool pool_sub scale factors rate negRate mu)
open A262954.Uniform (roots roots_ok)
open scoped Classical
noncomputable section
variable {n i p q j k K J r H M X Y b W N : ℕ} {S T d e : Finset ℕ} {t u : ℝ}
variable {c : ℕ × ℕ} {F G : ℕ → ℕ} {a : Input} {U : ℕ → ℕ}
variable {A B : Finset ℕ}
variable {l v : ℕ}

theorem last_large (h : bounded n J k (K+1) b Y) (hl : K+1 ≤ J) (hv : v ≤ b)
    (ha : A ∈ free n J k K (b-v) Y) (hp : p ∈ lastPrimes n J k Y v A) :
    (Explicit.length n:ℝ) ≤ 128*charge n*(p:ℝ)^J := by
  have hh := (last_mem.mp hp).2.2
  have he : modulus A ≤ p^K := by
    have hu : modulus A ≤ ∏ _x ∈ A, p :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun x hx => (hh x hx).le)
    rwa [prod_const,(free_mem.mp ha).2.1] at hu
  have ht := (mem_pool.mp (last_mem.mp hp).1).1.pos
  have hu : p * modulus A ≤ p^J :=
    (Nat.mul_le_mul_left _ he).trans (by rw [← pow_succ']; exact Nat.pow_le_pow_right ht hl)
  exact (size_pair h hv ha hp).1.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hu) (mul_nonneg (by norm_num) (charge_pos n).le))

theorem factor_count (hx : 0 < X) (hn : X ≤ 8*n+1) : X.primeFactors.card ≤ bits n := by
  have hh : (∏ _p ∈ X.primeFactors, 2) ≤ ∏ p ∈ X.primeFactors, p :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le
  rw [prod_const] at hh
  by_contra! he
  exact (bits_lt n).not_ge ((Nat.pow_le_pow_right (by decide) he.le).trans
    (hh.trans ((Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd X)).trans hn)))

theorem hits_few (T : Finset (Finset ℕ)) (ht : ∀ A ∈ T, A ∈ free n J k K b Y)
    (i : ℕ) :
    #{A ∈ T | modulus A ∣ Sift.residual n i} ≤ bits n ^ K := by
  let R := Sift.residual n i
  have hs : T.filter (fun A => modulus A ∣ R) ⊆ powersetCard K R.primeFactors := by
    intro A h
    obtain ⟨h,hd⟩ := mem_filter.mp h
    obtain ⟨ha,hc,_⟩ := free_mem.mp (ht A h)
    refine mem_powersetCard.mpr ⟨fun p hp => Nat.mem_primeFactors.mpr ?_,hc⟩
    exact ⟨(mem_pool.mp (ha hp)).1,(dvd_prod_of_mem (fun x => x) hp).trans hd,
      (res_pos n i).ne'⟩
  apply le_trans (card_le_card hs)
  rw [card_powersetCard]
  exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left
    (factor_count (res_pos n i) (RedLog.residual_le n i)) _)


theorem prime_sum (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H) (hp : p ∈ ground n) :
    ∑ i ∈ range H, |rate n p - sample n r i p| ≤ 4*((H:ℝ)/p)+2 := by
  have hd : {p} ⊆ ground n := singleton_subset_iff.mpr hp
  have he := (abs_le.mp (err_bound hn hr hd)).1
  obtain ⟨ha,hb,_,hc⟩ := mem_pool.mp hp
  simp only [w,prod_singleton,roots,if_pos (And.intro hc hb),err] at he
  have ht : ((blocked n p).card:ℝ) ≤ 2 := by exact_mod_cast bad_roots ha hb n
  have hu : (H:ℝ)*rate n p ≤ 2*((H:ℝ)/p) := by
    rw [rate,← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by rw [mul_comm]; gcongr) (by positivity)
  apply le_trans (b:=∑ i ∈ range H, (rate n p + sample n r i p))
  · refine sum_le_sum fun i _ => (abs_sub ..).trans ?_
    have hh : 0 ≤ sample n r i p := by unfold sample seen; split <;> norm_num
    rw [abs_of_nonneg hh,abs_of_nonneg (rate_pos ..)]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith only [ht,he,hu]

theorem one_prime (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H) (hp : p ∈ ground n)
    (T : Finset (Finset ℕ)) (ht : ∀ A ∈ T, A ∈ free n J k K b Y) :
    |∑ A ∈ T, primeError n H r (modulus A) p| ≤
      (bits n:ℝ)^K * (4*((H:ℝ)/p)+2) := by
  unfold primeError
  rw [sum_comm]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans _ (mul_le_mul_of_nonneg_left (prime_sum hn hr hp) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hits_few T ht (r+3*i)) (abs_nonneg _)

end
end Moments


end A262954
