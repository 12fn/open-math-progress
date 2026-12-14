import R5ag
open OMA.S_oeis_a262954
namespace A262954
namespace Progressions
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V : ℕ} {S T d : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
variable {F : Pattern} {r₁ r₂ E₁ E₂ : ℝ}
open Linear (level)
variable {J : ℕ} {L : LocalWeights}

def sumAt (n H N : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ range H, f i * value (roots n) N (point n i)

theorem sumAt_clean (hw : (2*H)^4 ≤ n) (N : ℕ) (f : ℕ → ℝ) :
    sumAt n H N f = ∑ i ∈ clean n N H, f i := by
  have ht : clean n N H ⊆ range H := filter_subset ..
  rw [sumAt,← inter_eq_right.mpr ht,← filter_mem_eq_inter,sum_filter]
  exact sum_congr rfl fun i hi => by rw [screen hw hi]; split <;> simp

theorem sumAt_norm (n H N : ℕ) (f : ℕ → ℝ) :
    output n H N f (complete (roots n)) = Linear.norm (roots n) N * sumAt n H N f := by
  rw [sumAt,mul_sum]
  exact sum_congr rfl fun i _ => by rw [norm_pass]; ring

def fee (h : Bool) (Y N : ℕ) (W : ℝ) := allowance h (coeff Y) N W * B N

structure Can (h : Bool) (Y N : ℕ) (W : ℝ) : Prop where
  pos : 0 < Y
  large : 100000*D ≤ Real.log Y
  ge : Y ≤ N
  fits : start h ≤ Linear.level (coeff Y) N W

theorem Can.positive (hc : Can h Y N W) : 0 ≤ fee h Y N W :=
  mul_nonneg (pay_nn (coeff_pos (by linarith [log_huge hc.large])) hc.fits) (B_pos _).le

theorem single_fit (hc : Can h Y N W) (hf : Fair H N f t η (reach Y W)) (n : ℕ) :
    dir h (sumAt n H N f - t*volume n N) ≤
      (t*fee h Y N W + η*B N^2)*volume n N := by
  have he := weighted hc.pos hc.large hc.ge h W hc.fits hf n (complete (roots n))
  rw [sumAt_norm,transfer] at he
  apply he.trans_eq
  unfold volume fee
  ring

theorem volume_hit (hp : N+1 ∈ primes (N+1)) (n : ℕ) :
    volume n (N+1) = (1-rate n (N+1))*volume n N := by
  have hn : N+1 ∉ primes N := fun h => (Nat.lt_succ_self _).not_ge (mem_primes.mp h).2.2
  rw [volume_eq,volume_eq,primes_hit hp,prod_insert hn]

theorem volume_same (hp : N+1 ∉ primes (N+1)) (n : ℕ) :
    volume n (N+1) = volume n N := by rw [volume_eq,volume_eq,primes_none hp]

theorem rate_le (hp : p ∈ primes M) (n : ℕ) : rate n p ≤ g p :=
  div_le_div_of_nonneg_right (by exact_mod_cast bad_roots (mem_primes.mp hp).1 (mem_primes.mp hp).2.1 n) (Nat.cast_nonneg _)

theorem volume_compare (hp : N+1 ∈ primes (N+1)) (n : ℕ) :
    volume n N * B N ≤ volume n (N+1) * B (N+1) := by
  have he := rate_le hp n
  have hu : 1 ≤ (1-rate n (N+1))*(1+odds (N+1)) := by
    have hl := mul_le_mul_of_nonneg_right he
      (show 0 ≤ 1+odds (N+1) by linarith [odds_pos hp])
    linarith only [hl,g_mul_odds hp]
  rw [volume_hit hp,B_hit hp]
  linarith only [mul_le_mul_of_nonneg_right hu (mul_pos (volume_pos n N) (B_pos N)).le]


theorem sumAt_hit (hp : N+1 ∈ primes (N+1)) (n H : ℕ) (f : ℕ → ℝ) :
    sumAt n H (N+1) f = sumAt n H N f -
      ∑ j ∈ blocked n (N+1), sumAt n H N (select n (N+1) j f) := by
  rw [sumAt,sumAt,show (∑ j ∈ blocked n (N+1), sumAt n H N (select n (N+1) j f)) =
    ∑ i ∈ range H, ∑ j ∈ blocked n (N+1), select n (N+1) j f i * value (roots n) N (point n i)
    from sum_comm,← sum_sub_distrib]
  have hn : N+1 ∉ primes N := fun h => (Nat.lt_succ_self _).not_ge (mem_primes.mp h).2.2
  refine sum_congr rfl fun i _ => ?_
  simp only [select,ite_mul,zero_mul,sum_ite_eq,value,primes_hit hp,prod_insert hn,roots,binary]
  split <;> ring

theorem sumAt_delta (hp : N+1 ∈ primes (N+1)) (n H : ℕ) (f : ℕ → ℝ) (t : ℝ) :
    sumAt n H (N+1) f - t*volume n (N+1) =
      sumAt n H N f - t*volume n N - ∑ j ∈ blocked n (N+1),
        (sumAt n H N (select n (N+1) j f) - t/((N+1:ℕ):ℝ)*volume n N) := by
  rw [sumAt_hit hp,volume_hit hp,sum_sub_distrib,sum_const,nsmul_eq_mul,rate]
  ring

theorem toll_step (hp : N+1 ∈ primes (N+1)) (n : ℕ) :
    (1+rate n (N+1))*(B N^2*volume n N) ≤ B (N+1)^2*volume n (N+1) := by
  have he := (rate_le hp n).trans (log_odds_range hp).1 |>.trans (log_odds_range hp).2
  have hl : (1+rate n (N+1))*B N ≤ B (N+1) := by
    rw [B_hit hp]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl he) (B_pos _).le
  have hu := mul_le_mul hl (volume_compare hp n)
    (mul_pos (volume_pos n N) (B_pos N)).le (B_pos _).le
  linarith only [hu]

end
end Progressions



end A262954
