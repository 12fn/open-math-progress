import R5ah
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

def Bound (h : Bool) (n H N : ℕ) (f : ℕ → ℝ) (t η b : ℝ) :=
  dir h (sumAt n H N f - t*volume n N) ≤ (t*b + η*B N)* (volume n N * B N)

theorem Can.bound (hc : Can h Y N W) (hf : Fair H N f t η (reach Y W)) (n : ℕ) :
    Bound h n H N f t η (allowance h (coeff Y) N W) :=
  (single_fit hc hf n).trans_eq (by unfold fee; ring)

theorem Bound.skip (hp : N+1 ∉ primes (N+1)) (hh : Bound h n H N f t η x) :
    Bound h n H (N+1) f t η x := by
  simpa only [Bound,sumAt,value,primes_none hp,B_skip hp,volume_same hp] using hh

theorem Bound.join (hp : N+1 ∈ primes (N+1)) (ha : Bound h n H N f t η x)
    (hb : ∀ j ∈ blocked n (N+1), Bound (!h) n H N (select n (N+1) j f)
      (t/↑(N+1)) (η/↑(N+1)) y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) (he : 0 ≤ η) :
    Bound h n H (N+1) f t η (x + rate n (N+1)*y) := by
  rw [Bound,sumAt_delta hp,dir_sub,dir_sum]
  have hl := sum_le_sum (show ∀ j ∈ blocked n (N+1),
    dir (!h) (sumAt n H N (select n (N+1) j f) - t/↑(N+1)*volume n N) ≤
      (t/↑(N+1)*y + η/↑(N+1)*B N)*(volume n N*B N) from hb)
  rw [sum_const,nsmul_eq_mul] at hl
  apply (add_le_add (show _ ≤ _ from ha) hl).trans
  have hv := mul_le_mul_of_nonneg_left (volume_compare hp n)
    (mul_nonneg ht (add_nonneg hx (mul_nonneg (Moments.rate_pos n (N+1)) hy)))
  have hu := mul_le_mul_of_nonneg_left (toll_step hp n) he
  rw [rate] at hv hu ⊢
  simp only [div_eq_mul_inv] at hv hu ⊢
  linarith only [hv,hu]

def line (h : Bool) (Y : ℕ) (W : ℝ) (n p : ℕ) :=
  rate n p * allowance (!h) (coeff Y) (p-1) (W-Real.log p)

def compound (h : Bool) (Y J N : ℕ) (W : ℝ) (n : ℕ) :=
  allowance h (coeff Y) J W + ∑ p ∈ pool J N, line h Y W n p

structure Plan (h : Bool) (Y J N : ℕ) (W : ℝ) : Prop extends Can h Y J W where
  later : J ≤ N
  all : ∀ p ∈ pool J N, Can (!h) Y (p-1) (W-Real.log p)


theorem Can.nonnegative (hc : Can h Y N W) : 0 ≤ allowance h (coeff Y) N W :=
  pay_nn (coeff_pos (by linarith [log_huge hc.large])) hc.fits

theorem Plan.nonnegative (hc : Plan h Y J N W) (n : ℕ) : 0 ≤ compound h Y J N W n :=
  add_nonneg hc.toCan.nonnegative (sum_nonneg fun p hp =>
    mul_nonneg (Moments.rate_pos n p) (hc.all p hp).nonnegative)

theorem Plan.bound (hc : Plan h Y J N W) (hf : Fair H N f t η (reach Y W)) (n : ℕ) :
    Bound h n H N f t η (compound h Y J N W n) := by
  have hle := hc.later
  induction N, hle using Nat.le_induction with
  | base =>
    rw [compound,Uniform.pool_sdiff,sdiff_self,show (⊥ : Finset ℕ) = ∅ from rfl,sum_empty,add_zero]
    exact hc.toCan.bound hf n
  | succ N hn ih =>
    have hc' : Plan h Y J N W :=
      ⟨hc.toCan,hn,fun p hp => hc.all p (Linear.pool_sub (Nat.le_succ _) hp)⟩
    have ht := ih hc' (hf.down N.le_succ le_rfl)
    by_cases hp : N+1 ∈ primes (N+1)
    · have hq : N+1 ∈ pool J (N+1) := by
        obtain ⟨h₁,h₂,h₃⟩ := mem_primes.mp hp
        exact mem_pool.mpr ⟨h₁,h₂,h₃,by omega⟩
      have hs : pool J (N+1) = insert (N+1) (pool J N) := by
        ext p
        simp only [mem_insert,mem_pool]
        have := mem_pool.mp hq
        grind
      have he : N+1 ∉ pool J N := fun h => (Nat.lt_succ_self _).not_ge (mem_pool.mp h).2.2.1
      rw [compound,hs,sum_insert he,add_left_comm,← compound,add_comm (line _ _ _ _ _)]
      have hu := hc.all _ hq
      rw [Nat.add_sub_cancel] at hu
      unfold line
      rw [Nat.add_sub_cancel]
      apply ht.join hp _ (hc'.nonnegative _) hu.nonnegative hf.total_nn hf.tol_nn
      intro j hj
      apply hu.bound
      rw [reach_div (Nat.succ_pos _)]
      exact hf.select hp N.lt_succ_self n (mem_range.mp ((sparse_blocks n _ hp).1 hj))
    have hs : pool J (N+1) = pool J N := by rw [Uniform.pool_sdiff,Uniform.pool_sdiff,primes_none hp]
    rw [compound,hs,← compound]
    exact ht.skip hp

def factor (h : Bool) (Y J N : ℕ) (W : ℝ) (n : ℕ) :=
  compound h Y J N W n * B N

theorem Plan.estimate (hc : Plan h Y J N W) (hf : Fair H N f t η (reach Y W))
    (hw : (2*H)^4 ≤ n) :
    dir h ((∑ i ∈ clean n N H, f i) - t*volume n N) ≤
      (t*factor h Y J N W n + η*B N^2)*volume n N := by
  rw [← sumAt_clean hw]
  exact (hc.bound hf n).trans_eq (by unfold factor; ring)

end
end Progressions



end A262954
