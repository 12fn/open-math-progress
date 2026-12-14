import J56
namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

theorem reciprocal_bound (hy : 8 ≤ Y) (hx : Y^40 ≤ X) (hd : 0 < d) :
    (large X Y d).card * (factor 8 * log Y ^ 2) ≤ 8*X*Collision.weight 8 Y d := by
  have hs : large X Y d ⊆ range (X+1) := by
    intro x h
    exact mem_range.mpr (Nat.lt_succ_of_le
      (mem_primesLE.mp (mem_filter.mp (mem_filter.mp h).1).1).1)
  have hg := sieve_subset (by decide : 8 ≤ 8) hy
    (show keep Y d ⊆ primes 8 Y from sdiff_subset)
    (hx.trans (Nat.le_succ X)) hs (fun p hp => noncollision hd hp)
  have hp : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hw := (Collision.positive 8 Y d).le
  have hb := mul_le_mul_of_nonneg_left (omitted d Y)
    (show 0 ≤ ((large X Y d).card:ℝ)*(factor 8 * log Y ^ 2) from
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (factor_pos _).le (sq_nonneg _)))
  have ht := mul_le_mul_of_nonneg_right hg hw
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hp
  push_cast at ht
  linarith only [ht,hb,mul_le_mul_of_nonneg_right hx' hw]

theorem pair_price (hk : 3 ≤ k) (hx : (2^k)^40 ≤ X) (hd : 0 < d) :
    ((large X (2^k) d).card:ℝ)*k^2 ≤ 800*X*Collision.weight 8 (2^k) d := by
  have hh := reciprocal_bound (Nat.pow_le_pow_right (by decide : 0 < 2) hk : 8 ≤ 2^k) hx hd
  rw [← Triple.base_sq,Coarse.base_eight,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hh
  have hu : (k:ℝ)/2 ≤ (k:ℝ)*log 2 := by
    linarith only [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k),
      Nat.cast_nonneg (α:=ℝ) k]
  have hv := pow_le_pow_left₀ (by positivity) hu 2
  have hw : (k:ℝ)^2 ≤ 100*((8/35)^2 * ((k:ℝ)*log 2)^2) := by
    linarith only [hv,sq_nonneg (k:ℝ)]
  linarith only [hh,mul_le_mul_of_nonneg_left hw
    (Nat.cast_nonneg (α:=ℝ) (large X (2^k) d).card)]

end
end A239428.Spread
