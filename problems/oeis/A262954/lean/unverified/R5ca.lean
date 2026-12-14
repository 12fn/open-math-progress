import R5bz
open OMA.S_oeis_a262954
namespace A262954
namespace LastPair
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate factors)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s t L : ℕ} {S T d e : Finset ℕ}
variable {x y z u v : ℝ}
open Moments (seen)
open Rows5 (chain)
set_option exponentiation.threshold 4096

theorem budget (hn : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hx : 0 < x) (hy : Real.log x + 0.00002 ≤ y) (hh : 0 ≤ y)
    (hu : Real.log X ≤ x*Real.log N) :
    ∑ p ∈ pool N X, g p ≤ y := by
  rcases le_total X N with h|h
  · rw [Rows5.no_pool h,sum_empty]; exact hh
  have ht : 0 < Real.log N := by linarith [log_huge hz]
  have hl := ht.trans_le (Real.log_le_log (by exact_mod_cast hn)
    (by exact_mod_cast h : (N:ℝ) ≤ X))
  have he := Real.log_le_log hl hu
  rw [Real.log_mul hx.ne' ht.ne'] at he
  have hc : 2*C/Real.log N ≤ 0.00002 := by
    rw [div_le_iff₀ ht]
    unfold D at hz; linarith
  rw [Uniform.pool_sdiff,sum_sdiff_eq_sub (primes_mono h)]
  change R X - R N ≤ _
  linarith only [he,hc,hy,R_bound hn ht h]

theorem log_two_tenth : Real.log 2.1 + 0.00002 ≤ 0.75 := by
  have ht := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2.1:ℝ)/2)
  rw [Real.log_div (by norm_num) (by norm_num)] at ht
  linarith only [Real.log_two_lt_d9,ht]

theorem high_budget (hn : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hm : M < N^4) : ∑ p ∈ pool N (Nat.sqrt M), g p ≤ 0.70 := by
  have he : Nat.sqrt M ≤ N^2 := by
    have h₁ := Nat.sqrt_le M
    by_contra! hv
    have hh := Nat.pow_lt_pow_left hv (by decide : 2 ≠ 0)
    rw [← pow_mul,sq M.sqrt] at hh
    exact hm.not_ge (hh.le.trans h₁)
  apply (sum_le_sum_of_subset_of_nonneg (Linear.pool_sub he)
    (fun p _ _ => by unfold g; positivity)).trans
  apply budget hn hz (x:=2) (by norm_num) (by linarith [Real.log_two_lt_d9]) (by norm_num)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]

def bridge (r : ℕ) := r^210

theorem climbs (h : Located Y r n) : step r ≤ bridge r :=
  Nat.pow_le_pow_right h.pos (by decide : 100 ≤ 210)

theorem fourth (h : Located Y r n) : 8*n+1 < (bridge r)^4 := by
  have hh := base_upper h.big h.below
  have hp : 1 < r := (show 1 < 2^843 by decide).trans_le h.big
  rw [step,limit,← pow_add] at hh
  rw [bridge,← pow_mul]
  exact hh.trans_lt (Nat.pow_lt_pow_right hp (by decide))

theorem four (h : Located Y r n) : 4*r^209 ≤ bridge r := by
  rw [bridge,pow_succ' r 209]
  exact Nat.mul_le_mul_right _ ((by decide : 4 ≤ 2^843).trans h.big)

theorem bridge_budget (h : Located Y r n) :
    ∑ p ∈ pool (step r) (bridge r), g p ≤ 0.75 := by
  apply budget h.ready.pos h.ready.log (by norm_num : 0 < (2.1:ℝ)) log_two_tenth (by norm_num)
  rw [bridge,step,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
  push_cast; exact le_of_eq (by ring)

theorem last_budget (h : Located Y r n) :
    ∑ p ∈ RootMoment.poolHalf n (bridge r), g p ≤ 0.70 :=
  high_budget (h.ready.pos.trans_le (climbs h))
    (h.ready.log.trans (Real.log_le_log (by exact_mod_cast h.ready.pos)
      (by exact_mod_cast climbs h))) (fourth h)

end
end LastPair


end A262954
