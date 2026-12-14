import R5n
open OMA.S_oeis_a262954
namespace A262954
namespace Linear
open Finset Sift SplitSieve
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N : ℕ} {A S T d e : Finset ℕ}
variable {x y z u v w t c W : ℝ} {h : Bool}
open RedLog (pool mem_pool factors rate)
open Moments (seen)

theorem all_inside (hi : 2 ≤ (factors n N i).card) (hn : 0 < N) (hu : 8*n+1 ≤ N*X) :
    factors n N i ⊆ pool N X := by
  intro p hp
  obtain ⟨q,hq,hne⟩ := exists_mem_ne hi p
  have he := RedCut.pair_le hq hp hne
  obtain ⟨h₁,h₂,_,h₃⟩ := mem_pool.mp (mem_filter.mp hp).1
  have hl := (mem_pool.mp (mem_filter.mp hq).1).2.2.2
  exact mem_pool.mpr ⟨h₁,h₂,le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right p hl.le).trans (he.trans hu)) hn,h₃⟩

theorem seen_nn (n i p : ℕ) : 0 ≤ seen n i p := by unfold seen; split <;> norm_num

theorem two_primes (hn : 0 < N) (hu : 8*n+1 ≤ N*X) (hf : ¬∃ y, P n (point n i) y)
    (hw : (2*H)^4 ≤ n) (hi : i ∈ live n N H) :
    2 ≤ ∑ p ∈ pool N X, seen n i p := by
  have h := RedLog.factors_many hw hi hf
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (all_inside h hn hu)
    (fun p _ _ => seen_nn n i p))
  rw [sum_congr rfl (show ∀ p ∈ factors n N i, seen n i p = 1 from
    fun p hp => if_pos (mem_filter.mp hp).2),sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast h

theorem actual_min (hn : 0 < N) (hu : 8*n+1 ≤ N*X) (hf : ¬GoalAt n) (hw : (2*H)^4 ≤ n) :
    2*((live n N H).card:ℝ) - 2 ≤ ∑ p ∈ pool N X, ∑ i ∈ live n N H, seen n i p := by
  obtain ⟨T,ht,hl,hm⟩ := misses_subset (live n N H) hf
  rw [sum_comm]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht
    (fun i _ _ => sum_nonneg fun p _ => seen_nn n i p))
  apply le_trans _ (sum_le_sum (fun i hi => two_primes hn hu (hm i hi) hw (ht hi)))
  rw [sum_const,nsmul_eq_mul]
  have hc : ((live n N H).card:ℝ) ≤ T.card+1 := by
    exact_mod_cast (show (live n N H).card ≤ T.card+1 by omega)
  linarith only [hc]

def gap (n N H p : ℕ) := ∑ i ∈ live n N H, (seen n i p - rate n p)

theorem gap_lower (hn : Ready Y N) (hu : 8*n+1 ≤ N*X) (hf : ¬GoalAt n)
    (hw : (2*H)^4 ≤ n) (hh : Real.exp (2.09*Real.log N) ≤ H)
    (hl : Real.log X ≤ 7.37*Real.log N) :
    0.0019 * (live n N H).card ≤ ∑ p ∈ pool N X, gap n N H p := by
  have hr : ∑ p ∈ pool N X, rate n p ≤ 1.998 := by
    have he := budget hn hl
    rw [window,← Uniform.pool_sdiff] at he
    refine le_trans (sum_le_sum fun p hp => ?_) he
    obtain ⟨h₁,h₂,_⟩ := mem_pool.mp hp
    exact div_le_div_of_nonneg_right (by exact_mod_cast bad_roots h₁ h₂ n) (Nat.cast_nonneg _)
  simp only [gap,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have hh' : (20000:ℝ) ≤ (live n N H).card := by exact_mod_cast live_mass n hn hh
  linarith only [actual_min hn.pos hu hf hw,hh',mul_le_mul_of_nonneg_left hr
    (Nat.cast_nonneg (α:=ℝ) (live n N H).card)]

end
end Linear



end A262954
