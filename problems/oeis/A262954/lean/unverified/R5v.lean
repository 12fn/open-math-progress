import R5u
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

def total (n N H : ℕ) (T : Finset ℕ) := ∑ i ∈ clean n N H, uses n i T

theorem total_eq (n N H : ℕ) (T : Finset ℕ) :
    total n N H T = ∑ p ∈ T, ∑ i ∈ clean n N H, seen n i p := sum_comm

theorem total_mono (n N H : ℕ) (ht : T ⊆ S) : total n N H T ≤ total n N H S := by
  rw [total_eq,total_eq]
  exact sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => sum_nonneg fun _ _ => seen_nn ..

theorem paired_lower (hw : (2*H)^4 ≤ n) (hf : ¬GoalAt n)
    (hn : 0 < N) (hu : 8*n+1 ≤ N*X) (T : Finset ℕ) :
    2*(clean n N H).card - 2 ≤ total n N H (paired n N X T) + 2*total n N H T := by
  obtain ⟨U,ht,hl,hm⟩ := misses_subset (clean n N H) hf
  rw [total,total,mul_sum,← sum_add_distrib]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ =>
    add_nonneg (uses_nn ..) (mul_nonneg (by norm_num) (uses_nn ..))))
  apply le_trans _ (sum_le_sum (fun i hi => cost_pair hw (ht hi) (hm i hi) hn hu T))
  rw [sum_const,nsmul_eq_mul]
  have hc : ((clean n N H).card:ℝ) ≤ U.card+1 := by exact_mod_cast hl
  linarith only [hc]

def Short (n N H : ℕ) (T : Finset ℕ) := (∀ p ∈ T,
    p ∈ primes p ∧ N < p ∧ Real.exp (1.007*Real.log N) ≤ (H:ℝ)/p) ∧
    ∑ p ∈ T, rate n p ≤ 0.000001

theorem Short.empty (n N H : ℕ) : Short n N H ∅ := by norm_num [Short]

theorem Short.bound (ht : Short n N H T) (g₀ : Ready Y N) (hw : (2*H)^4 ≤ n)
    (hh : Real.exp (2.09*Real.log N) ≤ H) : total n N H T ≤ 0.00037*(clean n N H).card := by
  rw [total_eq]
  apply (sum_le_sum fun p hp => hits_ratio g₀ hw (ht.1 p hp).1 (ht.1 p hp).2.1
    (ht.1 p hp).2.2 hh).trans
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg (α:=ℝ) (clean n N H).card)]

theorem clean_many_indices (h : Ready Y N) (hw : (2*H)^4 ≤ n)
    (hh : Real.exp (2.09*Real.log N) ≤ H) :
    (20000:ℝ) ≤ (clean n N H).card := by
  exact_mod_cast (live_mass n h hh).trans (card_le_card (live_clean hw))

theorem Short.large (ht : Short n N H T) (g₀ : Ready Y N) (hw : (2*H)^4 ≤ n)
    (hh : Real.exp (2.09*Real.log N) ≤ H) (hf : ¬GoalAt n) (hu : 8*n+1 ≤ N*X) :
    1.9991*(clean n N H).card ≤ total n N H (paired n N X T) := by
  linarith only [paired_lower hw hf g₀.pos hu T,clean_many_indices g₀ hw hh,
    ht.bound g₀ hw hh]


theorem pool_sub (hx : X ≤ M) : pool N X ⊆ pool N M := by
  intro p hp
  obtain ⟨ha,hb,hc,hd⟩ := mem_pool.mp hp
  exact mem_pool.mpr ⟨ha,hb,hc.trans hx,hd⟩

theorem pair_sub (n N X : ℕ) (T : Finset ℕ) : paired n N X T ⊆ pool N X :=
  fun _ hp => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).1

theorem single_hits (h : Ready Y N) (hw : (2*H)^4 ≤ n)
    (hh : Real.exp (2.09*Real.log N) ≤ H) (hp : p ∈ pool N X) :
    ∑ i ∈ clean n N H, seen n i p ≤ 0.00004 * (clean n N H).card := by
  apply (sum_le_sum_of_subset_of_nonneg (show clean n N H ⊆ range H from filter_subset ..)
    (fun _ _ _ => seen_nn ..)).trans
  apply (LiveSum.count_seen hw hp).trans
  have hz : (0:ℝ) < N := by exact_mod_cast h.pos
  obtain ⟨ha,hb,_,hc⟩ := mem_pool.mp hp
  have hl : (N:ℝ) ≤ p := by exact_mod_cast hc.le
  have h₁ : (H:ℝ)*rate n p ≤ 2*((H:ℝ)/N) := by
    have he : rate n p ≤ 2/(N:ℝ) := by
      unfold rate
      have hu : ((blocked n p).card:ℝ) ≤ 2 := by exact_mod_cast bad_roots ha hb n
      gcongr
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) H),
      show (H:ℝ)*(2/N) = 2*((H:ℝ)/N) by ring]
  have h₂ := (one_le_div hz).mpr (by exact_mod_cast length_ge h hh : (N:ℝ) ≤ H)
  have h₃ : (H:ℝ)/N ≤ 0.00001 * (live n N H).card := by
    rw [div_le_iff₀ hz]
    linarith only [live_bound n h hh,mul_le_mul_of_nonneg_left h.sparse
      (Nat.cast_nonneg (α:=ℝ) (live n N H).card)]
  have h₄ : ((live n N H).card:ℝ) ≤ (clean n N H).card := by
    exact_mod_cast card_le_card (live_clean hw)
  linarith only [h₁,h₂,h₃,h₄]

def allowed (n N X : ℕ) (T : Finset ℕ) := LiveSum.good n (paired n N X T)

theorem allow_sub (n N X : ℕ) (T : Finset ℕ) : allowed n N X T ⊆ regular n N X := by
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  obtain ⟨h₃,h₄⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp h₁).1).1
  exact mem_filter.mpr ⟨h₃,h₂,h₄⟩

theorem filter_cost (h : Ready Y N) (hw : (2*H)^4 ≤ n)
    (hh : Real.exp (2.09*Real.log N) ≤ H) (hx : X ≤ 8*n+1) (hm : 8*n+1 ≤ N^9)
    (T : Finset ℕ) :
    total n N H (paired n N X T) ≤ total n N H (allowed n N X T) +
      0.00036 * (clean n N H).card := by
  have hs : allowed n N X T ⊆ paired n N X T := filter_subset ..
  have hc : ((paired n N X T \ allowed n N X T).card:ℝ) ≤ 9 := by
    exact_mod_cast LiveSum.sing_card ((pair_sub n N X T).trans (pool_sub hx))
      (by have := h.giant; omega) hm
  rw [total_eq,total_eq,← sum_sdiff hs,add_comm]
  apply add_le_add le_rfl
  apply (sum_le_sum fun p hp => single_hits h hw hh
    (pair_sub n N X T (mem_sdiff.mp hp).1)).trans
  rw [sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) (clean n N H).card)]

end
end Linear



end A262954
