import R5o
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

theorem Ready.sparse (h : Ready Y N) : 10000000*B N ≤ N := by
  have hp := B_pos N
  rw [← Real.log_le_log_iff (by positivity) (by exact_mod_cast h.pos),
    Real.log_mul (by norm_num) hp.ne']
  have hl : Real.log 10000000 ≤ 70 := by
    have he := Real.log_pow (10:ℝ) 7
    norm_num at he
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (10:ℝ))]
  linarith only [hl,B_log h.pos h.log,log_huge h.log]

theorem length_ge (h : Ready Y N) (hh : Real.exp (2.09*Real.log N) ≤ H) :
    N ≤ H := by
  have ht : Real.exp (Real.log N) ≤ (H:ℝ) := (Real.exp_le_exp.mpr (by
    linarith [log_huge h.log])).trans hh
  rw [Real.exp_log (by exact_mod_cast h.pos)] at ht
  exact_mod_cast ht

theorem pointwise (hn : Ready Y N) (hw : (2*H)^4 ≤ n)
    (hh : Real.exp (2.09*Real.log N) ≤ H) (hp : p ∈ pool N X) :
    |gap n N H p| ≤ 0.00006 * (live n N H).card := by
  have ha := abs_sum_le_sum_abs (fun i => seen n i p - rate n p) (live n N H)
  simp only [abs_sub_comm (seen _ _ _)] at ha
  apply (ha.trans (LiveSum.single_cost hw hp)).trans
  have hz : (0:ℝ) < N := by exact_mod_cast hn.pos
  have hl : (N:ℝ) ≤ p := by exact_mod_cast (mem_pool.mp hp).2.2.2.le
  have h₁ : (H:ℝ)/p ≤ (H:ℝ)/N := by gcongr
  have h₂ := (one_le_div hz).mpr (by exact_mod_cast length_ge hn hh : (N:ℝ) ≤ H)
  have h₃ : (H:ℝ)/N ≤ 0.00001 * (live n N H).card := by
    rw [div_le_iff₀ hz]
    linarith only [live_bound n hn hh,mul_le_mul_of_nonneg_left hn.sparse
      (Nat.cast_nonneg (α:=ℝ) (live n N H).card)]
  linarith only [h₁,h₂,h₃]

def regular (n N X : ℕ) :=
  (pool N X).filter fun p => ¬p ∣ 8*n+1 ∧ (blocked n p).Nonempty

theorem regular_roots (hn : 3 ≤ N) (hx : X ≤ 8*n+1) (hp : p ∈ regular n N X) :
    ∃ x, 0 < x ∧ x < p ∧ x ≠ p-x ∧ blocked n p = {x,p-x} := by
  obtain ⟨hp,hc,x,he⟩ := mem_filter.mp hp
  obtain ⟨ha,hb,hl,hu⟩ := mem_pool.mp hp
  exact ⟨x,Moments.opposite (mem_pool.mpr ⟨ha,hb,hl.trans hx,hn.trans_lt hu⟩) hc he⟩

theorem inactive (hw : (2*H)^4 ≤ n) (hp : p ∈ pool N X) (he : ¬(blocked n p).Nonempty) :
    gap n N H p = 0 := by
  refine sum_eq_zero fun i hi => ?_
  have ht : ¬p ∣ Sift.residual n i := fun h => he ⟨_,
    (residue_divides (mem_pool.mp hp).1 (phase_spec hw (live_spec.mp hi).1).1).mpr h⟩
  rw [seen,if_neg ht,rate,not_nonempty_iff_eq_empty.mp he]
  simp


theorem regular_gap (hn : Ready Y N) (hu : 8*n+1 ≤ N*X) (hf : ¬GoalAt n)
    (hw : (2*H)^4 ≤ n) (hh : Real.exp (2.09*Real.log N) ≤ H)
    (hl : Real.log X ≤ 7.37*Real.log N) (hx : X ≤ 8*n+1) (hm : 8*n+1 ≤ N^9) :
    0.0013 * (live n N H).card ≤ ∑ p ∈ regular n N X, gap n N H p := by
  have ht : pool N X ⊆ pool N (8*n+1) := by
    intro p hp
    obtain ⟨ha,hb,hc,hd⟩ := mem_pool.mp hp
    exact mem_pool.mpr ⟨ha,hb,hc.trans hx,hd⟩
  let U := LiveSum.good n (pool N X)
  have hU : U ⊆ pool N X := filter_subset ..
  have hR : regular n N X ⊆ U := by
    intro p hp
    obtain ⟨ha,hb,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨ha,hb⟩
  have hs : ∑ p ∈ regular n N X, gap n N H p = ∑ p ∈ U, gap n N H p := by
    apply sum_subset hR
    intro p hp he
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact inactive hw ha (fun hu => he (mem_filter.mpr ⟨ha,hb,hu⟩))
  have h₁ : ((pool N X \ U).card:ℝ) ≤ 9 := by
    exact_mod_cast LiveSum.sing_card ht (by have := hn.giant; omega) hm
  have h₂ : ∑ p ∈ pool N X \ U, gap n N H p ≤
      ∑ _p ∈ pool N X \ U, (0.00006:ℝ) * (live n N H).card :=
    sum_le_sum fun p hp => (le_abs_self _).trans (pointwise hn hw hh (mem_sdiff.mp hp).1)
  rw [sum_const,nsmul_eq_mul] at h₂
  have h₃ := gap_lower hn hu hf hw hh hl
  rw [← sum_sdiff hU] at h₃
  rw [hs]
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right h₁
    (Nat.cast_nonneg (α:=ℝ) (live n N H).card),Nat.cast_nonneg (α:=ℝ) (live n N H).card]

end
end Linear



end A262954
