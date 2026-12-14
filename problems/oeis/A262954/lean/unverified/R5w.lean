import R5v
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

def errorAt (n N H p : ℕ) := ∑ i ∈ clean n N H, (seen n i p - 2/(p:ℝ))

theorem sum_error (n N H : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, errorAt n N H p = total n N H S - (clean n N H).card * ∑ p ∈ S, g p := by
  simp only [errorAt,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,total_eq,g]

theorem allowed_budget (hn : Ready Y N) (hl : Real.log X ≤ 7.37*Real.log N)
    (n : ℕ) (T : Finset ℕ) : ∑ p ∈ allowed n N X T, g p ≤ 1.998 := by
  have he := budget hn hl
  rw [window,← Uniform.pool_sdiff] at he
  exact (sum_le_sum_of_subset_of_nonneg
    ((allow_sub n N X T).trans (show regular n N X ⊆ pool N X from filter_subset ..))
    (fun _ _ _ => by unfold g; positivity)).trans he

theorem Short.force (ht : Short n N H T) (g₀ : Ready Y N) (hw : (2*H)^4 ≤ n)
    (hh : Real.exp (2.09*Real.log N) ≤ H) (hf : ¬GoalAt n) (hu : 8*n+1 ≤ N*X)
    (hx : X ≤ 8*n+1) (hm : 8*n+1 ≤ N^9) (hl : Real.log X ≤ 7.37*Real.log N) :
    0.0007 * (clean n N H).card ≤ ∑ p ∈ allowed n N X T, errorAt n N H p := by
  rw [sum_error]
  linarith only [mul_le_mul_of_nonneg_left (allowed_budget g₀ hl n T)
    (Nat.cast_nonneg (α:=ℝ) (clean n N H).card),
    ht.large g₀ hw hh hf hu,filter_cost g₀ hw hh hx hm T,
    Nat.cast_nonneg (α:=ℝ) (clean n N H).card]

def setAt (n r : ℕ) := clean n (step r) (r^209)

def pairedAt (n r : ℕ) (T : Finset ℕ) := allowed n (step r) (limit r) T

theorem Located.require (h : Located Y r n) (hf : ¬GoalAt n)
    (ht : Short n (step r) (r^209) T) :
    0.0007 * (setAt n r).card ≤
      ∑ p ∈ pairedAt n r T, errorAt n (step r) (r^209) p := by
  have hu := base_upper h.big h.below
  exact ht.force h.ready h.fits (base_exp h.pos).le hf hu (base_lower h.fits)
    (base_ninth h.pos hu) (base_log r).le

theorem Located.size (h : Located Y r n) :
    0.01*↑(r^209:ℕ)*volume n (step r) ≤ (setAt n r).card :=
  clean_volume h.ready h.fits (base_exp h.pos).le

theorem Located.enough (h : Located Y r n) :
    (20000:ℝ) ≤ (setAt n r).card := clean_many_indices h.ready h.fits (base_exp h.pos).le

theorem short_failure : ∃ J, ∀ n ≥ J, ¬GoalAt n →
    ∃ r, base r ≤ n ∧ n < base (r+1) ∧
    0.01*↑(r^209:ℕ)*volume n (step r) ≤ (setAt n r).card ∧
    ∀ T, Short n (step r) (r^209) T →
      0.0007 * (setAt n r).card ≤ ∑ p ∈ pairedAt n r T, errorAt n (step r) (r^209) p := by
  obtain ⟨Y,J,hJ⟩ := locate
  refine ⟨J,fun n hn hf => ?_⟩
  obtain ⟨r,h⟩ := hJ n hn
  exact ⟨r,h.fits,h.below,h.size,fun _ => h.require hf⟩

end
end Linear



end A262954
