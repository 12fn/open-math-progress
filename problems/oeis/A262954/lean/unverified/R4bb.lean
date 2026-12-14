import R4ba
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

def first (S : Finset ℕ) (J : ℕ) := S.powerset.filter fun d => d.card ≤ J

theorem first_mem : d ∈ first S J ↔ d ⊆ S ∧ d.card ≤ J := by
  simp [first]

theorem alternating (h : S.Nonempty) (hj : Odd J) :
    ∑ d ∈ first S J, w mu d ≤ 0 := by
  obtain ⟨p,hp⟩ := h
  rw [first,sum_filter,← insert_erase hp,sum_powerset_insert (notMem_erase p S),← sum_add_distrib]
  refine sum_nonpos fun d hd => ?_
  have he : p ∉ d := fun h => (notMem_erase p S) (mem_powerset.mp hd h)
  rw [card_insert_of_notMem he,w,w,prod_insert he]
  rcases lt_trichotomy d.card J with hl|hl|hl
  · simp [hl.le, show d.card+1 ≤ J by omega,mu]
  · simp [hl,mu,hj.neg_one_pow]
  simp [not_le.mpr hl,show ¬d.card+1 ≤ J by omega]

theorem omit_sub (hd : d ⊆ S) (t : ℝ) :
    t-height d = (t-height S) + ∑ p ∈ S, if p ∈ d then 0 else Real.log p := by
  have he : ∑ p ∈ S, (if p ∈ d then 0 else Real.log p) = height S-height d := by
    rw [height,height,← sum_sdiff_eq_sub hd]
    simp [sum_filter,sdiff_eq_filter]
  rw [he]
  ring

theorem first_erase (S : Finset ℕ) (p J : ℕ) :
    (first S J).filter (fun d => p ∉ d) = first (S.erase p) J := by
  ext d
  simp only [mem_filter,first_mem,subset_erase]
  tauto


theorem partial_test (hs : ∀ p ∈ S, 0 < p) (ht : height S ≤ t)
    (hc : 2 ≤ S.card) (hj : Odd J) : ∑ d ∈ first S J, w mu d * ramp t d ≤ 0 := by
  have he (d : Finset ℕ) (hd : d ∈ first S J) :
      ramp t d = (t-height S) + ∑ p ∈ S, if p ∈ d then 0 else Real.log p := by
    have hh := (first_mem.mp hd).1
    rw [ramp,max_eq_left (sub_nonneg.mpr ((RedLog.height_le hs hh).trans ht)),omit_sub hh]
  rw [sum_congr rfl (fun d hd => congrArg (w mu d * ·) (he d hd))]
  simp only [mul_add,mul_sum]
  rw [sum_add_distrib,← sum_mul,sum_comm (s:=first S J)]
  apply add_nonpos (mul_nonpos_of_nonpos_of_nonneg
    (alternating (card_pos.mp (by omega : 0 < S.card)) hj) (sub_nonneg.mpr ht))
  refine sum_nonpos fun p hp => ?_
  have h₁ : (S.erase p).Nonempty := card_pos.mp (by rw [card_erase_of_mem hp]; omega)
  have h₂ := mul_nonpos_of_nonpos_of_nonneg (alternating h₁ hj)
    (Real.log_nonneg (by exact_mod_cast hs p hp : (1:ℝ) ≤ p))
  rw [← first_erase,sum_mul,sum_filter] at h₂
  simpa [mul_ite] using h₂


def seen (n i p : ℕ) : ℝ := if p ∣ Sift.residual n i then 1 else 0

def ground (n : ℕ) := pool 3 (8*n+1)

def signed (a : ℕ → ℝ) (d : Finset ℕ) := (-1:ℝ)^d.card * w a d

def test (n J : ℕ) (a : ℕ → ℝ) :=
  ∑ d ∈ first (ground n) J, signed a d * ramp (scale n) d

theorem signed_neg (a : ℕ → ℝ) (d : Finset ℕ) : signed a d = w (-a) d := by
  simp [signed,w,prod_neg]

theorem test_seen (n J i : ℕ) : test n J (seen n i) =
    ∑ d ∈ first (factors n 3 i) J, w mu d * ramp (scale n) d := by
  have hs : factors n 3 i ⊆ ground n := filter_subset ..
  have he : first (factors n 3 i) J ⊆ first (ground n) J := fun d hd =>
    first_mem.mpr ⟨(first_mem.mp hd).1.trans hs,(first_mem.mp hd).2⟩
  unfold test
  rw [← sum_subset he]
  · refine sum_congr rfl fun d hd => congrArg (· * _) ?_
    rw [signed_neg]
    exact prod_congr rfl fun p hp => by
      simp [seen,(mem_filter.mp ((first_mem.mp hd).1 hp)).2,mu]
  intro d hd h
  have hu := first_mem.mp hd
  obtain ⟨p,hp,hv⟩ := not_subset.mp (show ¬d ⊆ factors n 3 i from
    fun hh => h (first_mem.mpr ⟨hh,hu.2⟩))
  have hq : ¬ p ∣ Sift.residual n i := fun h => hv (mem_filter.mpr ⟨hu.1 hp,h⟩)
  rw [signed,w,prod_eq_zero hp (by simp [seen,hq]),mul_zero,zero_mul]

theorem test_miss (hn : (2*H)^4 ≤ n) (hi : i ∈ live n 3 H)
    (hf : ¬∃ y, P n (point n i) y) (hj : Odd J) :
    test n J (seen n i) ≤ 0 := by
  rw [test_seen]
  exact partial_test (RedLog.factors_pos n 3 i) (RedLog.factors_le ..)
    (RedLog.factors_many hn hi hf) hj

end
end Moments


end A262954
