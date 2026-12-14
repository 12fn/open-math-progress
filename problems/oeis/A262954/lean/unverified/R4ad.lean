import R4ac
open OMA.S_oeis_a262954
namespace A262954
namespace PairCut
open RedCut
open RedLog
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open scoped Classical
noncomputable section
variable {n N H m i r p q K X Y Z M b : ℕ} {S T d b' : Finset ℕ} {u v t : ℝ} {a : ℕ → ℝ}
open Local Bilinear LowFreq
open scoped ComplexConjugate
variable {x y b₁ b₂ c l h j W A L : ℕ}

theorem prod_dvd_iff (hd : d ⊆ pool Z M) :
    modulus d ∣ b ↔ ∀ p ∈ d, p ∣ b := by
  have he := hd.trans (pool_sub ..)
  induction d using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p d hp ih =>
    obtain ⟨ht,hd⟩ := insert_subset_iff.mp hd
    obtain ⟨_,he⟩ := insert_subset_iff.mp he
    have hc := mod_coprime (mem_pool.mp ht).1 he hp
    rw [show modulus (insert p d) = p*modulus d by rw [modulus,modulus,prod_insert hp],
      forall_mem_insert]
    specialize ih hd he
    exact ⟨fun h => ⟨(dvd_mul_right ..).trans h,ih.mp ((dvd_mul_left ..).trans h)⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 (ih.mpr h.2)⟩

theorem mu_chi (hz : 1 < Z) (hd : d ⊆ pool Z M) :
    w RedLog.mu d = (DivSum.chi 1 (modulus d):ℝ) := by
  induction d using Finset.induction_on with
  | empty => simp [w,modulus,DivSum.chi,DivSum.valid]
  | @insert p d hp ih =>
    obtain ⟨ht,hd⟩ := insert_subset_iff.mp hd
    have he := hd.trans (pool_sub ..)
    have ho := (mem_pool.mp ht).2.1
    have hf : ¬DivSum.valid 1 p := by simp [DivSum.valid]; omega
    rw [show w RedLog.mu (insert p d) = RedLog.mu p*w RedLog.mu d by rw [w,w,prod_insert hp],
      show modulus (insert p d) = p*modulus d by rw [modulus,modulus,prod_insert hp],
      DivSum.chi_mul 1 (by omega : p%2=1) (rough_odd hz (mod_rough he)),ih hd,Int.cast_mul]
    simp [RedLog.mu,DivSum.chi,hf]

theorem neg_gauss (hd : d ⊆ pool Z M) (n : ℕ) :
    w (negRate n) d = gauss n (modulus d) := by
  rw [← weight_mod n (hd.trans (pool_sub ..))]
  refine prod_congr rfl fun p hp => ?_
  have ho := (mem_pool.mp (hd hp)).2.1
  have hf : ¬DivSum.valid 1 p := by simp [DivSum.valid]; omega
  rw [negRate,rate,gauss_eq n (by omega : p%2=1),DivSum.chi,if_neg hf]
  push_cast
  ring


theorem marked_mod (hz : 1 < Z) (n i : ℕ) :
    checkCount n Z i = ∑ d ∈ (pool Z (8*n+1)).powerset,
      (1-(d.card:ℝ))*atDiv n i (modulus d)*cut (scale n) (height d) := by
  rw [count_eq,marked]
  have he : (factors n Z i).powerset = (pool Z (8*n+1)).powerset.filter
      (fun d => modulus d ∣ Sift.residual n i) := by
    ext d
    rw [mem_filter,mem_powerset,mem_powerset]
    constructor
    · intro h
      have hs : d ⊆ pool Z (8*n+1) := h.trans (filter_subset ..)
      exact ⟨hs,(prod_dvd_iff hs).mpr fun _ hp => (mem_filter.mp (h hp)).2⟩
    rintro ⟨h,hv⟩ p hp
    exact mem_filter.mpr ⟨h hp,(prod_dvd_iff h).mp hv p hp⟩
  rw [he,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  rw [mu_chi hz (mem_powerset.mp hd),atDiv]
  split <;> simp

def pairSet (n Z : ℕ) := (RedLog.support n Z).filter fun d => 2 ≤ d.card

theorem pair_mem : d ∈ pairSet n Z ↔
    d ⊆ pool Z (8*n+1) ∧ modulus d ≤ 8*n+1 ∧ 2 ≤ d.card := by
  rw [pairSet,mem_filter,support_mem]
  by_cases he : d ⊆ pool Z (8*n+1)
  · have hv := he.trans (pool_sub ..)
    rw [mod_height hv,scale,Real.log_le_log_iff (by exact_mod_cast mod_val hv) (by positivity),
      Nat.cast_le]
    have hn : 2 ≤ d.card → d ≠ ∅ := fun h => nonempty_iff_ne_empty.mp (card_pos.mp (by omega))
    tauto
  tauto


def term (n i : ℕ) (d : Finset ℕ) :=
  (1-(d.card:ℝ))*(atDiv n i (modulus d)-gauss n (modulus d))

theorem delta_eq (hz : 1 < Z) (n i : ℕ) :
    delta n Z i = ∑ d ∈ pairSet n Z, term n i d := by
  rw [delta,marked_mod hz,predicted,marked,← sum_sub_distrib]
  have h₁ : pairSet n Z ⊆ (pool Z (8*n+1)).powerset := fun d hd =>
    mem_powerset.mpr (pair_mem.mp hd).1
  rw [← sum_subset h₁]
  · refine sum_congr rfl fun d hd => ?_
    have hh := (support_mem.mp (mem_filter.mp hd).1).2.2
    rw [neg_gauss (pair_mem.mp hd).1,cut,if_pos hh,term]
    ring
  intro d hd he
  rw [neg_gauss (mem_powerset.mp hd)]
  rcases d.eq_empty_or_nonempty with h|h
  · simp [h,modulus,atDiv,gauss,DivSum.chi,DivSum.valid]
  by_cases hu : height d ≤ scale n
  · have hi : d.card < 2 := lt_of_not_ge fun ht => he (mem_filter.mpr
      ⟨support_mem.mpr ⟨nonempty_iff_ne_empty.mp h,mem_powerset.mp hd,hu⟩,ht⟩)
    have hp := card_pos.mpr h
    simp [show d.card=1 by omega]
  rw [cut,if_neg hu,mul_zero,mul_zero,sub_zero]

def rowTerm (n H m r b : ℕ) := row H m r (fun i => atDiv n i b - gauss n b)

theorem delta_row (hz : 1 < Z) (n H m r : ℕ) :
    row H m r (delta n Z) =
      ∑ d ∈ pairSet n Z, (1-(d.card:ℝ))*rowTerm n H m r (modulus d) := by
  unfold row rowTerm
  simp_rw [delta_eq hz]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [row,mul_sum]
  rfl

end
end PairCut


end A262954
