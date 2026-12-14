import Pack
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def outside (b n M R : ℕ) := (events b n).filter fun i => R*Nat.gcd (g i) M < g i

theorem shared_factor {b n M A R e : ℕ} {S : Finset ℕ}
    (he : 0 < e) (hm : M ≠ 0) (ha : M^(e+1) ≤ A^(4*e+2))
    (hi : S ⊆ events b n)
    (hs : ∀ i ∈ S, g i ≤ R*Nat.gcd (g i) M)
    (hu : ∀ i ∈ S, R*(A*T b n) < g i) : S.card ≤ 2*e := by
  by_contra! hn
  obtain ⟨F,hf,hcard⟩ := exists_subset_cardinality_eq (show 2*e+1 ≤ S.card from hn)
  let f := fun i => Nat.gcd (g i) M
  have h1 (i) (hh : i ∈ F) : f i ∣ M := Nat.gcd_dvd_right _ _
  have h2 (i) (hh : i ∈ F) : A*T b n+1 ≤ f i :=
    Nat.lt_of_mul_lt_mul_left ((hu i (hf hh)).trans_le (hs i (hf hh)))
  have h3 (i) (hh : i ∈ F) (j) (hj : j ∈ F) (hne : i ≠ j) :
      Nat.gcd (f i) (f j) ≤ T b n := by
    have := (mem_events.mp (hi (hf hh))).1
    have := (mem_events.mp (hi (hf hj))).1
    have hd := (Nat.gcd_dvd_left (f i) (f j)).trans (Nat.gcd_dvd_left (g i) M)
    have hd' := (Nat.gcd_dvd_right (f i) (f j)).trans (Nat.gcd_dvd_left (g j) M)
    unfold T
    rcases lt_or_gt_of_ne hne with h|h
    · have := spacing_dvd hd hd' h; omega
    · have := spacing_dvd hd' hd h; omega
  have hv := (pack_common he hm hcard h1 h2 h3).trans
    (Nat.mul_le_mul_right ((T b n)^(4*e+2)) ha)
  rw [← mul_pow] at hv
  exact not_lt_of_ge hv (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))

theorem kept_cap {b n U : ℕ} {E : Finset ℕ} (ht : b < n)
    (hu : ∀ i ∈ events b n, i ∉ E → g i ≤ U) : kept E b n ≤ K b n * U := by
  have he : kept E b n = ∑ i ∈ events b n, if i ∉ E then g i else 0 := by
    simp only [kept,events,sum_filter,ite_and]
  have hm (i) (hi : i ∈ events b n) : (if i ∉ E then g i else 0) ≤ U := by
    split
    · exact hu i hi (by assumption)
    · omega
  rw [he]
  have := sum_le_sum hm
  rwa [sum_const,smul_eq_mul,card_events ht] at this

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem packed_bound {M A R e : ℕ} (hc : ¬(X n).Prime)
    (he : 0 < e) (hm : M ≠ 0) (ha : M^(e+1) ≤ A^(4*e+2)) :
    X b ≤ 2^((outside b n M R).card+2*e) *
      (10+22*B b+12*(K b n * (R*(A*T b n)))) := by
  let E := outside b n M R
  let S := (events b n).filter (fun i => i ∉ E ∧ R*(A*T b n) < g i)
  have hs : S.card ≤ 2*e := by
    apply shared_factor he hm ha (filter_subset _ _) _ (fun i hi => (mem_filter.mp hi).2.2)
    intro i hi
    obtain ⟨hi,hne,_⟩ := mem_filter.mp hi
    by_contra! hl
    exact hne (mem_filter.mpr ⟨hi,hl⟩)
  have hk : kept (E ∪ S) b n ≤ K b n*(R*(A*T b n)) := by
    apply kept_cap h.lt
    intro i hi hh
    by_contra! hl
    exact hh (mem_union_right _ (mem_filter.mpr
      ⟨hi,(fun he => hh (mem_union_left _ he)),hl⟩))
  apply (h.kept_necessary hc (E ∪ S)).trans
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
    ((card_union_le E S).trans (Nat.add_le_add_left hs _)))
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _)

end Cycle
end ZeroSpacing

