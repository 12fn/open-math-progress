import D22
namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


def fat (A : Finset ℕ) (k q : ℕ) :=
  (range q).filter fun r => A.card ≤ 2*k*q*(bucket A q r).card

def waste (A : Finset ℕ) (k q : ℕ) := A.filter (fun x => x%q ∉ fat A k q)

theorem waste_bound (A : Finset ℕ) (k : ℕ) {q : ℕ} (hq : 0 < q) :
    2*k*(waste A k q).card ≤ A.card := by
  have step (r : ℕ) (hr : r ∈ range q) :
      2*k*q*(bucket (waste A k q) q r).card ≤ A.card := by
    by_cases h : r ∈ fat A k q
    · have hz : bucket (waste A k q) q r = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨ha,he⟩ := mem_filter.mp hx
        exact (mem_filter.mp ha).2 (by rwa [he])
      simp [hz]
    have hh : ¬ A.card ≤ 2*k*q*(bucket A q r).card := fun hu => h (mem_filter.mpr ⟨hr,hu⟩)
    exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _
      (show waste A k q ⊆ A from filter_subset ..)))).trans (le_of_not_ge hh)
  have ht := sum_le_sum step
  rw [← mul_sum,buckets_total _ hq,sum_const,smul_eq_mul,card_range] at ht
  apply le_of_mul_le_mul_left _ hq
  linarith only [ht]

def core (A : Finset ℕ) (T : Finset ℕ) := A \ T.biUnion (waste A T.card)

theorem core_mass {A T : Finset ℕ} (hk : 0 < T.card) (ht : ∀ q ∈ T, 0 < q) :
    A.card ≤ 2*(core A T).card := by
  have hs := sum_le_sum fun q hq => waste_bound A T.card (ht q hq)
  rw [← mul_sum,sum_const,smul_eq_mul] at hs
  have hh : 2*(∑ q ∈ T, (waste A T.card q).card) ≤ A.card := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [hs]
  have hu := card_biUnion_le (s := T) (t := waste A T.card)
  have hv := card_sdiff_add_card_eq_card (show T.biUnion (waste A T.card) ⊆ A by
    intro x hx
    obtain ⟨q,hq,he⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp he).1)
  unfold core
  omega

end A239428.Classes
