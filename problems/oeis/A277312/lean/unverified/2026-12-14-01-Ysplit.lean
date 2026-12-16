import Xcluster
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def smoothPart (M : ℕ) (S : Finset ℕ) :=
  (Icc 1 M).filter fun d => d.primeFactors ⊆ S

lemma smoothPart_spec {d M : ℕ} {S : Finset ℕ} :
    d ∈ smoothPart M S ↔ (1 ≤ d ∧ d ≤ M) ∧ d.primeFactors ⊆ S := by
  simp only [smoothPart,mem_filter,mem_Icc]

lemma smoothPart_one {M : ℕ} (hm : 1 ≤ M) : smoothPart M ∅ = {1} := by
  ext d
  rw [smoothPart_spec,mem_singleton]
  constructor
  · rintro ⟨⟨h,_⟩,hs⟩
    by_contra hn
    obtain ⟨q,hq⟩ := Nat.nonempty_primeFactors.mpr (show 1 < d by omega)
    exact notMem_empty _ (hs hq)
  rintro rfl
  simp [hm]

lemma smoothPart_split {M r : ℕ} {S : Finset ℕ} (hr : r.Prime) (hs : r ∉ S) :
    smoothPart M (insert r S) = smoothPart M S ∪
      (((smoothPart M (insert r S)).filter (fun d => r*d ≤ M)).image (r*·)) ∧
      Disjoint (smoothPart M S)
        (((smoothPart M (insert r S)).filter (fun d => r*d ≤ M)).image (r*·)) := by
  have aux (d : ℕ) (hd : 0 < d) :
      (r*d).primeFactors = insert r d.primeFactors := by
    rw [Nat.primeFactors_mul hr.ne_zero hd.ne',hr.primeFactors,singleton_union]
  constructor
  · ext d
    rw [mem_union]
    constructor
    · intro hd
      obtain ⟨⟨hd0,hdm⟩,h⟩ := smoothPart_spec.mp hd
      by_cases hv : r ∣ d
      · obtain ⟨a,rfl⟩ := hv
        have ha := Nat.pos_of_dvd_of_pos (dvd_mul_left a r) hd0
        rw [aux a ha] at h
        refine Or.inr (mem_image.mpr ⟨a,mem_filter.mpr ⟨smoothPart_spec.mpr ⟨⟨ha,
          (Nat.le_mul_of_pos_left _ hr.pos).trans hdm⟩,?_⟩,hdm⟩,rfl⟩)
        exact fun q hq => h (mem_insert_of_mem hq)
      · refine Or.inl (smoothPart_spec.mpr ⟨⟨hd0,hdm⟩,fun q hq =>
          (mem_insert.mp (h hq)).resolve_left ?_⟩)
        rintro rfl
        exact hv (Nat.dvd_of_mem_primeFactors hq)
    · rintro (h|h)
      · obtain ⟨h,ha⟩ := smoothPart_spec.mp h
        exact smoothPart_spec.mpr ⟨h,ha.trans (subset_insert ..)⟩
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨ha,hm⟩ := mem_filter.mp ha
      obtain ⟨⟨ha0,_⟩,ht⟩ := smoothPart_spec.mp ha
      refine smoothPart_spec.mpr ⟨⟨Nat.mul_pos hr.pos ha0,hm⟩,?_⟩
      rw [aux a ha0]
      exact insert_subset (mem_insert_self ..) ht
  · rw [disjoint_left]
    intro d hd h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨_,hsub⟩ := smoothPart_spec.mp hd
    rw [aux a (smoothPart_spec.mp (mem_filter.mp ha).1).1.1] at hsub
    exact hs (hsub (mem_insert_self ..))
#print axioms smoothPart_split
end OMA.A277312
