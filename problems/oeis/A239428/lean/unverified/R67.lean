import R66
namespace A239428.Fall
open OMA.S_oeis_a239428 A239428.Ramp
open Finset
open scoped Classical

noncomputable def pushed (n d : ℕ) :=
  (range d).biUnion fun i => (ends (n+i)).image (·-i)

theorem alternatives {n d x : ℕ} (hx : x ∈ lost n) :
    x ∈ long n d ∪ matched n d ∪ pushed n d := by
  by_cases h : reach n x (x+d+1)
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
  unfold reach at h
  push Not at h
  obtain ⟨z,h₁,h₂,h₃⟩ := h (by omega)
  have ht : ∃ u, x ≤ u ∧ u ∉ ordered n := ⟨z,h₁,h₃⟩
  let u := Nat.find ht
  obtain ⟨hu,hv⟩ := Nat.find_spec ht
  have hl : u ≤ z := Nat.find_min' ht ⟨h₁,h₃⟩
  change x ≤ u at hu
  change u ∉ ordered n at hv
  have hr : reach n x u := by
    refine ⟨hu,?_⟩
    intro i hi hi'
    exact by_contra fun h => Nat.find_min ht hi' ⟨hi,h⟩
  have he : x < u := lt_of_le_of_ne hu (fun h => hv (h ▸ (mem_sdiff.mp hx).1))
  obtain ⟨ha,hb⟩ := mem_ordered.mp (hr.2 (u-1) (by omega) (by omega))
  have hp := pos_of_good hb
  by_cases h : (intervalCount u).Prime
  · have hg : u ∈ gained n := mem_sdiff.mpr ⟨mem_ordered.mpr ⟨h,
      by rwa [show n+1-u=n-(u-1) by omega]⟩,hv⟩
    exact mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨hx,u,hg,by omega,hr⟩))
  apply mem_union_right
  let i := u-1-x
  apply mem_biUnion.mpr
  refine ⟨i,mem_range.mpr (by unfold i;omega),mem_image.mpr ⟨u-1,?_,by unfold i;omega⟩⟩
  have hh : endsAt (u-1) := ⟨ha,by rwa [Nat.sub_add_cancel (by omega)]⟩
  have hy : endsAt (n+i-(u-1)) := by
    rw [show n+i-(u-1)=n-x by unfold i;omega]
    exact (mem_lost.mp hx).2.2
  exact mem_filter.mpr ⟨mem_ordered.mpr ⟨ha,hy.1⟩,hh,hy⟩

theorem fall (n d : ℕ) :
    (ordered n).card ≤ (ordered (n+1)).card + (long n d).card +
      ∑ i ∈ range d, (ends (n+i)).card := by
  have ht := card_le_card (show lost n ⊆ long n d ∪ matched n d ∪ pushed n d from
    fun _ h => alternatives h)
  have hu := ht.trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have hv : (pushed n d).card ≤ ∑ i ∈ range d, (ends (n+i)).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have := matched_bound n d
  have := balance n
  omega
end A239428.Fall
