import R53
namespace A239428.Grid
open OMA.S_oeis_a239428 A239428.Sift A239428.Ramp
open Finset
open scoped Classical

noncomputable def allLabels (N h : ℕ) (L R : Finset ℕ) (c : Color) :=
  (L ×ˢ R).biUnion (cloud N h R c)

theorem small_cell {A : ℝ} {N : ℕ} {L R : Finset ℕ} {i : Cell}
    (hf : Frame A N L R) (hi : i ∈ L ×ˢ R) : i.1+i.2 ≤ 2*N :=
  (frame_info hf (mem_product.mp hi).1 (mem_product.mp hi).2).1.2

theorem gap {A : ℝ} {N h u v : ℕ} {L R : Finset ℕ} {c : Color}
    (hf : Frame A N L R) (hu : u ∈ allLabels N h L R c)
    (hv : v ∈ allLabels N h L R c) (hlt : u < v) : u+h < v := by
  obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hu
  obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
  obtain ⟨_,x,y,_,_,he,_,_,_,_,hd,_⟩ := label_info (small_cell hf hi) hu
  obtain ⟨_,a,b,_,ha,_,_,_,_,_,_,hp,hn⟩ := label_info (small_cell hf hj) hv
  by_contra! hh
  have hy := deep_gt hd
  apply hn i.2 (mem_product.mp hi).2
  apply mem_ordered.mpr
  exact ⟨hp,by rw [show j.1+i.2+1-a=y-(v-u-1) by omega];exact hd _ (by omega)⟩

theorem packing {A : ℝ} {N h : ℕ} {L R : Finset ℕ} (c : Color) (hf : Frame A N L R)
    (hh : h ≤ N) : (allLabels N h L R c).card * h ≤ 5*N := by
  let U := allLabels N h L R c
  let f := fun z : ℕ × ℕ => z.1+z.2
  have hm : Set.MapsTo f ↑(U ×ˢ range h) ↑(range (5*N)) := by
    intro z hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hu
    have he := (label_info (small_cell hf hi) hu).1
    have ht := mem_range.mp hv
    exact mem_range.mpr (by unfold f;omega)
  have hi : Set.InjOn f ↑(U ×ˢ range h) := by
    intro z hz w hw he
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    obtain ⟨hu',hv'⟩ := mem_product.mp hw
    have := mem_range.mp hv
    have := mem_range.mp hv'
    unfold f at he
    rcases lt_trichotomy z.1 w.1 with h₀|h₀|h₀
    · have := gap hf hu hu' h₀
      omega
    · exact Prod.ext h₀ (by omega)
    · have := gap hf hu' hu h₀
      omega
  have ht := card_le_card_of_injOn _ hm hi
  rw [card_product,card_range,card_range] at ht
  exact ht
end A239428.Grid
