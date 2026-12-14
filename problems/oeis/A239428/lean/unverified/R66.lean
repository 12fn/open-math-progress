import Bundle2
namespace A239428.Fall
open OMA.S_oeis_a239428 A239428.Ramp
open Finset
open scoped Classical

def reach (n x u : ℕ) : Prop := x ≤ u ∧ ∀ z, x ≤ z → z < u → z ∈ ordered n

theorem unique_reach {n x y u : ℕ} (hx : x ∈ lost n) (hy : y ∈ lost n)
    (ha : reach n x u) (hb : reach n y u) : x = y := by
  have aux (x y : ℕ) (hy : y ∈ lost n) (ha : reach n x u) (hb : reach n y u)
      (h : x < y) : False := by
    obtain ⟨hl,_,_,he⟩ := mem_lost.mp hy
    have ht := (mem_ordered.mp (ha.2 (y-1) (by omega) (by have := hb.1;omega))).2
    exact he (by rwa [show n-(y-1)=n-y+1 by omega] at ht)
  exact le_antisymm (le_of_not_gt (aux y x hx hb ha)) (le_of_not_gt (aux x y hy ha hb))

noncomputable def long (n d : ℕ) :=
  (lost n).filter fun x => reach n x (x+d+1)

noncomputable def matched (n d : ℕ) :=
  (lost n).filter fun x => ∃ u ∈ gained n, u ≤ x+d ∧ reach n x u

theorem long_bound (n d : ℕ) :
    (long n d).card * (d+1) ≤ (ordered n).card := by
  let F := fun z : ℕ × ℕ => z.1+z.2
  have h (z) (hz : z ∈ long n d ×ˢ range (d+1)) :
      z.1 ∈ lost n ∧ F z ∈ ordered n ∧ reach n z.1 (F z) := by
    obtain ⟨hx,hi⟩ := mem_product.mp hz
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    have hl := mem_range.mp hi
    unfold F
    exact ⟨hx,ht.2 _ (by omega) (by omega),by omega,fun i a b => ht.2 i a (by omega)⟩
  have hm : Set.MapsTo F ↑(long n d ×ˢ range (d+1)) ↑(ordered n) := fun z hz => (h z hz).2.1
  have hi : Set.InjOn F ↑(long n d ×ˢ range (d+1)) := by
    intro z hz w hw he
    obtain ⟨hz,_,ha⟩ := h z hz
    obtain ⟨hw,_,hb⟩ := h w hw
    rw [he] at ha
    have hh := unique_reach hz hw ha hb
    exact Prod.ext hh (by unfold F at he;omega)
  have ht := card_le_card_of_injOn _ hm hi
  rwa [card_product,card_range] at ht

theorem matched_bound (n d : ℕ) :
    (matched n d).card ≤ (gained n).card := by
  have h (x) (hx : x ∈ matched n d) : ∃ u ∈ gained n, u ≤ x+d ∧ reach n x u :=
    (mem_filter.mp hx).2
  choose! f hf he using h
  apply card_le_card_of_injOn f (fun x hx => hf x hx)
  intro x hx y hy h
  have ha := (he x hx).2
  rw [h] at ha
  exact unique_reach (mem_filter.mp hx).1 (mem_filter.mp hy).1 ha (he y hy).2
end A239428.Fall
