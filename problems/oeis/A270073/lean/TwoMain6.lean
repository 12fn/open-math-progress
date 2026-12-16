import TwoBuild6
namespace FourSquareRefinement.TwoPivot
open Spin Sector River
variable {n : ℕ} {x y a b c d m z w u v : ℤ} {f g : Spin}
open PivotMin
variable {s : State}


def firstTwo (n : ℕ) (x y : ℤ) :=
  unitTest n x y ∨ ∃ f z w, Data n x y f z w

def four (x y : ℤ) (s : State) := s=start x y ∨ seed x y s

theorem paths : firstTwo n x y ↔ ∃ s, four x y s ∧ success n x y s := by
  constructor
  · rintro (hu|⟨f,z,w,h⟩)
    · exact ⟨_,.inl rfl,unit_iff.mp hu⟩
    obtain ⟨s,hs,he⟩ := h.path
    exact ⟨_,.inr hs,he⟩
  rintro ⟨s,rfl|hs,he⟩
  · exact .inl (unit_iff.mpr he)
  exact .inr (hs.build he)

lemma four.discriminant (h : four x y s) : disc s=x*y := by
  rcases h with rfl|hs
  · simp [River.disc,start]
  exact hs.discriminant

theorem firstTwo.good (hx : 0≤x*y) (h : firstTwo n x y) : Good n := by
  obtain ⟨s,hs,l,he⟩ := paths.mp h
  exact he.good hx ((invariant_run _ _).trans hs.discriminant)

theorem finite (hx : 0≤x) (hy : x≤y) (hd : ¬IsSquare (x*y)) :
    firstTwo n x y ↔ ∃ (s : State) (l : List Bool), four x y s ∧ l.length<2*(2*n.sqrt+1)^2 ∧
      score n x y (run s l) := by
  rw [paths]
  refine ⟨?_,fun ⟨s,l,h,_,he⟩ => ⟨s,h,l,he⟩⟩
  rintro ⟨s,h,he⟩
  have ho : ordered s := by
    rcases h with rfl|hs
    · simp only [ordered,start]; omega
    exact hs.ord hx hy
  obtain ⟨l,hl,hs⟩ := (Traverse.finite_iff ho h.discriminant hd).mp he
  exact ⟨_,_,h,hl,hs⟩

end FourSquareRefinement.TwoPivot
