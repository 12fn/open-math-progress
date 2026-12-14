import RiverPrefix5
namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

open Finset

theorem length_bound {l : List Bool} (hx : 0≤x) (hy : 0≤y) (hd : ¬IsSquare (x*y))
    (he : score n x y (run (start x y) l))
    (hm : ∀ l' : List Bool, score n x y (run (start x y) l') → l.length≤l'.length) :
    l.length<2*(2*n.sqrt+1)^2 := by
  have ht : (range (l.length+1)).card≤(labels n).card := by
    apply card_le_card_of_injOn (fun i => label (partialRun x y l i))
    · exact fun i _ => prefix_bound hx hy he i
    intro i hi j hj hij
    have hh : partialRun x y l i=partialRun x y l j :=
      label_inj hd (invariant_start x y _) (invariant_start x y _) hij
    exact le_antisymm (minimal_prefix he hm (Nat.le_of_lt_succ (mem_range.mp hi)) hh.symm)
      (minimal_prefix he hm (Nat.le_of_lt_succ (mem_range.mp hj)) hh)
  rw [card_range,count] at ht
  exact ht

theorem finite_iff (hx : 0≤x) (hy : 0≤y) (hd : ¬IsSquare (x*y)) :
    unitTest n x y ↔ ∃ l : List Bool, l.length<2*(2*n.sqrt+1)^2 ∧
      score n x y (run (start x y) l) := by
  classical
  rw [unit_iff]
  refine ⟨?_,fun ⟨l,_,hl⟩ => ⟨l,hl⟩⟩
  rintro ⟨l,hl⟩
  have H : ∃ k, ∃ l : List Bool, l.length=k ∧ score n x y (run (start x y) l) :=
    ⟨_,l,rfl,hl⟩
  obtain ⟨w,hw,h₁⟩ := Nat.find_spec H
  refine ⟨w,length_bound hx hy hd h₁ ?_,h₁⟩
  intro w' h'
  rw [hw]
  exact Nat.find_min' H ⟨w',rfl,h'⟩

end FourSquareRefinement.River
