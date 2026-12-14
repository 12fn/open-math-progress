import RiverStart5
namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

variable {s t : State}

def back (s : State) := decide (s.A-2*s.B+s.C<0)

lemma previous (hs : mixed s) (hh : ¬IsSquare (disc s)) :
    mixed (prior s (back s)) := by
  have h : s.A-2*s.B+s.C≠0 := by
    intro he
    apply hh
    exact ⟨s.B-s.A,by rw [disc];linear_combination -s.A*he⟩
  unfold mixed at *
  simp [back,prior]
  split <;> simp <;> omega

lemma step_inj (s : State) {i j : Bool}
    (hi : mixed (step s i)) (hj : mixed (step s j)) : i=j := by
  cases i <;> cases j <;> first | rfl | simp [mixed,step] at hi hj; omega

lemma prev_inj (hs : mixed s) (ht : mixed t)
    (he : prior s (back s)=prior t (back t)) : s=t := by
  have hi : mixed (step (prior s (back s)) (back s)) := by rwa [restore]
  have hj : mixed (step (prior s (back s)) (back t)) := by rwa [he,restore]
  calc
    s = step (prior s (back s)) (back s) := (restore _ _).symm
    _ = step (prior s (back s)) (back t) := congrArg _ (step_inj _ hi hj)
    _ = t := by rw [he,restore]

def winners (n : ℕ) (x y : ℤ) :=
  {s : State // mixed s ∧ disc s=x*y ∧ success n x y s}

def prev (h : ¬IsSquare (x*y)) (s : winners n x y) : winners n x y :=
  ⟨prior s.val (back s.val),previous s.property.1 (by rwa [s.property.2.1]),
    (prior_disc _ _).trans s.property.2.1,s.property.2.2.prior_ok _⟩

end FourSquareRefinement.River
