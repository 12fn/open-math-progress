import JumpCoeff6
namespace FourSquareRefinement.Nearest
open River
variable {n : ℕ} {x y a b c D j L R u : ℤ} {s t : State}

variable {M : ℤ}

def bounded (M : ℤ) (l : List ℤ) := ∀ j ∈ l, |j|≤M

lemma reduce (hp : 0<D) (hd : ¬IsSquare D) (s : State) (hs : disc s=D)
    (ha : 0<s.A) (hm : cap s M) :
    ∃ (t : State) (l : List ℤ), mixed t ∧ disc t=D ∧
      2*|t.B|≤ t.C ∧ t.C≤M ∧ replay t l=s ∧
      limit D s.A l ∧ bounded M l := by
  obtain ⟨j,hj⟩ := choose ha
  have hj' := (coeff ha hj).trans hm.2
  have hh := (drop_disc s j).trans hs
  have ht := (nonzero (s:=drop s j) (by rwa [hh])).1
  rcases lt_or_gt_of_ne ht with h|h
  · exact ⟨drop s j,[j],⟨h,ha⟩,hh,hj,(le_abs_self _).trans hm.1,
      restore _ _,by intro i hi;simp at hi,by simpa [bounded] using hj'⟩
  obtain ⟨h₁,h₂⟩ := decrease hp hs ha hj h
  obtain ⟨t,l,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := reduce hp hd (drop s j) hh h (cap_push hm ha hj h h₁)
  refine ⟨t,l++[j],h₃,h₄,h₅,h₆,undo h₇,limit_push ha h h₁ h₂ h₈ _,?_⟩
  intro k hk
  simp only [List.mem_append,List.mem_singleton] at hk
  rcases hk with hk|rfl
  · exact h₉ k hk
  exact hj'
termination_by s.A.toNat
decreasing_by omega

end FourSquareRefinement.Nearest
