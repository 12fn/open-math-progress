import SevenReverse
namespace FourSquareRefinement.Seven

theorem classes {n : ℕ} {x y : ℤ} (hs : Squarefree n) (hx : 0<x)
    (hn : (n:ℤ)=2*x^2-y^2) (hr : IsSquare (-14:ZMod n))
    (hu : (n:ZMod 7)≠0) (h : IsSquare (n:ZMod 7)) :
    ((∃ u v : ℤ, (n:ℤ)=J u v) ↔ Hit ((x+2*y:ℤ):ZMod 7)) ∧
    ((∃ u v : ℤ, (n:ℤ)=I u v) ↔ ¬Hit ((x+2*y:ℤ):ZMod 7)) := by
  have hj : (∃ u v : ℤ, (n:ℤ)=J u v) → Hit ((x+2*y:ℤ):ZMod 7) := by
    rintro ⟨u,v,he⟩
    exact (sqHit (bothResidues hs hx hn he)).resolve_left (unitHit hn hu)
  have hi : (∃ u v : ℤ, (n:ℤ)=I u v) → ¬Hit ((x+2*y:ℤ):ZMod 7) := by
    rintro ⟨u,v,he⟩
    exact principalExcludes (u:=u) (v:=v) hs hx hn he
  have hc : (∃ u v : ℤ, (n:ℤ)=I u v) ∨ (∃ u v : ℤ, (n:ℤ)=J u v) := by
    obtain ⟨u,v,he|he|he⟩ := represents (Nat.pos_of_ne_zero hs.ne_zero) hr
    · exact .inl ⟨u,v,he⟩
    · exact .inr ⟨u,v,he⟩
    exact (classL he hu h).elim
  exact ⟨⟨hj,fun hh => hc.resolve_left (fun e => hi e hh)⟩,
    hi,fun hh => hc.resolve_right (fun e => hh (hj e))⟩

end FourSquareRefinement.Seven
#print axioms FourSquareRefinement.Seven.classes
