import SevenConverse
namespace FourSquareRefinement.Seven

lemma sqHit {z : ZMod 7} (h : IsSquare z) : z=0 ∨ Hit z := by
  obtain ⟨a,rfl⟩ := h
  exact (show ∀ a : ZMod 7, a*a=0 ∨ Hit (a*a) by unfold Hit; decide) a

lemma bothResidues {n : ℕ} {x y u v : ℤ} (hs : Squarefree n) (hx : 0<x)
    (hn : (n:ℤ)=2*x^2-y^2) (hj : (n:ℤ)=J u v) :
    IsSquare ((x+2*y:ℤ):ZMod 7) := by
  unfold J at hj
  have h₁ := sqHit (secondSquare hs hx hn hj)
  have h₂ := sqHit (secondSquare (u:= -u) (v:=v) hs hx hn (by rwa [neg_sq]))
  have ht := congrArg (fun t : ℤ => (t:ZMod 7)) (hn.symm.trans hj)
  push_cast at h₁ h₂ ht ⊢
  rw [show (7:ZMod 7)=0 by decide,zero_mul,add_zero] at ht
  have h : ∀ a b c : ZMod 7, 2*a^2-b^2=2*c^2 →
      a+c=0 ∨ Hit (a+c) → a+ -c=0 ∨ Hit (a+ -c) → a+2*b=0 ∨ Hit (a+2*b) := by
    unfold Hit; decide +kernel
  rcases h _ _ _ ht h₁ h₂ with he|he
  · exact ⟨0,by rw [he,zero_mul]⟩
  exact hitSquare he

lemma unitHit {n : ℕ} {x y : ℤ} (hn : (n:ℤ)=2*x^2-y^2)
    (hu : (n:ZMod 7)≠0) : ((x+2*y:ℤ):ZMod 7)≠0 := by
  intro h
  apply hu
  have ht := congrArg (fun t : ℤ => (t:ZMod 7)) hn
  push_cast at ht h
  rw [ht]
  exact (show ∀ a b : ZMod 7, a+2*b=0 → 2*a^2-b^2=0 by decide) _ _ h

lemma classL {n : ℕ} {u v : ℤ} (he : (n:ℤ)=L u v)
    (hu : (n:ZMod 7)≠0) (h : IsSquare (n:ZMod 7)) : False := by
  unfold L at he
  have ht := congrArg (fun t : ℤ => (t:ZMod 7)) he
  push_cast at ht
  have hh := (sqHit h).resolve_left hu
  rw [ht] at hh
  exact (show ∀ a b : ZMod 7, ¬Hit (3*a^2+2*a*b+5*b^2) by unfold Hit; decide) _ _ hh

end FourSquareRefinement.Seven
