import RiverForward5
namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

def small (s : State) := 2*|s.B|≤ -s.A ∧ 2*|s.B|≤ s.C

lemma small_of_min (h : ¬IsSquare (x*y)) (s : winners n x y)
    (hl : ∀ u : winners n x y, |s.val.B|≤|u.val.B|) : small s.val := by
  have h₁ (i : Bool) (hi : mixed (prior s.val i)) :
      |s.val.B|≤|(prior s.val i).B| :=
    hl ⟨_,hi,(prior_disc _ _).trans s.property.2.1,s.property.2.2.prior_ok i⟩
  have h₂ (i : Bool) (hi : mixed (step s.val i)) :
      |s.val.B|≤|(step s.val i).B| :=
    hl ⟨_,hi,(invariant _ _).trans s.property.2.1,forward h s i hi⟩
  obtain ⟨ha,hc⟩ := s.property.1
  have hp := h₁ true
  have hq := h₁ false
  have hr := h₂ true
  have ht := h₂ false
  simp only [prior,step,nextVal,mixed,small,if_true,Bool.false_eq_true,if_false,abs_eq_max_neg]
    at hp hq hr ht ⊢
  omega

lemma small_exists (h : ¬IsSquare (x*y)) (hs : HasStart n x y) :
    ∃ s : State, mixed s ∧ disc s=x*y ∧ small s ∧ success n x y s := by
  classical
  obtain ⟨s,hs⟩ := hs
  let u : winners n x y := ⟨s,hs⟩
  have he : ∃ k : ℕ, ∃ v : winners n x y, v.val.B.natAbs=k := ⟨_,u,rfl⟩
  obtain ⟨v,hv⟩ := Nat.find_spec he
  refine ⟨v.val,v.property.1,v.property.2.1,small_of_min h v ?_,v.property.2.2⟩
  intro w
  have hk := Nat.find_min' he (m:=w.val.B.natAbs) ⟨w,rfl⟩
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs,hv]
  omega

end FourSquareRefinement.River
