import BadDouble5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

variable [Fact q.Prime]

lemma card4 (i : ZMod q) :
    ({1+i,1-i,-1+i,-1-i} : Finset (ZMod q)).card≤4 := by
  calc
    _ ≤ ({1-i,-1+i,-1-i} : Finset (ZMod q)).card+1 := Finset.card_insert_le _ _
    _ ≤ ({-1+i,-1-i} : Finset (ZMod q)).card+1+1 := by
      gcongr; exact Finset.card_insert_le _ _
    _ ≤ ({-1-i} : Finset (ZMod q)).card+1+1+1 := by
      gcongr; exact Finset.card_insert_le _ _
    _ = 4 := by simp

lemma choice (hq : q%4=1) (h : f.Produces g v)
    (hn : ¬ ((v.x:ZMod q)=0 ∧ (v.y:ZMod q)=0 ∧ (v.N:ZMod q)=0)) :
    ∃ k : ℕ, ¬bad q (f.addMul g k (-1)) := by
  classical
  by_contra! he
  choose t ht hl using fun k => from_bad hq (he k)
  obtain ⟨i,hi⟩ := imag hq
  have hc : ({1+i,1-i,-1+i,-1-i} : Finset (ZMod q)).card<(Finset.univ : Finset (ZMod q)).card := by
    have := (Fact.out : q.Prime).two_le
    rw [Finset.card_univ,ZMod.card]
    exact lt_of_le_of_lt (card4 i) (by omega)
  obtain ⟨a,_,b,_,hab,ht'⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f:=fun a : ZMod q => t a.val) (fun a _ => roots hi (ht a.val))
  have hn' : ((a.val:ℤ):ZMod q)≠((b.val:ℤ):ZMod q) := by simpa using hab
  have ha := hl a.val
  change t a.val=t b.val at ht'
  rw [ht'] at ha
  obtain ⟨h₁,h₂⟩ := twice hn' ha (hl b.val)
  exact hn (vanishing hq h (ht b.val) h₁ h₂)

end FourSquareRefinement.Avoid
