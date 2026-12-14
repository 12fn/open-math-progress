import MinusTest
namespace FourSquareRefinement.Boost

lemma coSix {H : ℕ} (hh : H%8=5) (h : IsSquare (-6:ZMod H)) :
    ∃ M L : ℤ, 2*M^2+3*L^2=H := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ := reducedOfRoot (D:=6)
    (by omega : 0<H) (by decide) (by simpa)
  have ha' : a ≤ 2 := by nlinarith
  have hb' : b ≤ 1 := by omega
  have cases : (a=1 ∧ b=0 ∧ c=6) ∨ (a=2 ∧ b=0 ∧ c=3) := by
    interval_cases a <;> interval_cases b <;> norm_num at hd <;> omega
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  case inr => exact ⟨u,v,by rw [he]; ring⟩
  have hmod := congrArg (fun z : ℤ => (z:ZMod 8)) he
  push_cast at hmod
  rw [← ZMod.natCast_mod H 8,hh] at hmod
  have hn : ∀ i j : ZMod 8, (↑(5:ℕ):ZMod 8) ≠ 1*i^2+2*0*i*j+6*j^2 := by decide +kernel
  exact (hn u v hmod).elim

end FourSquareRefinement.Boost
