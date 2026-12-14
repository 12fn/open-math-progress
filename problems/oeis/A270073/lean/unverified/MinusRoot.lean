import MinusBoost
namespace FourSquareRefinement.Boost

lemma sixNorm {H : ℕ} (hh : H%8=7) (h : IsSquare (-6:ZMod H)) :
    ∃ M L : ℤ, M^2+6*L^2=H := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ := reducedOfRoot (D:=6)
    (by omega : 0<H) (by decide) (by simpa)
  have ha' : a ≤ 2 := by nlinarith
  have hb' : b ≤ 1 := by omega
  have cases : (a=1 ∧ b=0 ∧ c=6) ∨ (a=2 ∧ b=0 ∧ c=3) := by
    interval_cases a <;> interval_cases b <;> norm_num at hd <;> omega
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨u,v,by rw [he]; ring⟩
  have hmod := congrArg (fun z : ℤ => (z:ZMod 8)) he
  push_cast at hmod
  rw [← ZMod.natCast_mod H 8,hh] at hmod
  have hn : ∀ i j : ZMod 8, (↑(7:ℕ):ZMod 8) ≠ 2*i^2+2*0*i*j+3*j^2 := by decide +kernel
  exact (hn u v hmod).elim

lemma oddAux {n H : ℕ} {r s : ℤ} (hp : n%8=7) (hn : (n:ℤ)=6*s^2-r^2)
    (he : (H:ℤ)=aux r s) : H%8=7 := by
  have hn' := congrArg (fun t : ℤ => (t:ZMod 8)) hn
  unfold aux at he
  have he' := congrArg (fun t : ℤ => (t:ZMod 8)) he
  push_cast at hn' he'
  rw [← ZMod.natCast_mod n 8,hp] at hn'
  have ht : ∀ a b : ZMod 8, (↑(7:ℕ):ZMod 8) = 6*b^2-a^2 →
      16*b^2+32*a*b-17*a^2 = ↑(7:ℕ) := by decide +kernel
  have hh := he'.trans (ht _ _ hn')
  simpa [Nat.ModEq] using (ZMod.natCast_eq_natCast_iff H 7 8).mp hh

end FourSquareRefinement.Boost
