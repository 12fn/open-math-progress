import Eleven
namespace FourSquareRefinement.Boost

lemma coThree {H : ℕ} (hh : H%8=3) (h : IsSquare (-6:ZMod H)) :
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
  have hn : ∀ i j : ZMod 8, (↑(3:ℕ):ZMod 8) ≠ 1*i^2+2*0*i*j+6*j^2 := by decide +kernel
  exact (hn u v hmod).elim


lemma pairChoice {r s a b x y : ℤ} (he : (2*a^2+3*b^2)*(2*x^2+3*y^2)=aux r s)
    (hr : r%2=1) (hy : (b*y)%2=1) :
    ∃ M L : ℤ, M^2+6*L^2=aux r s ∧ 12 ∣ M-(11*r-16*s) := by
  have hd : 3 ∣ (11*r-16*s-2*(a*x))*(11*r-16*s+2*(a*x)) := by
    unfold aux at he
    refine ⟨46*r^2-128*r*s+80*s^2+2*a^2*y^2+2*b^2*x^2+3*b^2*y^2,?_⟩
    linear_combination -he
  rcases (show Prime (3:ℤ) from Nat.prime_iff_prime_int.mp
    (by decide : Nat.Prime 3)).dvd_or_dvd hd with h|h
  · by_cases h' : 12 ∣ 2*(a*x)+3*(b*y)-(11*r-16*s)
    · exact ⟨2*(a*x)+3*(b*y),a*y-b*x,by linear_combination he,h'⟩
    exact ⟨2*(a*x)-3*(b*y),a*y+b*x,by linear_combination he,by omega⟩
  · by_cases h' : 12 ∣ -2*(a*x)+3*(b*y)-(11*r-16*s)
    · exact ⟨-2*(a*x)+3*(b*y),a*y+b*x,by linear_combination he,h'⟩
    exact ⟨-2*(a*x)-3*(b*y),a*y-b*x,by linear_combination he,by omega⟩

end FourSquareRefinement.Boost
