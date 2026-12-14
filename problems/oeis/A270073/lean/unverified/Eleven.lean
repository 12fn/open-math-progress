import CoSix
namespace FourSquareRefinement.Boost

lemma pick {r s x y : ℤ} (he : 11*(2*x^2+3*y^2)=aux r s)
    (hr : r%2=1) (hy : y%2=1) :
    ∃ M L : ℤ, M^2+6*L^2=aux r s ∧ 12 ∣ M-(11*r-16*s) := by
  have hd : 3 ∣ (11*r-16*s-4*x)*(11*r-16*s+4*x) := by
    unfold aux at he
    refine ⟨46*r^2-128*r*s+80*s^2+2*x^2+11*y^2,?_⟩
    linear_combination -he
  rcases (show Prime (3:ℤ) from Nat.prime_iff_prime_int.mp
    (by decide : Nat.Prime 3)).dvd_or_dvd hd with h|h
  · by_cases h' : 12 ∣ 4*x+3*y-(11*r-16*s)
    · exact ⟨4*x+3*y,x-2*y,by linear_combination he,h'⟩
    exact ⟨4*x-3*y,x+2*y,by linear_combination he,by omega⟩
  · by_cases h' : 12 ∣ -4*x+3*y-(11*r-16*s)
    · exact ⟨-4*x+3*y,-x-2*y,by linear_combination he,h'⟩
    exact ⟨-4*x-3*y,-x+2*y,by linear_combination he,by omega⟩

theorem eleven {n h : ℕ} {r s : ℤ} (hp : n%8=7) (hn : (n:ℤ)=6*s^2-r^2)
    (he : 11*(h:ℤ)=aux r s) (hb : 0 ≤ 3*r^2-8*r*s+3*s^2)
    (hs : IsSquare (-6:ZMod h)) : Good n := by
  have ht := oddAux (H:=11*h) hp hn (by push_cast; exact he)
  obtain ⟨x,y,hxy⟩ := coSix (by omega : h%8=5) hs
  have hr : r%2=1 := by
    by_contra! hf
    have hz : r=2*(r/2) := by omega
    have hw : r^2=4*(r/2)^2 := by linear_combination (r+2*(r/2))*hz
    omega
  have hy : y%2=1 := by
    by_contra! hf
    have hz : y=2*(y/2) := by omega
    have hw : y^2=4*(y/2)^2 := by linear_combination (y+2*(y/2))*hz
    omega
  rw [← hxy] at he
  obtain ⟨M,L,hM,hL⟩ := pick he hr hy
  exact minus hn hM hL hb

end FourSquareRefinement.Boost
#print axioms FourSquareRefinement.Boost.eleven
