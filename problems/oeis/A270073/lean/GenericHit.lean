import GenericSix
namespace FourSquareRefinement.Boost

theorem byDivisor {n d h : ℕ} {r s : ℤ} (hp : n%8=7) (hn : (n:ℤ)=6*s^2-r^2)
    (he : (d:ℤ)*h=aux r s) (hb : 0 ≤ 3*r^2-8*r*s+3*s^2)
    (hd : d%8=3) (hs : IsSquare (-6:ZMod (d*h))) : Good n := by
  have ht := oddAux (H:=d*h) hp hn (by push_cast; exact he)
  rw [Nat.mul_mod,hd] at ht
  have hh : h%8=5 := by omega
  obtain ⟨a,b,ha⟩ := coThree hd (by
    simpa only [map_neg,map_ofNat] using hs.map (ZMod.castHom (dvd_mul_right d h) (ZMod d)))
  obtain ⟨x,y,hx⟩ := coSix hh (by
    simpa only [map_neg,map_ofNat] using hs.map (ZMod.castHom (dvd_mul_left h d) (ZMod h)))
  have odd (z : ℤ) (hz : z^2%2=1) : z%2=1 := by
    by_contra! hf
    have he : z=2*(z/2) := by omega
    have hw : z^2=4*(z/2)^2 := by linear_combination (z+2*(z/2))*he
    omega
  have hr := odd r (by omega)
  have h₁ := odd b (by omega)
  have h₂ := odd y (by omega)
  have hy : (b*y)%2=1 := by rw [Int.mul_emod,h₁,h₂]; decide
  rw [← ha,← hx] at he
  obtain ⟨M,L,hM,hL⟩ := pairChoice he hr hy
  exact minus hn hM hL hb

end FourSquareRefinement.Boost
#print axioms FourSquareRefinement.Boost.byDivisor
