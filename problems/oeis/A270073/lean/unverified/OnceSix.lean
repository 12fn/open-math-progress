import TwoClasses
namespace FourSquareRefinement.Boost

def SixTest (r s : ℤ) :=
  ∃ M L : ℤ, M^2+6*L^2=aux r s ∧ 12 ∣ M-(11*r-16*s)

lemma signs {H : ℕ} {r s : ℤ} (he : (H:ℤ)=aux r s) (hr : r%2=1)
    (hs : IsSquare (-6:ZMod H)) {d e : ℕ} (hf : d*e=H) (hd : d%8=3) (hh : e%8=5) :
    SixTest r s := by
  subst H
  obtain ⟨a,b,ha⟩ := coThree hd (by
    simpa only [map_neg,map_ofNat] using hs.map (ZMod.castHom (dvd_mul_right d e) (ZMod d)))
  obtain ⟨x,y,hx⟩ := coSix hh (by
    simpa only [map_neg,map_ofNat] using hs.map (ZMod.castHom (dvd_mul_left e d) (ZMod e)))
  have odd (z : ℤ) (hz : z^2%2=1) : z%2=1 := by
    by_contra! hf
    have h : z=2*(z/2) := by omega
    have hw : z^2=4*(z/2)^2 := by linear_combination (z+2*(z/2))*h
    omega
  rw [Nat.cast_mul,← ha,← hx] at he
  exact pairChoice he hr (by rw [Int.mul_emod,odd b (by omega),odd y (by omega)]; decide)

theorem singleTest {H : ℕ} {r s M L : ℤ} (hh : H%8=7) (hr : r%2=1)
    (he : (H:ℤ)=aux r s) (hs : IsSquare (-6:ZMod H)) (hm : M^2+6*L^2=H) :
    SixTest r s ↔ 12 ∣ M-(11*r-16*s) ∨ 12 ∣ M+(11*r-16*s) ∨
      ∃ d e : ℕ, d*e=H ∧ d%8=3 ∧ e%8=5 := by
  constructor
  · rintro ⟨X,Y,hx,hd⟩
    by_cases h : 12 ∣ M-(11*r-16*s)
    · exact .inl h
    by_cases h' : 12 ∣ M+(11*r-16*s)
    · exact .inr (.inl h')
    exact .inr (.inr (otherClass hm (hx.trans he.symm) hh (by omega) (by omega)))
  rintro (h|h|⟨d,e,hf,hd,h₁⟩)
  · exact ⟨M,L,hm.trans he,h⟩
  · exact ⟨-M,L,by rw [neg_sq,hm,he],by omega⟩
  exact signs he hr hs hf hd h₁

lemma ofSixTest {n : ℕ} {r s : ℤ} (hn : (n:ℤ)=6*s^2-r^2)
    (hb : 0 ≤ 3*r^2-8*r*s+3*s^2) (ht : SixTest r s) : Good n := by
  obtain ⟨M,L,he,hd⟩ := ht
  exact minus hn he hd hb

end FourSquareRefinement.Boost
#print axioms FourSquareRefinement.Boost.singleTest
