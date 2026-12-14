
namespace FourSquares13

theorem no_bounded_lines (K N : ℕ) : ∃ p > N, p.Prime ∧ p%8=7 ∧
    ∀ a b c d e f : ℕ, 0 < a → 0 < c → 0 < e → a^2+c^2+e^2 ≤ K →
      (∀ t : ℕ, IsSquare (((a*t+b)+3*(c*t+d)+13*(e*t+f))*(a*t+b)*(c*t+d)*(e*t+f))) →
      ∀ t w : ℕ, p ≠ (a*t+b)^2 + (c*t+d)^2 + (e*t+f)^2 + w^2 := by
  obtain ⟨p,hp,hpr,h7,hlarge⟩ := prime_obstruction K N
  refine ⟨p,hp,hpr,h7,?_⟩
  intro a b c d e f ha hc he hb hs t w hn
  obtain ⟨h1,h2⟩ := affine_rigidity ha hc he hs
  obtain ⟨D,v,hd,hv⟩ := normalize_ray (x:=a*t+b) (y:=c*t+d) (z:=e*t+f) (c:=c) (e:=e)
    ha (by linear_combination h1) (by linear_combination h2)
  rw [hv,add_comm] at hn
  obtain ⟨q,_,hq,_,hdvd,_⟩ := hlarge w D v hn
  have hd0 : D ≠ 0 := by
    intro h
    exact not_three h7 w 0 0 (by simpa [h] using hn)
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdvd
  omega

end FourSquares13
#print axioms FourSquares13.no_bounded_lines
