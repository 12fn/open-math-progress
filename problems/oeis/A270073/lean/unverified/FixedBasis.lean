import FullBasis
namespace FourSquareRefinement.Spin

structure Fixed (f : Spin) (p q : Point) : Prop where
  full : Full f (p.N*q.N-(p.dot q)^2) p q
  det : 4*(p.N*q.N-(p.dot q)^2)=f.K ∨ p.N*q.N-(p.dot q)^2=f.K
  pos : 0 < p.N
  order : p.N ≤ q.N
  middle : 2*|p.dot q| ≤ p.N
  bound : 3*p.N^2 ≤ 4*(p.N*q.N-(p.dot q)^2)

lemma fixedGauss {f : Spin} {D : ℤ} (hK : 0<f.K)
    (he : 4*D=f.K ∨ D=f.K) (p q : Point) (h : Full f D p q) : ∃ x y, Fixed f x y := by
  have ha := basisPos (h.atPoint h.1) (by omega)
  obtain ⟨k,hk,hk'⟩ := center p.N (p.dot q) ha
  let r := q.comb p 1 (-k)
  have hs : Full f D r p := h.switch k
  rcases lt_or_ge r.N p.N with hlt|hle
  · exact fixedGauss hK he r p hs
  have hb : p.dot r = p.dot q - p.N*k := by
    simp only [r,Point.dot,Point.comb,Point.N]; ring
  rw [← hb] at hk hk'
  have hd := hs.exchange.2.2.1
  refine ⟨p,r,by rw [hd]; exact hs.exchange,by rw [hd]; exact he,ha,hle,?_,?_⟩
  · rcases le_total 0 (p.dot r) with h|h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk')]
termination_by p.N.toNat
decreasing_by
  change r.N.toNat < p.N.toNat
  omega

lemma fixedExists {f : Spin} (hK : 0<f.K) : ∃ p q, Fixed f p q := by
  obtain ⟨p,q,D,he,h⟩ := fullExists f
  exact fixedGauss hK he p q h

end FourSquareRefinement.Spin
