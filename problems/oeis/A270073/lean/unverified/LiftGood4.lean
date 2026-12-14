import LiftBase4
namespace FourSquareRefinement.ModLift
variable {p : ℕ} {x y z w t : ℤ} {r s : ZMod p}

lemma identify {a d : ℤ} (hd : d ∣ a) (h₁ : -d<a) (h₂ : a<d) : a=0 := by
  obtain ⟨b,rfl⟩ := hd
  have : 0 < d := by omega
  rcases lt_trichotomy b 0 with hb|hb|hb
  · nlinarith [show b≤ -1 by omega]
  · simp [hb]
  nlinarith [show 1≤b by omega]

theorem good (ho : p%2=1) (h : Data p r s x y z w t)
    (hn : x^2+y^2+z^2+w^2<2*p) (ht : t^2<p) : Good p := by
  have he : (p:ℤ)=x^2+y^2+z^2+w^2 := by
    have ha := h.front
    exact (sub_eq_zero.mp (identify (dvd_sub (norm_zero h) (dvd_refl _))
      (by nlinarith [sq_nonneg z,sq_nonneg w]) (by omega))).symm
  apply ofInt x y z w t h.sign he
  obtain ⟨h₁,h₂⟩ := bounds h.front he
  have hd : (2*(p:ℤ)) ∣ x*y+2*z*w-t^2 := by
    have hc : IsCoprime (2:ℤ) p := ⟨-((p:ℤ)/2),1,by omega⟩
    have ha := h.parity
    apply hc.mul_dvd _ (diff_zero h)
    rw [show x*y+2*z*w-t^2=2*(z*w)-(t^2-x*y) by ring]
    exact dvd_sub (dvd_mul_right _ _) ha
  exact sub_eq_zero.mp (identify hd (by omega) (by nlinarith [sq_nonneg t]))

end FourSquareRefinement.ModLift
