import RefNorm3
namespace FourSquareRefinement.Blade
variable {D k n : ℕ}

lemma RNorm.denom {d h : ℤ} (he : RNorm d h) :
    ∃ x y m : ℤ, m≠0 ∧ x^2+d*y^2=h*m^2 := by
  obtain ⟨a,b,ha⟩ := he
  refine ⟨a.num*b.den,b.num*a.den,(a.den:ℤ)*b.den,by
    have := a.den_pos; have := b.den_pos; positivity,?_⟩
  have ha' : (a.num:ℚ) = a*a.den := (div_eq_iff (by positivity)).mp a.num_div_den
  have hb' : (b.num:ℚ) = b*b.den := (div_eq_iff (by positivity)).mp b.num_div_den
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [ha',hb']
  linear_combination (a.den:ℚ)^2*(b.den:ℚ)^2*ha

lemma RNorm.roots {d : ℤ} (hn : Squarefree n) (he : RNorm d n) :
    IsSquare ((-d:ℤ):ZMod n) := by
  obtain ⟨x,y,m,hm,h⟩ := RNorm.denom (d:=d) (h:=n) (by simpa using he)
  exact Core.roots hn hm h

lemma RNorm.diagonal (hk : 0<k) (hs : Squarefree (k*D)) (h : RNorm D k) :
    IsSquare ((k:ℕ):ZMod (k*D)) := by
  have h₁ : RNorm (-(k:ℚ)) (-(k:ℚ)) := ⟨0,1,by ring⟩
  have h₂ := h₁.mul (h.swap (by positivity))
  rw [neg_mul_neg] at h₂
  simpa using RNorm.roots (d:=-(k:ℤ)) hs (by simpa using h₂)

lemma RNorm.takeCoeff {a c n k : ℤ} (hn : n≠0) (h : RNorm D n)
    (he : a*n=c^2+(D:ℤ)*k^2) : RNorm D a := by
  have ht := RNorm.ofInt he
  push_cast at ht
  rw [mul_comm] at ht
  exact (h.cancel (by exact_mod_cast hn)).mp ht

end FourSquareRefinement.Blade
