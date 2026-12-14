namespace FourSquares13

lemma descent_gap :
    IsSquare ((9+3*7+13*7)*9*7*7 : ℕ) ∧
    2^2*255 = (29^2+179 : ℕ) ∧ 3^2*255 = (46^2+179 : ℕ) ∧
    (¬∃ w v : ℕ, 255 = w^2 + 179*v^2) ∧ Good 255 := by
  refine ⟨⟨231,rfl⟩,rfl,rfl,?_,9,7,2,11,by decide,by decide,rfl,84,rfl⟩
  rintro ⟨w,v,h⟩
  have hv : v ≤ 1 := by nlinarith
  have hw : w ≤ 15 := by nlinarith
  interval_cases v <;> interval_cases w <;> norm_num at h

end FourSquares13
