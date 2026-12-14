import Large35
namespace FourSquareRefinement.Blade
variable {D H d e : ℕ} {a b M l F j B : ℤ}

def fits (D H : ℕ) (F j B : ℤ) :=
  let T := 4*(D:ℤ)*H-(j^2+D)*B-F^2
  0 ≤ T ∧ 4*F^2*j^2*B ≤ T^2

lemma fits.bound (hf : fits D H F j B) (he : M^2+D*l^2=4*(H:ℤ)) (hm : M^2 ≤ B) :
    (F+j*M)^2 ≤ ((D:ℤ)*l)^2 := by
  let T := 4*(D:ℤ)*H-(j^2+D)*B-F^2
  have hT : 0 ≤ T ∧ 4*F^2*j^2*B ≤ T^2 := hf
  have h : 2*F*j*M ≤ T := by
    have hu : (2*F*j*M)^2 ≤ T^2 := calc
      _ = 4*F^2*j^2*M^2 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*F^2*j^2)).trans hT.2
    nlinarith [hT.1]
  unfold T at h
  linear_combination h + mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ j^2+(D:ℤ)) - (D:ℤ)*he

theorem smallMean (hD : simpleD D) (hh : H%2=1) (hr : RNorm D H)
    (he : H=d*e) (ha : a^2+D*b^2=4*(d:ℤ))
    (hf : fits D H F j (max (a^2) (D*b^2)*e)) :
    ∃ M l : ℤ, M^2+D*l^2=4*(H:ℤ) ∧ (F+j*M)^2 ≤ ((D:ℤ)*l)^2 ∧
      (F+j*(-M))^2 ≤ ((D:ℤ)*l)^2 := by
  obtain ⟨M,l,h,hm⟩ := (bothBounds hD hh hr he ha).1
  exact ⟨M,l,h,hf.bound h hm,hf.bound (M:=-M) (by rwa [neg_sq]) (by rwa [neg_sq])⟩

end FourSquareRefinement.Blade
