import BladeCriterion
namespace FourSquareRefinement.Triple

lemma thirdFour {a b H : ℤ} (he : 4*H=a^2+3*b^2) : ∃ x y : ℤ, H=x^2+3*y^2 := by
  have ha := Boost.paritySquare a
  have hb := Boost.paritySquare b
  have lift (A : ℤ) (hA : 4*H=A^2+3*b^2) (h : 4 ∣ A-b) :
      ∃ x y : ℤ, H=x^2+3*y^2 := by
    obtain ⟨y,hy⟩ := h
    have he' : A=b+4*y := by omega
    rw [he'] at hA
    exact ⟨b+y,y,by linarith⟩
  by_cases h : 2 ∣ a
  · obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ : 2 ∣ b := by omega
    rw [hx,hy] at he
    exact ⟨x,y,by linarith⟩
  by_cases h' : 4 ∣ a-b
  · exact lift _ he h'
  exact lift (-a) (by rwa [neg_sq]) (by omega)

lemma shrinkNorm {A B i j H d m : ℤ} (h : A^2+d*B^2=m^2*H) :
    let L := i^2+d*j^2
    let R := A*i+d*B*j
    ((L-H)*A+2*(m*H-R)*i)^2+d*((L-H)*B+2*(m*H-R)*j)^2 =
      (m*(H+L)-2*R)^2*H := by
  dsimp only
  linear_combination (i^2+d*j^2-H)^2*h

lemma edgeFour {A B i j H m : ℤ} (h : A^2+3*B^2=m^2*H) (hm : 0 < m)
    (hA : 4*(A-m*i)^2=m^2) (hB : 4*(B-m*j)^2=m^2) :
    ∃ x y : ℤ, H=x^2+3*y^2 := by
  have aux (C t : ℤ) (hc : 4*(C-m*t)^2=m^2) : m ∣ 2*C := by
    have hh : (2*(C-m*t))^2=m^2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
    · exact ⟨2*t+1,by linarith⟩
    exact ⟨2*t-1,by linarith⟩
  obtain ⟨a,ha⟩ := aux _ _ hA
  obtain ⟨b,hb⟩ := aux _ _ hB
  apply thirdFour (a:=a) (b:=b)
  apply mul_left_cancel₀ (sq_pos_of_pos hm).ne'
  linear_combination (2*A+m*a)*ha+3*(2*B+m*b)*hb-4*h

end FourSquareRefinement.Triple
