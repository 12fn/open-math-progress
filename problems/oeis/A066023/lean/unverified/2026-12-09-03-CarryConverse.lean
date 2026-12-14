import salvage
set_option maxHeartbeats 0
namespace A066023Investigation
lemma complementary_linear_iff {n A L : ℤ} (hcop : IsCoprime A L) :
    A*n^2+L ∣ n^7+1 ↔ A*n^2+L ∣ n*L^3-A^3 := by
  refine ⟨complementary_linear,?_⟩
  intro h
  have hc : IsCoprime (A*n^2+L) A := by
    obtain ⟨x,y,he⟩ := hcop
    refine ⟨y,x-y*n^2,?_⟩
    linear_combination he
  apply hc.pow_right.dvd_of_dvd_mul_left (y := A^3)
  obtain ⟨B,hB⟩ := h
  refine ⟨n*(A^2*n^4-A*L*n^2+L^2)-B,?_⟩
  linear_combination -hB

lemma carry_quadratic_divisor {n A L B : ℤ} (hcop : IsCoprime A L)
    (he : A*B*n^2-L^3*n+A^3+B*L=0) : A*n^2+L ∣ n^7+1 := by
  apply complementary_linear_iff hcop |>.mpr
  refine ⟨B,?_⟩
  linear_combination -he

lemma carry_discriminant {n A L B : ℤ}
    (he : A*B*n^2-L^3*n+A^3+B*L=0) :
    L^6-4*A*B*(A^3+B*L)=(2*A*B*n-L^3)^2 := by
  linear_combination -4*A*B*he
end A066023Investigation
