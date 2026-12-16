import Mathlib
namespace A066023Investigation

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a066023.R4.lean#L44-L49 (via LTS Wiki)
lemma complementary_linear {n A L : ℤ}
    (h : A*n^2+L ∣ n^7+1) : A*n^2+L ∣ n*L^3-A^3 := by
  obtain ⟨w,hw⟩ := h
  refine ⟨n*(L^2-L*(A*n^2)+(A*n^2)^2)-A^3*w,?_⟩
  linear_combination -A^3*hw

lemma small_carry {n A L : ℤ} (hL : 0 < L) (hLA : L < A) (hAn : A < n)
    (hS : A*n^2+L ∣ n^7+1) (hpos : 0 < n*L^3-A^3) :
    ∃ B : ℤ, 0 < B ∧ B < A ∧ n*L^3-A^3=(A*n^2+L)*B := by
  have hA : 0 < A := hL.trans hLA
  have hn : 0 < n := hA.trans hAn
  have hSpos : 0 < A*n^2+L := by positivity
  obtain ⟨B,hB⟩ := complementary_linear hS
  have hBp : 0 < B := by nlinarith
  have hL3 : L^3 < A^3 := pow_lt_pow_left₀ hLA hL.le (by decide)
  have hmul := mul_lt_mul_of_pos_left hL3 hn
  have hgap := mul_pos (sub_pos.mpr hAn) (mul_pos hn (pow_pos hA 2))
  have hbound : n*L^3-A^3 < A*(A*n^2+L) := by
    nlinarith [show 0 < A^3 by positivity,show 0 < A*L by positivity]
  have hBA : B < A := by
    by_contra! h
    have ht := mul_le_mul_of_nonneg_left h hSpos.le
    nlinarith
  exact ⟨B,hBp,hBA,hB⟩

lemma second_carry {n A L B : ℤ} (hL : 0 < L) (hA : 0 < A) (hBpos : 0 < B)
    (hcop : IsCoprime A L) (hB : n*L^3-A^3=(A*n^2+L)*B) :
    ∃ C : ℤ, 0 < C ∧ n*L^2-B=A*C ∧ L*C=A^2+B*n^2 := by
  have hd : A ∣ L*(n*L^2-B) := by
    refine ⟨A^2+B*n^2,?_⟩
    linear_combination hB
  obtain ⟨C,hC⟩ := hcop.dvd_of_dvd_mul_left hd
  have he : L*C=A^2+B*n^2 := by
    apply mul_left_cancel₀ hA.ne'
    linear_combination hB - L*hC
  have hpos : 0 < L*C := by rw [he]; positivity
  have hCp : 0 < C := by nlinarith
  exact ⟨C,hCp,hC,he⟩

end A066023Investigation
#print axioms A066023Investigation.small_carry
#print axioms A066023Investigation.second_carry
