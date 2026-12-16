import TableDecay
open Finset OMA.S_oeis_a268298
namespace A268298

lemma product_size_of_min {x y : ℕ} (h : x*y < 9*(min x y)^2) :
    x^2 ≤ 9*(x*y) ∧ y^2 ≤ 9*(x*y) := by
  have h1 : x*y ≤ 9*x^2 :=
    h.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (min_le_left _ _) 2))
  have h2 : x*y ≤ 9*y^2 :=
    h.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (min_le_right _ _) 2))
  have h0 : x*y≠0 := by
    intro hh
    rcases mul_eq_zero.mp hh with h'|h' <;> simp [h'] at h
  have hx := Nat.pos_of_ne_zero (left_ne_zero_of_mul h0)
  have hy := Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)
  have h3 : x ≤ 9*y := (Nat.mul_le_mul_right_iff hy).mp (by nlinarith)
  have h4 : y ≤ 9*x := (Nat.mul_le_mul_left_iff hx).mp (by nlinarith)
  constructor <;> nlinarith

lemma power_product (k : ℕ) :
    ∃ x y : ℕ, x*y=3^(k+1) ∧ x^2 ≤ 9*3^(k+1) ∧ y^2 ≤ 9*3^(k+1) := by
  rcases Nat.even_or_odd (k+1) with ⟨i,h⟩|⟨i,h⟩
  · refine ⟨3^i,3^i,?_,?_⟩ <;> rw [h,pow_add]; constructor <;> nlinarith
  refine ⟨3^i,3^i*3,?_,?_⟩ <;> rw [h,pow_succ 3 (2*i),two_mul,pow_add 3 i] <;>
    first | (solve | ring) | constructor <;> nlinarith

theorem solution_product {n : ℕ} (he : a n=1) :
    ∃ x y : ℕ, x*y=3*n ∧ x^2 ≤ 27*n ∧ y^2 ≤ 27*n := by
  by_cases h0 : n=0
  · exact ⟨0,0,by simp [h0]⟩
  obtain ⟨k,M,h3,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 3 (by decide)
  have hm : 0 < M := Nat.pos_of_ne_zero (by intro h;apply h3;rw [h];exact dvd_zero _)
  by_cases hM : M=1
  · obtain ⟨x,y,hx,h1,h2⟩ := power_product k
    rw [pow_succ' 3 k] at hx h1 h2
    rw [hM,mul_one]
    exact ⟨x,y,hx,by omega⟩
  have h : ¬∀ f g : ℕ, f*g=M → 1 < f →
      9*(min (3^(k+1)*g) f)^2 ≤ 3^(k+1)*M :=
    fun h => sparse (by omega : 1 < M) h3 h he
  push Not at h
  obtain ⟨f,g,hfg,_,hl⟩ := h
  have hxy : 3^(k+1)*g*f=3^(k+1)*M := by rw [← hfg];ring
  rw [← hxy] at hl
  have hh := product_size_of_min hl
  rw [hxy,pow_succ' 3 k,mul_assoc 3 (3^k) M] at hh
  rw [pow_succ' 3 k,mul_assoc 3 (3^k) M] at hxy
  exact ⟨_,_,hxy,by omega⟩
#print axioms solution_product
