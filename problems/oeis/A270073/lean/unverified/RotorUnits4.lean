import RotorSigns4
namespace FourSquareRefinement.Rotor
open Quaternion
variable {p n m : ℕ}
variable {w v t a b : ℍ[ℤ]} {s r : ℤ}

lemma unit_support {x y z u : ℤ} (h : x^2+y^2+z^2+u^2=1) (hx : x≠0) :
    |x|=1 ∧ y=0 ∧ z=0 ∧ u=0 := by
  have h₁ : 1≤x^2 := by rcases lt_or_gt_of_ne hx with hx|hx <;> nlinarith
  have h₂ : x^2=1^2 := by nlinarith [sq_nonneg y,sq_nonneg z,sq_nonneg u]
  refine ⟨?_,?_,?_,?_⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₂ with h|h <;> simp [h]
  · nlinarith [sq_nonneg z,sq_nonneg u]
  · nlinarith [sq_nonneg y,sq_nonneg u]
  nlinarith [sq_nonneg y,sq_nonneg z]

lemma units (ha : normSq a=1) :
    (|a.re|=1 ∧ a.imI=0 ∧ a.imJ=0 ∧ a.imK=0) ∨
    (|a.imI|=1 ∧ a.re=0 ∧ a.imJ=0 ∧ a.imK=0) ∨
    (|a.imJ|=1 ∧ a.re=0 ∧ a.imI=0 ∧ a.imK=0) ∨
    (|a.imK|=1 ∧ a.re=0 ∧ a.imI=0 ∧ a.imJ=0) := by
  rw [normSq_def'] at ha
  by_cases h : a.re=0
  · right
    by_cases i : a.imI=0
    · right
      by_cases j : a.imJ=0
      · right
        apply unit_support (by linarith)
        intro e
        simp [h,i,j,e] at ha
      left; exact unit_support (by linarith) j
    left; exact unit_support (by linarith) i
  left; exact unit_support ha h

lemma hit_unit (ha : normSq a=1) (w : ℍ[ℤ]) : hit (w*a) ↔ hit w := by
  rcases units ha with ⟨h,i,j,k⟩|⟨h,i,j,k⟩|⟨h,i,j,k⟩|⟨h,i,j,k⟩ <;>
    simp [hit,okay,pairOK,re_mul,imI_mul,imJ_mul,imK_mul,i,j,k,abs_mul,h,mul_comm,or_comm]


end FourSquareRefinement.Rotor
