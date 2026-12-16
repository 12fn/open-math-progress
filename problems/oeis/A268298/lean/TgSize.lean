import TgPoly
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tg_coeff {s d j : ℤ} (hs : s=1 ∨ s= -1) (hd : 2≤d) (hj : 4≤j) (hj' : j≤6*d) :
    -(2*d^4) ≤ (s*(j-1)+d)^2-d^4-4*s*d^2 ∧
    (s*(j-1)+d)^2-d^4-4*s*d^2 ≤ 53*d^2-d^4 ∧
    -(28*d^2) ≤ -4*d*s*(j-1)+4*s*d^2 ∧ -4*d*s*(j-1)+4*s*d^2 ≤ 28*d^2 := by
  have h1 : 4*d^2≤d^4 := by nlinarith [mul_le_mul_of_nonneg_right (show 4≤d^2 by nlinarith) (sq_nonneg d)]
  have h2 : (s*(j-1)+d)^2≤49*d^2 := by
    have h : -(7*d) ≤ s*(j-1)+d ∧ s*(j-1)+d≤7*d := by rcases hs with rfl|rfl <;> omega
    nlinarith [h.1,h.2]
  have h3 := sq_nonneg (s*(j-1)+d)
  rcases hs with rfl|rfl <;> refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

lemma tg_nonzero {s d j : ℤ} (hs : s=1 ∨ s= -1) (hd : 2≤d) (hj : 4≤j) (hj' : j≤6*d) :
    tgE s d j ≠ 0 := by
  by_cases h : d≤8
  · have hc := tg_check ⟨d.toNat,by omega⟩ ⟨j.toNat,by omega⟩ (by simp;omega) (by simp;omega)
      (by simp;omega) (by simp;omega)
    simp only [Int.toNat_of_nonneg (show 0≤d by omega),Int.toNat_of_nonneg (show 0≤j by omega)] at hc
    rcases hs with rfl|rfl
    · exact hc.1
    exact hc.2
  obtain ⟨_,h1,_,h2⟩ := tg_coeff hs hd hj hj'
  have h3 : 81*d^2≤d^4 := by nlinarith [mul_le_mul_of_nonneg_right (show 81≤d^2 by nlinarith) (sq_nonneg d)]
  apply ne_of_lt
  unfold tgE
  linarith only [mul_le_mul_of_nonneg_left h1 (by omega : 0≤j),h2,
    mul_le_mul_of_nonneg_left h3 (by omega : 0≤j),mul_le_mul_of_nonneg_right hj (sq_nonneg d),
    sq_pos_of_pos (by omega : 0<d)]

lemma tg_size {s d j : ℤ} (hs : s=1 ∨ s= -1) (hd : 2≤d) (hj : 4≤j) (hj' : j≤6*d) :
    |tgE s d j|≤96*d^5 := by
  obtain ⟨h1,h2,h3,h4⟩ := tg_coeff hs hd hj hj'
  have h5 : 4*d^3≤d^5 := by nlinarith [mul_le_mul_of_nonneg_right (show 4≤d^2 by nlinarith) (by positivity : 0≤d^3)]
  have h6 : 2*d^2≤d^3 := by nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg d)]
  unfold tgE
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h1 (by omega : 0≤j),h3,
      mul_le_mul_of_nonneg_right hj' (by positivity : 0≤d^4),h5,h6,sq_nonneg d]
  linarith only [mul_le_mul_of_nonneg_left h2 (by omega : 0≤j),h4,
      mul_le_mul_of_nonneg_right hj' (sq_nonneg d),h5,h6,
      mul_nonneg (show 0≤j by omega) (by positivity : 0≤d^4),sq_nonneg d]
