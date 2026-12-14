import OMAStatements.S_oeis_a234429

open OMA.S_oeis_a234429 PowerSeries

namespace A234429

noncomputable def coefficients (n : ℕ) : ℤ := if n = 0 then 0 else a n

lemma difference_eq (h : type_of% @OMA.S_oeis_a234429.main) (n : ℕ) :
    coefficients n - (if 1 ≤ n then coefficients (n-1) else 0) -
      (if 1 ≤ n then coefficients (n-1) else 0) +
      (if 2 ≤ n then coefficients (n-2) else 0) =
    (if n = 5 then 1 else 0) + (if n = 5 then 1 else 0) -
      (if n = 4 then 1 else 0) - (if n = 3 then 1 else 0) -
      (if n = 2 then 1 else 0) + 4*(if n = 1 then 1 else 0) := by
  let F : PowerSeries ℤ := PowerSeries.mk coefficients
  let x : PowerSeries ℤ := X
  have e : (x-1)^2 * F = x*(2*x^4-x^3-x^2-x+4) := h.2
  have left : (x-1)^2 * F = F-x^1*F-x^1*F+x^2*F := by ring
  have right : x*(2*x^4-x^3-x^2-x+4) =
      x^5+x^5-x^4-x^3-x^2 + (x^1+x^1+x^1+x^1) := by ring
  rw [left, right] at e
  have hc := congrArg (coeff (R := ℤ) n) e
  simp only [F, x, map_add, map_sub, coeff_X_pow_mul', coeff_mk, coeff_X_pow] at hc
  first | exact hc | omega

lemma initial_pair (h : type_of% @OMA.S_oeis_a234429.main) :
    a 4 = 10 ∧ a 5 = 13 := by
  have e1 := difference_eq h 1
  have e2 := difference_eq h 2
  have e3 := difference_eq h 3
  have e4 := difference_eq h 4
  have e5 := difference_eq h 5
  norm_num [coefficients] at e1 e2 e3 e4 e5
  omega

lemma linear_tail (h : type_of% @OMA.S_oeis_a234429.main) (k : ℕ) :
    a (k+4) = 3*k+10 ∧ a (k+5) = 3*k+13 := by
  induction k with
  | zero => exact initial_pair h
  | succ k ih =>
    have e := h.1 (k+6) (by omega)
    rw [show k+6-1=k+5 by omega, show k+6-2=k+4 by omega] at e
    change a (k+5) = 3*(k+1)+10 ∧ a (k+6) = 3*(k+1)+13
    obtain ⟨h4, h5⟩ := ih
    constructor <;> omega

lemma every_admissible (h : type_of% @OMA.S_oeis_a234429.main)
    {s : ℕ} (hs : 10 ≤ s) (hr : s % 3 = 1) : IsTerm s := by
  let k := (s-10)/3
  have ha := (linear_tail h k).1
  have hs' : 3*k+10 = s := by dsimp [k]; omega
  rw [hs'] at ha
  have hw : a (k+4) ≠ 0 := by omega
  exact ha ▸ Nat.nth_mem_of_ne_zero hw

end A234429
