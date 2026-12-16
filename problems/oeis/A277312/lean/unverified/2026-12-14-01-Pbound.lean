import Pdet
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma determinant_le {m u d D Y : ℕ} (hy : 2 ≤ Y)
    (hm : m ≤ Y) (hu : u ≤ Y) (hd : d ≤ Y) (hD : D ≤ Y) :
    determinant m u d D ≤ Y^5 := by
  have ha := (Nat.totient_le m).trans hm
  have hb := (Nat.totient_le u).trans hu
  have h1 : D*u*(D*m.totient+d*u.totient) ≤ Y^5 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul hD hu)
      (Nat.add_le_add (Nat.mul_le_mul hD ha) (Nat.mul_le_mul hd hb))).trans ?_
    linarith only [Nat.mul_le_mul_right (Y^4) hy]
  have h2 : u.totient * (D*d*m) ≤ Y^5 := by
    refine (Nat.mul_le_mul hb (Nat.mul_le_mul (Nat.mul_le_mul hD hd) hm)).trans ?_
    linarith only [Nat.mul_le_mul_right (Y^4) (by omega : 1 ≤ Y)]
  unfold determinant Nat.dist
  omega

lemma tuple_penalty {R Y : ℕ} (hr : 1 ≤ R) (hY : sizeR (R-1) ≤ Y) :
    (R^R)^(2^R) ≤ Y := by
  have he := Nat.lt_two_pow_self (n:=R)
  calc
    _ ≤ ((2^R)^R)^(2^R) := Nat.pow_le_pow_left (Nat.pow_le_pow_left he.le _) _
    _ = 2^(R*R*2^R) := by rw [← pow_mul,← pow_mul,mul_assoc]
    _ ≤ 2^(2^R*2^R*2^R) := Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul he.le he.le))
    _ ≤ levelR R := by
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ Y := by have := block_lower hr; omega

lemma divisors_budget {R Y n : ℕ} (hr : 1 ≤ R) (hY : sizeR (R-1) ≤ Y) (hn : n ≤ Y^5) :
    (n.divisors.card:ℝ) ≤ Real.exp (6 * Real.log Y/R) := by
  have hy : 1 ≤ Y := by have := level_ge R; have := block_lower hr; omega
  have hh : n.divisors.card^R ≤ Y^6 :=
    (FactorCounting.card_divisors_pow_le' hr n).trans
      ((Nat.mul_le_mul (tuple_penalty hr hY) hn).trans_eq (by ring))
  by_cases hz : n.divisors.card = 0
  · rw [hz,Nat.cast_zero]; exact (Real.exp_pos _).le
  have hp := Nat.pos_of_ne_zero hz
  have hl := Real.log_le_log (by positivity : 0 < (n.divisors.card:ℝ)^R)
    (by exact_mod_cast hh : (n.divisors.card:ℝ)^R ≤ (Y:ℝ)^6)
  rw [Real.log_pow,Real.log_pow] at hl
  push_cast at hl
  rw [← Real.log_le_iff_le_exp (by positivity),le_div_iff₀ (by positivity),mul_comm]
  exact hl
#print axioms divisors_budget
end OMA.A277312
