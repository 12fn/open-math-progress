import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open PowerSeries Finset
namespace Law

/-- Construct S = T/X through S' = S (S + X S'). -/
def s : ℕ → ℚ
  | 0 => 1
  | k+1 => (∑ p ∈ (antidiagonal k).attach,
      s p.val.1 * (s p.val.2 * (p.val.2+1 : ℚ))) / (k+1 : ℚ)
termination_by k => k
decreasing_by
  all_goals
    have h := mem_antidiagonal.mp p.property
    omega

def S : PowerSeries ℚ := PowerSeries.mk s
noncomputable def T : PowerSeries ℚ := X*S
def B : PowerSeries ℚ := PowerSeries.mk (fun n => (n:ℚ)^n / n.factorial)

local notation "D" => derivative ℚ

lemma shift (f : PowerSeries ℚ) (k : ℕ) :
    coeff k (D f * X) = coeff k f * k := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_succ_mul_X, coeff_derivative, Nat.cast_succ]

lemma ode : D S = S * (S + D S * X) := by
  ext k
  rw [coeff_derivative, coeff_mul]
  simp only [map_add, shift, S, coeff_mk]
  rw [s, div_mul_cancel₀ _ (by positivity)]
  rw [← sum_attach (antidiagonal k)]
  apply sum_congr rfl
  intro p _
  ring

lemma power (j : ℕ) (hj : 0 < j) :
    (C (j+1 : ℚ)) * D (S^j) =
    (C (j : ℚ)) * (C (j+1 : ℚ)*S^(j+1) + D (S^(j+1))*X) := by
  rw [derivative_pow, derivative_pow, Nat.add_sub_cancel, map_add, map_one,
    map_natCast, Nat.cast_succ]
  conv_lhs => rw [ode]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp only [Nat.succ_sub_one, pow_succ]
  ring

lemma step (k j : ℕ) (hj : 0 < j) :
    (j+1 : ℚ) * (coeff (k+1) (S^j) * (k+1)) =
    (j : ℚ) * ((j+1 : ℚ) * coeff k (S^(j+1)) + coeff k (S^(j+1))*k) := by
  have h := congrArg (coeff k) (power j hj)
  rw [coeff_C_mul, coeff_derivative, coeff_C_mul, map_add, coeff_C_mul, shift] at h
  exact h

theorem coeff_S (k j : ℕ) (hj : 0 < j) :
    coeff k (S^j) * (k+j : ℚ) * k.factorial = j * (k+j : ℚ)^k := by
  induction k generalizing j with
  | zero => simp [S, s]
  | succ k ih =>
    have h := ih (j+1) (by omega)
    rw [Nat.cast_succ] at h
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    apply mul_left_cancel₀ (show (j:ℚ)+1 ≠ 0 by positivity)
    rw [show (k:ℚ)+1+j = k+(j+1) by ring]
    linear_combination ((k:ℚ)+(j+1)) * k.factorial * step k j hj +
      (j:ℚ)*(k+(j+1)) * h

lemma all_series : B = 1 + D S * X * X + S * X := by
  ext n
  cases n with
  | zero => simp [B]
  | succ k =>
    rw [B, coeff_mk, map_add, map_add, coeff_one, if_neg (Nat.succ_ne_zero k),
      coeff_succ_mul_X, coeff_succ_mul_X, shift, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, pow_succ]
    have h := coeff_S k 1 (by decide)
    rw [pow_one, Nat.cast_one, one_mul] at h
    apply (div_eq_iff (by positivity)).mpr
    linear_combination - ((k:ℚ)+1) * h

lemma inverse : (1-T)*B = 1 := by
  rw [all_series,T]
  have h := congrArg (fun f : PowerSeries ℚ => f*X*X) ode
  linear_combination h

theorem law (F : PowerSeries ℚ) (decomp : B = 1 + F * B)
    (k j : ℕ) (hj : 0 < j) :
    coeff (k+j) (F^j) = (j:ℚ) * (k+j : ℚ)^k / ((k+j : ℚ)*k.factorial) := by
  have f : F = T := by
    have h : (1-F)*B = 1 := by rw [sub_mul,one_mul]; exact sub_eq_of_eq_add decomp
    calc
      F = F * ((1-T)*B) := by rw [inverse,mul_one]
      _ = T * ((1-F)*B) := by
        linear_combination inverse - h
      _ = T := by rw [h,mul_one]
  rw [f,T,mul_pow,coeff_X_pow_mul]
  apply (eq_div_iff (by positivity)).mpr
  rw [← mul_assoc]
  exact coeff_S k j hj

#print axioms law
end Law

namespace Walk
def splits (a : ℕ → ℕ) (n : ℕ) :=
  ∑ i ∈ range n, if a i < i+1 ∧ i+1 ≤ a (i+1) then 1 else 0
def returns (a : ℕ → ℕ) (n : ℕ) :=
  ∑ i ∈ range n, if a (i+1) = i+1 then 1 else 0

theorem telescope {a : ℕ → ℕ} (h0 : a 0 = 0) (ha : Monotone a) (n : ℕ) :
    splits a n = returns a n + (if n < a n then 1 else 0) := by
  unfold splits returns
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    have aux : a n ≤ a (n+1) := ha (Nat.le_succ n)
    split_ifs <;> omega

theorem outcomes {a : ℕ → ℕ} (h0 : a 0 = 0) (ha : Monotone a) (n : ℕ)
    (hn : a n = n) : splits a n + (returns a n - 1) = 2 * returns a n - 1 := by
  rw [telescope h0 ha, hn, if_neg (lt_irrefl n)]
  omega

#print axioms outcomes
end Walk

namespace Histogram
open Law
noncomputable section

abbrev P := PowerSeries ℚ
local notation "E" => PowerSeries.exp ℚ

/-- Rows of the weighted occupancy walk, indexed by bins processed and positive
return count. The series variable tracks the total occupancy so far. -/
def row : ℕ → ℕ → P
  | 0, j => if j = 0 then 1 else 0
  | n+1, j =>
    let f := row n j * E
    let v := if j = 0 then 0 else coeff (n+1) (row n (j-1) * E)
    f + X^(n+1) * C (v - coeff (n+1) f)

/-- Read the diagonal. Now the series variable counts bins. -/
def V (j : ℕ) : P := PowerSeries.mk fun n => coeff n (row n j)

lemma special (n j : ℕ) :
    coeff (n+1) (V j) =
    if j = 0 then 0 else coeff (n+1) (row n (j-1) * E) := by
  rw [V, coeff_mk, row]
  simp only [map_add, coeff_mul_C, coeff_X_pow_self, one_mul, add_sub_cancel]

lemma V_zero : V 0 = 1 := by
  ext n
  cases n with
  | zero => simp [V,row]
  | succ k => simp [special, coeff_one]

lemma recurrence (n j : ℕ) :
    row (n+1) j = row n j * E + X^(n+1) * C (coeff (n+1) (V j - V (j+1))) := by
  rw [map_sub, special, special, if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]
  exact row.eq_2 j n

lemma unroll (n j : ℕ) :
    row n j = ∑ k ∈ range (n+1),
      X^k * C (coeff k (V j - V (j+1))) * E^(n-k) := by
  induction n with
  | zero =>
    simp [V,row]
  | succ n ih =>
    rw [recurrence, ih, sum_mul]
    conv_rhs => rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine sum_congr rfl ?_
    intro k hk
    have le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show n+1-k = n-k+1 by omega, pow_succ, mul_assoc]

lemma renewal (j : ℕ) : V j = (V j - V (j+1)) * B := by
  ext n
  conv_lhs => rw [V, coeff_mk, unroll, map_sum]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k m => coeff k (V j - V (j+1)) * coeff m B)]
  refine sum_congr rfl ?_
  intro k hk
  have le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [mul_assoc, coeff_X_pow_mul', if_pos le, coeff_C_mul,
      exp_pow_eq_rescale_exp, coeff_rescale, coeff_exp, B, coeff_mk]
  simp [div_eq_mul_inv]

lemma powers (j : ℕ) : V j = T^j := by
  induction j with
  | zero => rw [V_zero,pow_zero]
  | succ j ih =>
    have h : V j * (1-T) = V j - V (j+1) := by
      calc
        _ = ((V j - V (j+1))*B)*(1-T) := congrArg (· * (1-T)) (renewal j)
        _ = _ := by rw [mul_assoc, mul_comm B, Law.inverse, mul_one]
    rw [pow_succ, ← ih]
    linear_combination h

theorem mass (n j : ℕ) (hj : 0 < j) (le : j ≤ n) :
    (n.factorial : ℚ) * coeff n (row n j) / (n:ℚ)^n =
      (n.factorial : ℚ) * j / (((n-j).factorial:ℚ) * (n:ℚ)^(j+1)) := by
  have d : B = 1 + T * B := by linear_combination Law.inverse
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' le
  have v := law T d k j hj
  rw [← powers, V, coeff_mk] at v
  rw [v, Nat.add_sub_cancel, Nat.cast_add, pow_add, pow_succ]
  field_simp

/-- Explicit transition at occupancy m. The new bin contains m-i labels. -/
theorem transition (n j m : ℕ) :
    coeff m (row (n+1) j) =
    if m = n+1 ∧ j = 0 then 0 else
    ∑ i ∈ range (m+1), coeff i (row n (if m = n+1 then j-1 else j)) /
      ((m-i).factorial : ℚ) := by
  have h (l : ℕ) : coeff m (row n l * E) =
      ∑ i ∈ range (m+1), coeff i (row n l) / ((m-i).factorial : ℚ) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k r => coeff k (row n l) * coeff r E)]
    simp [coeff_exp,div_eq_mul_inv]
  rw [← h]
  by_cases eq : m = n+1
  · subst m
    simpa only [true_and, if_true, V, coeff_mk] using special n j
  · rw [row]
    simp only [map_add, coeff_mul_C, coeff_X_pow, if_neg eq, zero_mul, add_zero,
      if_neg (show ¬ (m = n+1 ∧ j = 0) from fun h => eq h.1)]

theorem unique (n : ℕ) (hn : 0 < n) :
    (n.factorial : ℚ) * coeff n (row n 1) / (n:ℚ)^n = 1 / (n:ℚ) := by
  rw [mass n 1 (by decide) hn]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  norm_num
  field_simp

#print axioms transition
#print axioms mass
#print axioms unique
end
end Histogram
