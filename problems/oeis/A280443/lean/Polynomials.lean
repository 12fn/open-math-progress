import Mathlib
namespace A280443
open Polynomial

def geomCoeff {R : Type*} [CommRing R] (t : ℕ) (α : R) (Q : Polynomial R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n / t + 1), α ^ i * Q.coeff (n - i * t)

lemma geomCoeff_step {R : Type*} [CommRing R] (t : ℕ) (ht : 0 < t)
    (α : R) (Q : Polynomial R) (n : ℕ) :
    geomCoeff t α Q (n+t) = Q.coeff (n+t) + α * geomCoeff t α Q n := by
  unfold geomCoeff
  rw [Nat.add_div_right _ ht, Finset.sum_range_succ']
  simp only [pow_zero, zero_mul, Nat.sub_zero, one_mul]
  rw [Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have he : n+t-(i+1)*t = n-i*t := by rw [Nat.add_mul, one_mul, Nat.add_sub_add_right]
  rw [he, pow_succ]
  ring

lemma geomCoeff_period {R : Type*} [CommRing R] (t : ℕ) (ht : 0 < t)
    (α : R) (Q : Polynomial R) (hQ : Q.natDegree ≤ t) (n : ℕ) (hn : 1 ≤ n) :
    geomCoeff t α Q (n+t) = α * geomCoeff t α Q n := by
  rw [geomCoeff_step t ht α Q n, coeff_eq_zero_of_natDegree_lt (by omega), zero_add]

lemma geomCoeff_one_add_mul {R : Type*} [CommRing R] (t : ℕ) (ht : 0 < t)
    (α : R) (Q : Polynomial R) (hQ : Q.natDegree ≤ t) (k : ℕ) :
    geomCoeff t α Q (1+k*t) = α^k * geomCoeff t α Q 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 1+(k+1)*t = (1+k*t)+t by ring,
      geomCoeff_period t ht α Q hQ _ (by omega), ih, pow_succ]
    ring

lemma geomCoeff_add_mul {R : Type*} [CommRing R] (t : ℕ) (ht : 0 < t)
    (α : R) (Q : Polynomial R) (hQ : Q.natDegree ≤ t) (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    geomCoeff t α Q (n+k*t) = α^k * geomCoeff t α Q n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n+(k+1)*t = (n+k*t)+t by ring,
      geomCoeff_period t ht α Q hQ _ (by omega), ih, pow_succ]
    ring

lemma odd_filter_card (t : ℕ) :
    ((Finset.range t).filter (fun j => j % 2 = 1)).card = t/2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with ht
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      omega
    · rw [ih]
      omega

lemma Q_degree (p t : ℕ) :
    (∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1),
      (1 + C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * X) ^ 2).natDegree ≤ t := by
  calc
    _ ≤ ∑ j ∈ (Finset.range t).filter (fun j => j % 2 = 1),
        ((1 + C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * X) ^ 2).natDegree :=
      natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ (Finset.range t).filter (fun j => j % 2 = 1), 2 := by
      apply Finset.sum_le_sum
      intro j hj
      apply (natDegree_pow_le_of_le 2 (show
        (1 + C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * X).natDegree ≤ 1 from ?_)).trans
      · norm_num
      · compute_degree
    _ = (t/2)*2 := by simp [odd_filter_card]
    _ ≤ t := Nat.div_mul_le_self _ _
end A280443
