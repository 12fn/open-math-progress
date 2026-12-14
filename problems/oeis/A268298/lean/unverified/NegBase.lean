import EntLevel
open Finset OMA.S_oeis_a268298
namespace A268298


lemma choose_negative {d k : ℕ} (hd : 0 < d) (hk : Even k) :
    Ring.choose (-(d:ℤ)) k = ↑((d+k-1).choose k) := by
  rw [Ring.choose_neg,← Nat.cast_add,← Nat.cast_one (R:=ℤ),← Nat.cast_sub (by omega : 1 ≤ d+k),
    Ring.choose_natCast]
  have h : (k:ℤ).negOnePow=1 := Int.negOnePow_even _ (by exact_mod_cast hk)
  rw [h,one_smul]

lemma choose_neg_shift (n d k : ℕ) :
    (n.choose k:ℤ) = Ring.choose (-(d:ℤ)) k +
      ∑ j ∈ range k, ↑((n+d).choose (j+1))*Ring.choose (-(d:ℤ)) (k-(j+1)) := by
  have h := Ring.add_choose_eq k (Commute.all ((n:ℤ)+d) (-(d:ℤ)))
  rw [add_neg_cancel_right,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ',
    Ring.choose_natCast,← Nat.cast_add] at h
  simp only [Ring.choose_natCast,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero] at h
  rw [add_comm] at h
  exact h

lemma choose_low_vanish {x k j d : ℕ} (hd : 2^(j+d) ∣ x) (hk : 0 < k)
    (hn : ¬ 2^(d+1) ∣ k) (hj : 0 < j) : (2:ℤ)^j ∣ (x.choose k:ℤ) := by
  suffices h : 2^j ∣ x.choose k by exact_mod_cast h
  have hh : 2^(d+1+(j-1)) ∣ k*x.choose k := by
    rw [show d+1+(j-1)=j+d by omega]
    cases x with
    | zero => simp [Nat.choose_eq_zero_of_lt hk]
    | succ x =>
      rw [mul_comm,show k=k-1+1 by omega,← Nat.add_one_mul_choose_eq]
      exact dvd_mul_of_dvd_left hd _
  simpa only [Nat.sub_add_cancel hj] using prime_split_aux Nat.prime_two _ _ _ _ hn hh

