import NegDigits
open Finset OMA.S_oeis_a268298
namespace A268298


lemma neg_choose_swap {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    k*(d+k-1).choose k = d*(k+d-1).choose d := by
  have h := Nat.choose_succ_right_eq (d+k-1) (k-1)
  rw [Nat.sub_add_cancel hk,show d+k-1-(k-1)=d by omega,
    Nat.choose_symm_of_eq_add (show d+k-1=k-1+d by omega)] at h
  rw [add_comm k d,mul_comm, h,mul_comm]

lemma twoBase_swap (i j : ℕ) :
    (2:ℤ)^i*twoBase i j = -((2:ℤ)^j*twoBase j i) := by
  have h (i j : ℕ) : (2:ℤ)^i * (3*↑((2^j+3*2^i-1).choose (3*2^i))) =
      (2:ℤ)^j*↑((3*2^i+2^j-1).choose (2^j)) := by
    rw [← mul_assoc,mul_comm _ (3:ℤ)]
    exact_mod_cast neg_choose_swap (by positivity : 0 < 2^j) (by positivity : 0 < 3*2^i)
  unfold twoBase
  rw [mul_sub,mul_sub,h,h];ring

lemma twoBase_zero (u : ℕ) :
    ∑ i ∈ range (u+1), (2:ℤ)^(i+1)*twoBase (i+1) (u-i+1) = 0 := by
  let f := fun i => (2:ℤ)^(i+1)*twoBase (i+1) (u-i+1)
  have h : (∑ i ∈ range (u+1), f i) = -∑ i ∈ range (u+1), f i := by
    conv_lhs => rw [← sum_range_reflect f]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold f
    rw [show u+1-1-i=u-i by omega,show u-(u-i)=i by omega,twoBase_swap]
  change ∑ i ∈ range (u+1), f i = 0
  omega

