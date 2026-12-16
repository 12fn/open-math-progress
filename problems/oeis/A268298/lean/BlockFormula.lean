import BlockCases
open Finset OMA.S_oeis_a268298
namespace A268298

lemma block_rem_eq {m x b n : ℕ} (hm : 1 < m) (hn : n < 64^b) :
    blockRem m x b n = x^n%m := by
  induction b generalizing n with
  | zero =>
    rw [pow_zero] at hn
    rw [blockRem,show n=0 by omega,pow_zero,Nat.mod_eq_of_lt hm]
  | succ b ih =>
    rw [pow_succ] at hn
    have h := (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mpr hn
    rw [blockRem,ih h]
    have hh := ((Nat.mod_modEq (x^(n/64)) m).pow 64).mul_right (x^(n%64))
    rw [← pow_mul,← pow_add,mul_comm _ 64,Nat.div_add_mod] at hh
    exact hh

lemma geom_division {m z : ℕ} (hm : 1 < m) (hz : 2 < z) (n : ℕ) :
    (z^n%(m*(z-1))-1)/(z-1) = (z^n-1)/(z-1)%m := by
  let a := (z^n-1)/(z-1)
  have he : z^n = a*(z-1)+1 := by
    have hh : z-1 ∣ z^n-1 := by
      rw [← geom_sum_mul_of_one_le (by omega : 1 ≤ z)]
      exact dvd_mul_left _ _
    dsimp [a]
    rw [Nat.div_mul_cancel hh,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]
  have h0 : a%m*(z-1)+1 < m*(z-1) := by
    have hh := Nat.mul_le_mul_right (z-1) (show (a%m).succ ≤ m from Nat.mod_lt a (by omega))
    rw [Nat.succ_mul] at hh
    omega
  have h1 : z^n = a%m*(z-1)+1+m*(z-1)*(a/m) := by
    rw [he]
    have hh := congrArg (fun k => k*(z-1)) (Nat.mod_add_div a m)
    rw [← hh];ring
  conv_lhs => rw [h1,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0,Nat.add_sub_cancel,
    Nat.mul_div_cancel _ (by omega : 0 < z-1)]

lemma binary_geom_eq {m : ℕ} (hm : 2 < m) (hm' : 2*m ≤ 64^4) (x n : ℕ) :
    binaryGeom m x n = testGeom m x n := by
  let z := x%m+m
  have hz : 2 < z := by unfold z;omega
  have hl : 1 < m*(z-1) := lt_of_lt_of_le (by omega : 1 < m) (Nat.le_mul_of_pos_right _ (by omega))
  dsimp only [binaryGeom,testGeom]
  rw [block_rem_eq hl ((Nat.mod_lt n (by omega : 0 < 2*m)).trans_le hm')]
  exact geom_division (by omega) hz _

lemma big_value_eq {m : ℕ} (hm : 2 < m) (hm' : 2*m ≤ 64^4) (p : ℕ) :
    bigValue m p = longValue m p hugeW 3591 := by
  have h (i : ℕ) : bigTable m p i = longTable m p hugeW 3591 i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [bigTable,longTable,ih,binary_geom_eq hm hm']
  rw [bigValue,longValue,h,binary_geom_eq hm hm']
#print axioms big_value_eq
