import RoughTwice
open Finset OMA.S_oeis_a268298
namespace A268298

lemma end_ratio {K u v : ℕ} (hk : 2 ≤ K) (hk' : K^K ≤ 3*(K-1)^K)
    (hu : 0 < u) (hv : u ≤ v) (hb : 4*v ≤ K*u) :
    (K*v).choose (u-1) ≤ (K*u).choose (v-1) := by
  induction v, hv using Nat.le_induction with
  | base => exact le_rfl
  | succ v hv ih =>
    have hh := ih (by omega)
    have hp := Nat.mul_le_mul_left K hv
    have h := binom_iter_hi (n := K*v) (k := u-1) (x := K-1) (y := K)
      (by omega) K (by
        intro i hi
        rw [Nat.mul_sub,mul_one]
        have he : K*v+i+1-(u-1)+(u-1) = K*v+i+1 := by omega
        have h1 := Nat.mul_le_mul_left K (by omega : u-1 ≤ v)
        have h2 := congrArg (fun w => w*K) he
        change (_ + _)*K = _ at h2
        rw [add_mul] at h2
        rw [mul_comm K (u-1)] at h1
        omega)
    have hl : (K*(v+1)).choose (u-1) ≤ 3*(K*v).choose (u-1) := by
      rw [mul_add,mul_one]
      apply (Nat.mul_le_mul_left_iff (by exact pow_pos (by omega : 0 < K-1) K)).mp
      refine h.trans ?_
      rw [← mul_assoc,mul_comm _ 3]
      exact Nat.mul_le_mul_right _ hk'
    have hr : 3*(K*u).choose (v-1) ≤ (K*u).choose (v+1-1) := by
      apply (Nat.mul_le_mul_right_iff (by omega : 0 < v)).mp
      rw [Nat.add_sub_cancel,← Nat.sub_add_cancel (by omega : 1 ≤ v)] -- normalize v
      rw [Nat.choose_succ_right_eq]
      rw [show v-1+1=v by omega]
      nlinarith [Nat.mul_le_mul_left ((K*u).choose (v-1)) (by omega : 3*v ≤ K*u-(v-1))]
    omega
