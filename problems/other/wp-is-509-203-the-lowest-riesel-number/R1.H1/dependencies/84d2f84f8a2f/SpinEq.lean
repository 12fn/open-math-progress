import SpinProof
namespace RieselBatch

def scaled (k n y : ℕ) := (k*y) % ((k <<< n)-1)

theorem spin_eq (k n y j : ℕ) (hk : 3 ≤ k) :
    fast k n (scaled k n y) j = scaled k n (spin k n y j) := by
  have hp : 0 < 2^n := by positivity
  have h3 : 3 ≤ k*2^n := hk.trans (Nat.le_mul_of_pos_right _ hp)
  let m := k*2^n-1
  have hm : m+1=k*2^n := by unfold m; omega
  rw [fast_eq _ _ _ _ h3]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [loop,ih,spin]
    let x := spin k n y j
    have hz := spun_mod k n m (x*x) hk hm
    have hs : scaled k n x ≡ k*x [MOD m] := by
      unfold scaled
      rw [Nat.shiftLeft_eq]
      exact Nat.mod_modEq _ _
    have hh : scaled k n x*scaled k n x+m-2 ≡
        k*spun k n ((1 <<< n)-1) (((k-2) <<< n)-1) m (x*x) [MOD m] := by
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 2)
      rw [Nat.sub_add_cancel (by omega)]
      apply Nat.ModEq.trans _ hz.symm
      rw [show k^2*(x*x) = k*x*(k*x) by ring]
      exact (show _+m ≡ _ [MOD m] from by simp [Nat.ModEq]).trans (hs.mul hs)
    unfold scaled
    rw [Nat.shiftLeft_eq]
    unfold scaled at hh
    rw [Nat.shiftLeft_eq] at hh
    exact hh

end RieselBatch
#print axioms RieselBatch.spin_eq
