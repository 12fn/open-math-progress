import Spin
namespace RieselBatch

theorem spun_mod (k n m z : ℕ) (hk : 3 ≤ k) (hm : m+1=k*2^n) :
    k*spun k n ((1 <<< n)-1) (((k-2) <<< n)-1) m z + 2 ≡ k^2*z [MOD m] := by
  have h0 : k*2^n ≡ 1 [MOD m] := by rw [← hm]; simp [Nat.ModEq]
  have h1 : 0 < 2^n := by positivity
  have he : (k-2)*2^n-1+2*2^n=m := by
    have h2 := Nat.mul_le_mul_right (2^n) hk
    rw [Nat.sub_mul]; omega
  have h2 : k*((k-2)*2^n-1)+2 ≡ 0 [MOD m] := by
    have h3 : k*(2*2^n) ≡ 2 [MOD m] := by
      rw [mul_left_comm]
      simpa using h0.mul_left 2
    apply (Nat.ModEq.add_left _ h3.symm).trans
    rw [← mul_add,he]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have h3 : k*(z/2^n) ≡ k^2*(2^n*(z/2^n)) [MOD m] := by
    have hh := (h0.symm.mul_right (z/2^n)).mul_left k
    rw [one_mul] at hh
    convert hh using 1
    ring
  unfold spun
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq,one_mul,
      Nat.and_two_pow_sub_one_eq_mod]
  refine ((Nat.mod_modEq _ _).mul_left k |>.add_right 2).trans ?_
  rw [mul_add,add_assoc, mul_add]
  apply ((h3.add (Nat.ModEq.refl _)).add h2).trans
  rw [add_zero, show k*(k*(z%2^n))=k^2*(z%2^n) by ring,← mul_add,
    add_comm, Nat.mod_add_div]

end RieselBatch
#print axioms RieselBatch.spun_mod
