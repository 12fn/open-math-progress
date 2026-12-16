import NegSum
open Finset OMA.S_oeis_a268298
namespace A268298


lemma dy_front {u v i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hv : 0 < v)
    (hf : v*2^i+1 < u*2^j) :
    G (u*2^j) (v*2^i) ≡ -((v:ℤ)*2^i*↑((u*2^j).choose (v*2^i))) [ZMOD (2:ℤ)^(j+i)] := by
  have h : 2 ∣ v*2^i := dvd_mul_of_dvd_right (dvd_pow_self _ hi.ne') _
  have hy : 0 < v*2^i := by positivity
  have ho : Odd (v*2^i-1) := ⟨v*2^i/2-1,by omega⟩
  rw [G_F (by omega) hf]
  have hd := F_D_mod Nat.prime_two hj hi (dvd_mul_left _ u) (dvd_mul_left _ v)
    (by omega) hy
  rw [D,ho.neg_one_pow,Nat.cast_mul,Nat.cast_pow] at hd
  simpa using hd

