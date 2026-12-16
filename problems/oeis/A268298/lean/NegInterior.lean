import NegFront
open Finset OMA.S_oeis_a268298
namespace A268298


lemma dy_pair {u p i j : ℕ} (hi : 0 < i) (hj : 0 < j) (he : i+j = u+2)
    (hp : 3*2^u < p) :
    G (3*p*2^j) (1*2^i) + G (3*2^i) (p*2^j) ≡
      (2:ℤ)^i * twoDelta p i j [ZMOD (2:ℤ)^(u+2)] := by
  have h1 := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i≤u+1)
  rw [pow_succ] at h1
  have h2 := Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by decide : 0<2) hj)
  rw [pow_one] at h2
  have hf : 3*2^i+1 < p*2^j := by omega
  have hg : 1*2^i+1 < 3*p*2^j := by rw [mul_assoc]; omega
  have hh := (dy_front hi hj (by decide) hg).sub (dy_front hi hj (by decide) hf)
  rw [show j+i=u+2 by omega,one_mul,Nat.cast_one,Nat.cast_ofNat] at hh
  rw [G_swap (3*2^i),← sub_eq_add_neg,one_mul,twoDelta]
  convert! hh using 1
  ring

lemma dy_interior {u p : ℕ} (hp : p.Prime) (hf : 3*2^u < p) :
    interior 2 u 3 p ≡ ∑ i ∈ range (u+1), (2:ℤ)^(i+1)*twoDelta p (i+1) (u-i+1)
      [ZMOD (2:ℤ)^(u+2)] := by
  rw [interior,prime_anti hp (fun f g => inner 2 u (3*g) f),mul_one,inner,inner,
    ← sum_range_reflect (fun k => G (3*2^(u-k+1)) (p*2^(k+1))),← sum_add_distrib]
  apply Int.ModEq.sum
  intro i hi
  rw [mem_range] at hi
  rw [Nat.add_sub_cancel,show u-(u-i)=i by omega]
  exact dy_pair (by omega) (by omega) (by omega) hf

