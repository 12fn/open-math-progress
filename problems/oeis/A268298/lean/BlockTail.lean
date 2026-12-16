import TinySum
open Finset OMA.S_oeis_a268298
namespace A268298

def above (t b f g : ℕ) : ℤ := if min (t*g) f ≤ b then 0 else G (t*g) f

def chain (r u v : ℕ) : ℤ :=
  ∑ j ∈ range (r+1), G (v*2^(r-j)) (u*2^j)

lemma above_bound {k M b : ℕ} (h3 : ¬3 ∣ M) (hb : 9*b^2 ≤ 3^(k+1)*M)
    (he : a (3^k*M)=1) :
    |∑ z ∈ M.divisorsAntidiagonal, above (3^(k+1)) b z.1 z.2| ≤ tailMass (3^(k+1)*M) b := by
  have ht : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hM : 0 < M := by omega
  have hs := residual (k:=k) hM h3
  have hh := tailBound h3 ht (dvd_pow_self 3 (by omega : k+1 ≠ 0)) hb
  have h : (∑ z ∈ M.divisorsAntidiagonal, above (3^(k+1)) b z.1 z.2) +
      (∑ z ∈ M.divisorsAntidiagonal, if min (3^(k+1)*z.2) z.1 ≤ b then
        G (3^(k+1)*z.2) z.1 else 0) = a (3^k*M)-1 := by
    rw [hs,← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    rw [above]
    split <;> ring
  rw [he,sub_self] at h
  rw [eq_neg_of_add_eq_zero_left h,abs_neg]
  exact hh

lemma chain_cut {t f g r b : ℕ} (h : 2^r*min (t*g) f ≤ b ∨ b < min (t*g) f) :
    (∑ j ∈ range (r+1), above t b (f*2^j) (g*2^(r-j))) =
      if b < min (t*g) f then chain r f (t*g) else 0 := by
  split
  next h' =>
    apply sum_congr rfl
    intro j _
    rw [above,← mul_assoc t,if_neg]
    have h1 := Nat.le_mul_of_pos_right (t*g) (by positivity : 0 < 2^(r-j))
    have h2 := Nat.le_mul_of_pos_right f (by positivity : 0 < 2^j)
    omega
  next h' =>
    have h0 := h.resolve_right h'
    apply sum_eq_zero
    intro j hj
    rw [above,← mul_assoc t,if_pos]
    have hj' := mem_range.mp hj
    rw [mul_min,mul_comm _ (t*g),mul_comm _ f] at h0
    have h1 := Nat.mul_le_mul_left (t*g) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r-j ≤ r))
    have h2 := Nat.mul_le_mul_left f (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j ≤ r))
    omega
