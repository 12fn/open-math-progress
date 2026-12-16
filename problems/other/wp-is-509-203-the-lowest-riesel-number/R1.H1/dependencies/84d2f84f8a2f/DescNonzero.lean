import DescMatrix
namespace RieselBatch

theorem factor_nonzero (k T U b j a u P R C K : ℕ)
    (hc : 0<C) (hf : k^j = C*K) (hK : Nat.Coprime T K)
    (ht : ∃ e : ℕ, T = 2^e) (hu : ∃ e : ℕ, U = 2^e)
    (hk : 0<k) (hj : 0<j) (hsmall : k^(2*j+1)*((j+2)*C)<T)
    (h : DescInv k T U b j a u P R) (hp : T ≤ P) (hr : T ≤ R ∨ 0<u) :
    0<a ∧ 0<u := by
  have he := h.eqn
  constructor
  · by_contra! hz
    rw [show a=0 by omega,mul_zero,add_zero,mul_comm k P,mul_assoc] at he
    apply unit_divisor_bound T U P (k^(2*j+1)) C K hK ht hu (by positivity)
      (by positivity) hp _ (hf ▸ h.pc : P ≡ C*K [MOD T]) ⟨_,he⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))) hsmall
  · by_contra! hz
    rw [show u=0 by omega,mul_zero,zero_add,mul_assoc] at he
    apply unit_divisor_bound T U R (k^(2*j+1)) (j*C) K hK ht hu (by positivity)
      (by positivity) (by omega) _ (by rw [mul_assoc, ← hf]; exact h.rc) ⟨_,he⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))) hsmall

theorem desc_nonzero (k T U b j a u P R : ℕ)
    (ht : ∃ e : ℕ, T = 2^e) (hu : ∃ e : ℕ, U = 2^e)
    (hk : 0<k) (hj : 0<j) (hs : (j+2)*k^(3*j+3)<T)
    (h : DescInv k T U b j a u P R) (hp : T ≤ P) (hr : T ≤ R ∨ 0<u) :
    0<a ∧ 0<u := by
  have hsmall : k^(2*j+1)*((j+2)*k^j) < T := calc
    _ = (j+2)*k^(3*j+1) := by rw [mul_left_comm, ← pow_add,show 2*j+1+j=3*j+1 by omega]
    _ ≤ (j+2)*k^(3*j+3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by omega))
    _ < _ := hs
  exact factor_nonzero k T U b j a u P R (k^j) 1 (by positivity) (by simp)
    (Nat.coprime_one_right T) ht hu hk hj hsmall h hp hr

theorem odd_nonzero (k T U b j a u P R : ℕ) (hc : Nat.Coprime T k)
    (ht : ∃ e : ℕ, T = 2^e) (hu : ∃ e : ℕ, U = 2^e)
    (hk : 0<k) (hj : 0<j) (hs : (j+2)*k^(2*j+3)<T)
    (h : DescInv k T U b j a u P R) (hp : T ≤ P) (hr : T ≤ R ∨ 0<u) :
    0<a ∧ 0<u := by
  apply factor_nonzero k T U b j a u P R 1 (k^j) (by decide) (by simp)
    (hc.pow_right j) ht hu hk hj _ h hp hr
  rw [mul_one,mul_comm]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by omega))) hs

theorem desc_shrink (k T b a u A v : ℕ) (hb : 0<b)
    (hv : k*u=b*a+v) (hA : k*a=T*b*v+A) : T*v ≤ k^2*u := calc
  _ ≤ T*v*b := Nat.le_mul_of_pos_right _ hb
  _ = T*b*v := by ring
  _ ≤ k*a := by omega
  _ ≤ k*(b*a) := Nat.mul_le_mul_left k (Nat.le_mul_of_pos_left _ hb)
  _ ≤ k*(k*u) := Nat.mul_le_mul_left k (by omega)
  _ = _ := by ring

end RieselBatch
#print axioms RieselBatch.desc_nonzero
#print axioms RieselBatch.desc_shrink
#print axioms RieselBatch.factor_nonzero
#print axioms RieselBatch.odd_nonzero
