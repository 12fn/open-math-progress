import DescRun
namespace RieselBatch

theorem desc_prime_general (m s j T U k L : ℕ) (hm : 2 ≤ m) (ho : m%2=1)
    (hmod : (m+1)%3=2) (hnc : ∀ z : ℕ, m+1 ≠ z^3)
    (ht : ∃ e : ℕ, T = 2^e) (hu : ∃ e : ℕ, U = 2^e)
    (hk : 0<k) (h4 : 4*k<T)
    (hf : T*U = 2^(j+2)) (hM : m+1 = (T*U)^3*(k*U))
    (hs : (L+2)*k^(2*L+3)<T)
    (he : (L+2)*k^(3*L+3)<T ∨ Nat.Coprime T k) (hl : k^(2*L)*U<T^L)
    (hz : loop m s j=0) : m.Prime := by
  by_contra hn
  obtain ⟨p,q,a,hp,hpq,hmq,h⟩ := trace_factor m s j hm ho hz hn
  rw [← hf] at h
  have hu0 : 0<U := by obtain ⟨e,rfl⟩ := hu; positivity
  have h4' : 4*(k*U)<T*U := by rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right h4 hu0
  obtain ⟨b,d,ha,hb,hd,hc,hr⟩ := factor_digits m _ _ _ _ _ (by positivity) h4'
    hp hpq hmq hmod hnc hM h
  rw [mul_comm a b] at hc
  apply desc_run_general k T U b L a ht hu hk hb ha (by omega) _ hs he hl
  rw [hc,mul_add,add_comm (T*U*(b*a)),gap_cancel]
  exact hr.imp Eq.symm id

theorem desc_prime (m s j T U k L : ℕ) (hm : 2 ≤ m) (ho : m%2=1)
    (hmod : (m+1)%3=2) (hnc : ∀ z : ℕ, m+1 ≠ z^3)
    (ht : ∃ e : ℕ, T = 2^e) (hu : ∃ e : ℕ, U = 2^e)
    (hk : 0<k) (h4 : 4*k<T)
    (hf : T*U = 2^(j+2)) (hM : m+1 = (T*U)^3*(k*U))
    (hs : (L+2)*k^(3*L+3)<T) (hl : k^(2*L)*U<T^L)
    (hz : loop m s j=0) : m.Prime := by
  apply desc_prime_general m s j T U k L hm ho hmod hnc ht hu hk h4 hf hM _ (.inl hs) hl hz
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by omega))) hs

def quarter (n : ℕ) := n/4+4999

theorem desc_sizes (k t u : ℕ) (hk : k < 509203) (ht : 20001 ≤ t)
    (hu : u ≤ 6000000) :
    4*k < 2^t ∧ (320+2)*k^(3*320+3) < 2^t ∧ k^(2*320)*2^u < (2^t)^320 := by
  have hk' : k ≤ 2^19 := by omega
  refine ⟨?_,?_,?_⟩
  · have h : 2^22 ≤ (2:ℕ)^t := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · calc
      _ ≤ 2^9*(2^19)^(3*320+3) :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hk' _)
      _ < _ := by
        rw [← pow_mul,← pow_add]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
  · calc
      _ ≤ (2^19)^(2*320)*2^u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk' _)
      _ < _ := by
        rw [← pow_mul, ← pow_add, ← pow_mul]
        exact Nat.pow_lt_pow_right (by decide) (by omega)

end RieselBatch
#print axioms RieselBatch.desc_prime
#print axioms RieselBatch.desc_sizes
#print axioms RieselBatch.desc_prime_general
