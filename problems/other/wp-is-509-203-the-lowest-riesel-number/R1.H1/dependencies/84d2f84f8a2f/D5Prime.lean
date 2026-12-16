import D5Cases
namespace RieselBatch

theorem digit_prime (m s j T U k L R : ℕ) (hm : 2 ≤ m) (ho : m%2=1)
    (hmod : (m+1)%3=2) (hnc : ∀ z : ℕ, m+1 ≠ z^3)
    (ht : ∃ e : ℕ, T = 2^e) (hu : ∃ e : ℕ, U = 2^e)
    (hk : 0<k) (h4 : 4*k<T)
    (hf : T*U = 2^(j+2)) (hM : m+1 = (T*U)^3*(k*U))
    (hc : Nat.Coprime T k) (hdiv : T^2 ∣ U)
    (hs : (4*L^3*k^(2*L+3))^5<T^7) (hl : k^(2*L)*U<T^L)
    (hs' : (R+2)*k^(2*R+3)<T) (hl' : (k^(2*R)*U)^5<T^(7*R))
    (hz : loop m s j=0) : m.Prime := by
  by_contra hn
  obtain ⟨p,q,a,hp,hpq,hmq,h⟩ := trace_factor m s j hm ho hz hn
  rw [← hf] at h
  have hu0 : 0<U := by obtain ⟨e,rfl⟩ := hu; positivity
  have h4' : 4*(k*U)<T*U := by rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right h4 hu0
  obtain ⟨b,d,ha,hb,hd,hba,hr⟩ := factor_digits m _ _ _ _ _ (by positivity) h4'
    hp hpq hmq hmod hnc hM h
  rw [mul_comm a b] at hba
  apply digit_split ht hu hc hdiv hk hb ha (by omega : b*a<k*U) _ hs hl hs' hl'
  rw [hba,mul_add,add_comm (T*U*(b*a)),gap_cancel]
  exact hr.imp Eq.symm id

end RieselBatch
#print axioms RieselBatch.digit_prime
