import D5Large
namespace RieselBatch

theorem digit_split {k T U b L R a : ℕ}
    (ht : ∃ e : ℕ, T = 2^e) (hu : ∃ e : ℕ, U = 2^e)
    (hc : Nat.Coprime T k) (hdiv : T^2 ∣ U)
    (hk : 0<k) (hb : 0<b) (ha : 0<a) (h₀ : b*a<k*U)
    (hg : Gap (a^2+T*U*(b*a)) (T*U*(k*U)) b)
    (hs : (4*L^3*k^(2*L+3))^5<T^7) (hl : k^(2*L)*U<T^L)
    (hs' : (R+2)*k^(2*R+3)<T) (hl' : (k^(2*R)*U)^5<T^(7*R)) : False := by
  have ht0 : 0<T := by obtain ⟨e,rfl⟩ := ht; positivity
  have hu0 : 0<U := by obtain ⟨e,rfl⟩ := hu; positivity
  by_cases hsmall : b^5≤T
  · apply digit_run ht0 hu0 hdiv hk hb hg _ hl
    by_contra! hn
    have hlt : (4*L^3*k^(2*L+3)*b^3)^5 < (T^2)^5 := calc
      _ = (4*L^3*k^(2*L+3))^5*(b^5)^3 := by
        rw [mul_pow,← pow_mul,← pow_mul,show 3*5=5*3 by decide]
      _ ≤ (4*L^3*k^(2*L+3))^5*T^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsmall _)
      _ < T^7*T^3 := Nat.mul_lt_mul_of_pos_right hs (by positivity)
      _ = _ := by rw [← pow_add,← pow_mul]
    exact hlt.not_ge (Nat.pow_le_pow_left hn _)
  · apply digit_large k T U b R a ht hu hk hb ha h₀ hg hs' hc
    by_contra! hn
    apply hl'.not_ge
    calc
      _ = (T^5*T^2)^R := by rw [← pow_add,← pow_mul]
      _ ≤ (T^5*(b^5)^2)^R := Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : T≤b^5) 2)) _
      _ = ((T*b^2)^R)^5 := by
        rw [← pow_mul (T*b^2),mul_comm R, pow_mul (T*b^2),mul_pow T (b^2) 5,
          ← pow_mul b,← pow_mul b,show 5*2=2*5 by decide]
      _ ≤ _ := Nat.pow_le_pow_left hn _

end RieselBatch
#print axioms RieselBatch.digit_split
