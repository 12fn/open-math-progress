import D5Second
namespace RieselBatch

theorem digit_run {k T U b L a₀ : ℕ} (ht : 0<T) (hu : 0<U)
    (hdiv : T^2 ∣ U) (hk : 0<k) (hb : 0<b)
    (hg₀ : Gap (a₀^2+T*U*(b*a₀)) (T*U*(k*U)) b)
    (hs : 4*L^3*k^(2*L+3)*b^3<T^2)
    (hl : k^(2*L)*U<T^L) : False := by
  have reach (i : ℕ) (hi : i ≤ L) :
      ∃ a u D, SecondDigit k T b i a u D ∧ 0<u ∧
        Gap (a^2+T*u*(b*a)) (T*u*(k*u)) (k^(2*i)*b) ∧ T^i*u ≤ k^(2*i)*U := by
    induction i with
    | zero =>
      obtain ⟨D,hD⟩ := digit_start (k:=k) (b:=b) (a:=a₀) hdiv
      exact ⟨a₀,U,D,hD,hu,by simpa using hg₀,by simp⟩
    | succ i ih =>
      obtain ⟨a,u,D,h,hu',hg,hsize⟩ := ih (by omega)
      have hs' : SmallDigit k T (k^(2*i)) b (i+1) := by
        unfold SmallDigit
        apply lt_of_le_of_lt _ hs
        rw [mul_assoc (4*(i+1)^3) (k^3), ← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)) (Nat.pow_le_pow_right hk (by omega)))
      obtain ⟨v,hv0,hv,hg'⟩ := digit_first hk hu' h hs' hg
      obtain ⟨A,_,hA,hg''⟩ := digit_second hk ht hb hv0 h hs' hv hg'
      obtain ⟨D',hD⟩ := digit_step ht h hv hA
      rw [← pow_add,show 2+2*i=2*(i+1) by omega] at hg''
      refine ⟨A,v,D',hD,hv0,hg'',?_⟩
      calc
        _ = T^i*(T*v) := by rw [pow_succ,mul_assoc]
        _ ≤ T^i*(k^2*u) := Nat.mul_le_mul_left _ (desc_shrink k T b a u A v hb hv hA)
        _ = k^2*(T^i*u) := by ring
        _ ≤ k^2*(k^(2*i)*U) := Nat.mul_le_mul_left _ hsize
        _ = _ := by rw [← mul_assoc, ← pow_add,show 2+2*i=2*(i+1) by omega]
  obtain ⟨_,u,_,_,hu',_,hsize⟩ := reach L le_rfl
  exact hl.not_ge ((Nat.le_mul_of_pos_right _ hu').trans hsize)

end RieselBatch
#print axioms RieselBatch.digit_run
