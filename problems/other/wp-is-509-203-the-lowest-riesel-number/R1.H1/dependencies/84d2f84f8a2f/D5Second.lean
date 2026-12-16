import D5Exclude
namespace RieselBatch

theorem digit_second {k T b i a u D E v : ℕ} (hk : 0<k) (ht : 0<T)
    (hb : 0<b) (hv0 : 0<v) (h : SecondDigit k T b i a u D)
    (hs : SmallDigit k T E b (i+1))
    (hv : k*u=b*a+v) (hg : Gap (a^2) (T*u*v) (E*b)) :
    ∃ A, 0<A ∧ k*a=T*b*v+A ∧
      Gap (A^2+T*v*(b*A)) (T*v*(k*v)) (k^2*E*b) := by
  have h0 := gap_mul k hg
  rw [show k*a^2=k*a*a by ring,
      show k*(T*u*v)=T*b*v*a+T*v^2 by
        rw [show k*(T*u*v)=T*(k*u)*v by ring,hv]; ring] at h0
  have hlt : T*b*v < k*a := by
    by_contra! hn
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hn
    have hpos : 0<T*v^2 := by positivity
    have he : c*a+T*v^2=k*(E*b) := by
      rw [hc,add_mul] at h0
      unfold Gap at h0
      omega
    have hd : v+(i+1)*b*a=T*D := by rw [← h.1,hv]; ring
    obtain ⟨h1,h2⟩ := second_digit_bounds hk ht hb (by omega) hv0 hs hc.symm he
    exact digit_exclude hk ht hb hv0 hd h.2 hc.symm h1 h2
  obtain ⟨A,hA⟩ := Nat.exists_eq_add_of_le hlt.le
  refine ⟨A,by omega,hA,?_⟩
  rw [hA,add_mul,add_comm (T*b*v*a),add_comm (T*b*v*a),gap_cancel] at h0
  have h2 := gap_mul k h0
  rw [show k*(A*a)=A*(k*a) by ring,hA] at h2
  convert h2 using 1 <;> ring

theorem digit_contract {k T b a u A v : ℕ} (hv : k*u=b*a+v) (hA : k*a=T*b*v+A) :
    (T*b^2)*v ≤ k^2*u := calc
  _ = b*(T*b*v) := by ring
  _ ≤ b*(k*a) := Nat.mul_le_mul_left b (by omega)
  _ = k*(b*a) := by ring
  _ ≤ k*(k*u) := Nat.mul_le_mul_left k (by omega)
  _ = _ := by ring

end RieselBatch
#print axioms RieselBatch.digit_second
#print axioms RieselBatch.digit_contract
