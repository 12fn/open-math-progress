import D5Step
namespace RieselBatch

def SmallDigit (k T E b j : ℕ) := 4*j^3*k^3*E*b^3 < T^2

theorem digit_first {k T b i a u D E : ℕ} (hk : 0<k) (hu : 0<u)
    (h : SecondDigit k T b i a u D)
    (hs : SmallDigit k T E b (i+1))
    (hg : Gap (a^2+T*u*(b*a)) (T*u*(k*u)) (E*b)) :
    ∃ v, 0<v ∧ k*u=b*a+v ∧ Gap (a^2) (T*u*v) (E*b) := by
  have hlt : b*a < k*u := by
    by_contra! hn
    have ha : a^2 ≤ E*b := by
      have := Nat.mul_le_mul_left (T*u) hn
      unfold Gap at hg
      omega
    have hj : T ≤ (i+1)*b*a := by
      have hd : 0<D := by
        have hpos : 0<T*D := by rw [← h.1]; positivity
        exact Nat.pos_of_mul_pos_left hpos
      calc
        _ ≤ T*D := Nat.le_mul_of_pos_right T hd
        _ = k*u+i*b*a := h.1.symm
        _ ≤ b*a+i*b*a := Nat.add_le_add_right hn _
        _ = _ := by ring
    apply (not_le_of_gt hs)
    calc
      T^2 ≤ ((i+1)*b*a)^2 := Nat.pow_le_pow_left hj 2
      _ = (i+1)^2*b^2*a^2 := by ring
      _ ≤ (i+1)^2*b^2*(E*b) := Nat.mul_le_mul_left _ ha
      _ = (i+1)^2*E*b^3 := by ring
      _ ≤ 4*(i+1)^3*k^3*E*b^3 := by
        have := Nat.pow_le_pow_right (show 0 < i+1 by omega) (by decide : 2 ≤ 3)
        have : (i+1)^2 ≤ 4*(i+1)^3*k^3 := by
          exact this.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<4)).trans
            (Nat.le_mul_of_pos_right _ (by positivity)))
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hlt.le
  refine ⟨v,by omega,hv,?_⟩
  rw [hv,mul_add,add_comm (T*u*(b*a)),gap_cancel] at hg
  exact hg

end RieselBatch
#print axioms RieselBatch.digit_first
