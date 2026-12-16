import DescDiv
namespace RieselBatch

def Gap (x y e : ℕ) := x+e=y ∨ x=y+e

theorem gap_mul {x y e : ℕ} (k : ℕ) (h : Gap x y e) : Gap (k*x) (k*y) (k*e) := by
  unfold Gap at *
  rw [← mul_add, ← mul_add]
  exact h.imp (congrArg (k*·)) (congrArg (k*·))

theorem gap_cancel {x y e z : ℕ} : Gap (x+z) (y+z) e ↔ Gap x y e := by
  unfold Gap
  rw [add_right_comm x z e,add_right_comm y z e]
  omega

theorem desc_first (k T E a b u : ℕ)
    (hk : 0<k) (ha : 0<a) (hu : 0<u) (ht : 2*k*E<T)
    (h : Gap (a^2+T*u*(b*a)) (T*u*(k*u)) (E*b)) :
    ∃ v, k*u=b*a+v ∧ Gap (a^2) (T*u*v) (E*b) := by
  have hle : b*a ≤ k*u := by
    by_contra! hn
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hn.le
    have hc0 : 0 < c := by omega
    rw [hc,mul_add] at h
    unfold Gap at h
    have h1 : T*(u*c) ≤ E*b := by rw [← mul_assoc]; omega
    have h2 : b ≤ 2*k*(u*c) := calc
      _ ≤ b*a := Nat.le_mul_of_pos_right _ ha
      _ = k*u+c := hc
      _ ≤ k*u*c+k*u*c := Nat.add_le_add (Nat.le_mul_of_pos_right _ hc0)
        (Nat.le_mul_of_pos_left _ (by positivity))
      _ = _ := by ring
    have h3 := (h1.trans (Nat.mul_le_mul_left E h2))
    rw [← mul_assoc E,show E*(2*k)=2*k*E by ring] at h3
    exact (Nat.mul_lt_mul_of_pos_right ht (by positivity)).not_ge h3
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨v,hv,?_⟩
  rw [hv,mul_add,add_comm (T*u*(b*a)),gap_cancel] at h
  exact h

theorem desc_second (k T E a b u v : ℕ) (hk : 0<k) (ha : 0<a) (hb : 0<b)
    (ht : 2*k^2*E<T) (hv : k*u=b*a+v) (h : Gap (a^2) (T*u*v) (E*b)) :
    ∃ A, k*a=T*b*v+A ∧ Gap (A^2+T*v*(b*A)) (T*v*(k*v)) (k^2*E*b) := by
  have h0 := gap_mul k h
  rw [show k*a^2=k*a*a by ring,
      show k*(T*u*v)=T*b*v*a+T*v^2 by
        rw [show k*(T*u*v)=T*(k*u)*v by ring,hv]; ring] at h0
  have hle : T*b*v ≤ k*a := by
    by_contra! hn
    have hv0 : 0<v := by by_contra! hz; rw [show v=0 by omega,mul_zero] at hn; omega
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hn.le
    have hc0 : 0<c := by omega
    rw [hc,add_mul] at h0
    unfold Gap at h0
    have h1 : c*a ≤ k*(E*b) := by omega
    apply (Nat.mul_lt_mul_of_pos_right ht hb).not_ge
    calc
      T*b ≤ T*b*v := Nat.le_mul_of_pos_right _ hv0
      _ = k*a+c := hc
      _ ≤ k*a*c+k*a*c := Nat.add_le_add (Nat.le_mul_of_pos_right _ hc0)
        (Nat.le_mul_of_pos_left _ (by positivity))
      _ = 2*k*(c*a) := by ring
      _ ≤ 2*k*(k*(E*b)) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  obtain ⟨A,hA⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨A,hA,?_⟩
  rw [hA,add_mul,add_comm (T*b*v*a),add_comm (T*b*v*a),gap_cancel] at h0
  have h2 := gap_mul k h0
  rw [show k*(A*a)=A*(k*a) by ring,hA] at h2
  convert h2 using 1 <;> ring

end RieselBatch
#print axioms RieselBatch.desc_first
#print axioms RieselBatch.desc_second
