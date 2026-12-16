import DescMove
namespace RieselBatch

structure DescInv (k T U b i a u P R : ℕ) : Prop where
  pos : 0 < P
  big : T ≤ P ∨ b*a < k*u
  pc : P ≡ k^i [MOD T]
  rc : R ≡ i*k^i [MOD T]
  eqn : k^(2*i+1)*U = k*P*u + R*b*a

theorem desc_matrix (k T U b i a u P R A v : ℕ)
    (hk : 0<k) (hb : 0<b) (ht : 0<T)
    (h : DescInv k T U b i a u P R)
    (hv : k*u=b*a+v) (hA : k*a=T*b*v+A) :
    ∃ P' R', DescInv k T U b (i+1) A v P' R' ∧ T ≤ P' ∧ (T ≤ R' ∨ 0<v) := by
  let P' := k*P+T*(b^2*(P+R))
  let R' := k*(P+R)
  have hp := h.pos
  have ht' : T ≤ P' := by
    have := Nat.le_mul_of_pos_right T (show 0 < b^2*(P+R) by positivity)
    unfold P'
    omega
  refine ⟨P',R',⟨ht.trans_le ht',.inl ht',?_,?_,?_⟩,ht',?_⟩
  · have hz : T*(b^2*(P+R)) ≡ 0 [MOD T] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    rw [pow_succ']
    simpa only [add_zero] using (h.pc.mul_left k).add hz
  · have hh := (h.pc.add h.rc).mul_left k
    rw [show (i+1)*k^(i+1)=k*(k^i+i*k^i) by rw [pow_succ k i]; ring]
    exact hh
  · unfold P' R'
    calc
      _ = k^2*(k^(2*i+1)*U) := by rw [← mul_assoc, ← pow_add]; congr 2; omega
      _ = k*P*(k*(k*u)) + k*R*b*(k*a) := by rw [h.eqn]; ring
      _ = _ := by rw [hv,mul_add k (b*a) v, mul_left_comm k b,hA]; ring
  · rcases h.big with h|h
    · exact .inl (le_trans (by omega : T ≤ P+R) (Nat.le_mul_of_pos_left _ hk))
    · exact .inr (by omega)

end RieselBatch
#print axioms RieselBatch.desc_matrix
