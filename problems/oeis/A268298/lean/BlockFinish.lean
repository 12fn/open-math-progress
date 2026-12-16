import BlockAll
open Finset OMA.S_oeis_a268298
namespace A268298

theorem high_dyadic {k M : ℕ} (h3 : ¬3 ∣ M) (hl : 1000 < 3^k*M)
    (h8 : 8 ∣ M) (h : M ≤ 16*3^(k+1)) (hz : 16 ∣ M ∨ M ≤ 8*3^(k+1)) :
    a (3^k*M) < 1 := by
  have hk : 2 ≤ k := by
    by_contra! hk
    interval_cases k <;> norm_num at * <;> omega
  have hM : 0 < M := Nat.pos_of_mul_pos_left (by omega : 0 < 3^k*M)
  obtain ⟨u,hu⟩ := h8
  have hu0 : 0 < u := by omega
  obtain ⟨s,L,ho,hs⟩ := Nat.exists_eq_two_pow_mul_odd hu0.ne'
  have he : M=L*2^(s+3) := by rw [hu,hs];ring
  have he' : M=8*(L*2^s) := by rw [he];ring
  have hd := dvd_pow_self 3 (by omega : k+1 ≠ 0)
  rw [he] at h3 ⊢
  apply dyadic_range ho h3 hk
  · have h1 : M ≠ 16*3^(k+1) := by
      intro hh
      apply h3
      rw [← he,hh]
      exact dvd_mul_of_dvd_right hd _
    omega
  intro h0
  rw [h0,pow_zero,mul_one] at he'
  have h1 : M ≠ 8*3^(k+1) := by
    intro hh
    apply h3
    rw [← he,hh]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨z,hz'⟩ := ho
  omega
#print axioms high_dyadic
