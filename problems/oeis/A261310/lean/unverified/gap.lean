
theorem counts_le {b t : ℕ} (ht : b+1 ≤ t) : G b t ≤ K b t ∧ K b t ≤ t-(b+1) := by
  induction t, ht using Nat.le_induction with
  | base => simp [G,K]
  | succ t ht ih =>
    have := mono_L b ht
    have := jmono ht
    have hb : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
    unfold K G at *
    rw [L,J]
    split_ifs <;> omega

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem scale_general {j W : ℕ} (hc : cost b n ≤ (12*j+31)*B b)
    (hs : 12*(W*(12*j+31))^2 ≤ X b) : W * cost b n ≤ X b := by
  have hb : 10 ≤ X b := by have := h.pos; unfold X; omega
  apply (Nat.mul_le_mul_left W hc).trans
  rw [← mul_assoc]
  have hsq : B b ^ 2 ≤ 12 * X b :=
    by rw [sq]; exact (Nat.sqrt_le _).trans (by omega)
  have hh := Nat.mul_le_mul hs hsq
  by_contra! hbad
  nlinarith only [hh, Nat.mul_lt_mul_of_lt_of_lt hbad hbad]

theorem log_bound {j : ℕ} (hgj : G b n ≤ j) (hc : cost b n ≤ (12*j+31)*B b) :
    Nat.log 2 (X b) < 324*j.sqrt+336 := by
  let s := j.sqrt
  have h1 : X b < 12*(2^(160*(s+1))*(12*j+31))^2 := by
    by_contra! hh
    rw [show 2^(160*(s+1)) = (65536:ℕ)^(5*(2*(s+1))) by
      rw [show 160*(s+1) = 16*(5*(2*(s+1))) by omega,pow_mul]; rfl] at hh
    have hh' := h.absolute_quadratic (le_refl 65536) (h.scale_general hc hh)
    have hs : j < (s+1)*(s+1) := Nat.lt_succ_sqrt j
    nlinarith only [hh',hs,hgj]
  have h2 : 12*j+31 ≤ 2^(2*s+6) := by
    have hs : j < (s+1)*(s+1) := Nat.lt_succ_sqrt j
    have hu := Nat.mul_le_mul (Nat.lt_two_pow_self (n := s)) (Nat.lt_two_pow_self (n := s))
    rw [pow_add, two_mul, pow_add]
    nlinarith only [hs,hu,Nat.one_le_pow s 2 (by decide),Nat.zero_le j]
  have h3 : X b < 2^(324*s+336) := by
    apply h1.trans_le
    calc
      _ ≤ 2^4*(2^(160*(s+1))*2^(2*s+6))^2 := Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h2) 2)
      _ = _ := by rw [← pow_add,← pow_mul,← pow_add]; congr 1; omega
  by_contra! hbad
  exact not_le_of_gt h3 (Nat.pow_le_of_le_log (show X b ≠ 0 by unfold X; omega) hbad)


theorem unconditional_spacing :
    Nat.log 2 (X b) < 324*(n-(b+1)).sqrt + 336 := by
  obtain ⟨hg,hk⟩ := counts_le h.lt
  apply h.log_bound (hg.trans hk)
  have hB : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
  unfold cost
  nlinarith only [hB,Nat.mul_le_mul_right (B b) hk,
    Nat.mul_le_mul_left (n-(b+1)) hB]

theorem exceptional_spacing (hc : ¬ (X n).Prime) :
    Nat.log 2 (X b) < 324*(K b n).sqrt+336 :=
  h.log_bound (counts_le h.lt).1 (h.cost_bound hc)

end Cycle

