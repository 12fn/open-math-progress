import Tree
import Growth
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

namespace A211384Partial
open OMA.S_oeis_a211384

theorem amplify_prime_value {d x : ℕ} (hx : 2 ≤ x) (hd : (a d).Prime) :
    a d * a x ≤ a ((2*d)*x) := by
  obtain ⟨p,hp,hxp,hp2⟩ := Nat.exists_prime_lt_and_le_two_mul x (by omega)
  have pick : ∃ u, x ≤ u ∧ u ≤ 2*x ∧ (a d).Coprime (a u) := by
    by_cases h : a d ∣ a (p-1)
    · refine ⟨p, by omega, hp2, hd.coprime_iff_not_dvd.mpr ?_⟩
      rw [prime_step hp (by omega : 3 ≤ p), Nat.dvd_add_right h]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hd.one_lt
    · exact ⟨p-1, by omega, by omega, hd.coprime_iff_not_dvd.mpr h⟩
  obtain ⟨u,hu,hux,hco⟩ := pick
  have dpos : 0 < d := by
    by_contra! he
    have h0 : d = 0 := by omega
    rw [h0, show a 0 = 0 by rfl] at hd
    exact Nat.not_prime_zero hd
  have hprod : a d * a u ∣ a (d*u) :=
    hco.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right _ _)) (term_dvd (dvd_mul_left _ _))
  calc
    a d * a x ≤ a d * a u := Nat.mul_le_mul_left _ (term_strict.monotone hu)
    _ ≤ a (d*u) := Nat.le_of_dvd (term_pos (Nat.mul_pos dpos (by omega))) hprod
    _ ≤ a ((2*d)*x) := term_strict.monotone (by nlinarith)

set_option maxRecDepth 50000 in
theorem value_at_541 : a 541 = 1871251201 := by
  rw [← ValueTree.compute_spec 10 541 (by decide) (by decide : 541 ≤ 541)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_at_541 : (a 541).Prime := by
  rw [value_at_541]
  norm_num1

theorem cubic_scale {x : ℕ} (hx : 2 ≤ x) :
    1082^3 * a x ≤ a (1082*x) := by
  have h := amplify_prime_value hx prime_at_541
  rw [value_at_541] at h
  exact le_trans (Nat.mul_le_mul_right _ (by decide : 1082^3 ≤ 1871251201)) h

end A211384Partial
