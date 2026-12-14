import Obstruction
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace A211384Partial
open OMA.S_oeis_a211384

theorem term_pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h3 : 3 ≤ n
    · have hl : 0 < n.properDivisors.lcm a := by
        apply Nat.pos_of_ne_zero
        exact Finset.lcm_ne_zero_iff.mpr fun d hd =>
          (ih d (Nat.mem_properDivisors.mp hd).2 (Nat.pos_of_mem_properDivisors hd)).ne'
      rw [recurrence n h3]
      exact Nat.mul_pos (Nat.succ_pos _) hl
    · interval_cases n <;> decide

theorem term_strict : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hn : 2 ≤ n
  · have hl : 0 < (n+1).properDivisors.lcm a := by
      apply Nat.pos_of_ne_zero
      exact Finset.lcm_ne_zero_iff.mpr fun _ hd => (term_pos (Nat.pos_of_mem_properDivisors hd)).ne'
    rw [recurrence (n+1) (by omega), Nat.add_sub_cancel, mul_comm]
    exact Nat.lt_mul_div_succ _ hl
  · interval_cases n <;> decide

theorem multiple_lower (k d : ℕ) : k * a d ≤ a (k*d) := by
  by_cases hd : d = 0
  · simp [hd, show a 0 = 0 by rfl]
  induction k with
  | zero => simp
  | succ k ih =>
    have lt := term_strict (show k*d < (k+1)*d by rw [Nat.add_mul]; omega)
    obtain ⟨s, hs⟩ := term_dvd (dvd_mul_left d k)
    obtain ⟨t, ht⟩ := term_dvd (dvd_mul_left d (k+1))
    have st : s < t := by
      rw [hs, ht] at lt
      exact Nat.lt_of_mul_lt_mul_left lt
    calc
      (k+1)*a d = k*a d + a d := Nat.succ_mul k _
      _ ≤ a (k*d) + a d := Nat.add_le_add_right ih _
      _ = a d*(s+1) := by rw [hs, Nat.mul_succ]
      _ ≤ a d*t := Nat.mul_le_mul_left _ st
      _ = _ := ht.symm

theorem prime_step {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) : a p = a (p-1) + 1 := by
  rw [recurrence p h3, Nat.properDivisors_eq_singleton_one_iff_prime.mpr hp, Finset.lcm_singleton]
  simp [show a 1 = 1 by rfl]

theorem double_prime_lower {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) : 3 * a p ≤ a (2*p) := by
  have he : 2 ∣ p-1 := by
    have := hp.eq_two_or_odd
    rcases this with h | h
    · omega
    · omega
  have hdiv : 3 ∣ a (p-1) := term_dvd (d := 2) he
  have hcop : Nat.Coprime 3 (a p) := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
    rw [prime_step hp h3]
    omega
  have htwo : 3 ∣ a (2*p) := term_dvd (d := 2) (dvd_mul_right _ _)
  exact Nat.le_of_dvd (term_pos (by omega)) (hcop.mul_dvd_of_dvd_of_dvd htwo
    (term_dvd (dvd_mul_left p 2)))

end A211384Partial
