import Quotient
import Mathlib.NumberTheory.PrimesCongruentOne

namespace A211384Partial
open OMA.S_oeis_a211384

/-- No fixed prefix of the divisor terms can supply a common factor with
the required modulus at every prime square. -/
theorem prime_squares_avoiding_prefix (B T : ℕ) :
    ∃ p > T, p.Prime ∧ ∀ d, 0 < d → d ≤ B →
      a d ∣ a (p^2-1) ∧ (a p).Coprime (a d) ∧
      a (p^2-1)+1 ≡ a p [MOD a d] := by
  obtain ⟨p,hp,hpT,hmod⟩ := Nat.exists_prime_gt_modEq_one (max T 2)
    (Nat.factorial_ne_zero B)
  have hfac : B.factorial ∣ p-1 := (Nat.modEq_iff_dvd' hp.pos).mp hmod.symm
  have hstep := prime_step hp (by omega : 3 ≤ p)
  refine ⟨p, by omega, hp, ?_⟩
  intro d hd hB
  have hidx := dvd_trans (Nat.dvd_factorial hd hB) hfac
  have hsq : p-1 ∣ p^2-1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 2
  have hprev := term_dvd hidx
  have hterm := term_dvd (dvd_trans hidx hsq)
  refine ⟨hterm, ?_, ?_⟩
  · rw [hstep]
    apply Nat.Coprime.of_dvd_right hprev
    simp
  · rw [hstep]
    exact (hterm.modEq_zero_nat.trans hprev.zero_modEq_nat).add_right 1

end A211384Partial
