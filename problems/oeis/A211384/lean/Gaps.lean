import Quotient

namespace A211384Partial
open OMA.S_oeis_a211384

theorem gap_le_lcm {n : ℕ} (hn : 3 ≤ n) :
    a n - a (n-1) ≤ n.properDivisors.lcm a := by
  rw [recurrence n hn, Nat.add_mul, one_mul]
  have := Nat.div_mul_le_self (a (n-1)) (n.properDivisors.lcm a)
  omega

theorem positive_gap {n : ℕ} (hn : 0 < n) : 0 < a n - a (n-1) :=
  Nat.sub_pos_of_lt (term_strict (by omega))

/-- A positive number at most the modulus is determined by its residue. -/
private theorem positive_repr {u v m : ℕ} (hgu : 0 < u) (hu : u ≤ m) (hv : 0 < v)
    (he : u ≡ v [MOD m]) : u = (v-1) % m + 1 := by
  have hp : 1 + (u-1) ≡ 1 + (v-1) [MOD m] := by
    simpa only [show 1+(u-1)=u by omega, show 1+(v-1)=v by omega] using he
  have hr := Nat.ModEq.add_left_cancel' 1 hp
  change (u-1)%m = (v-1)%m at hr
  rw [Nat.mod_eq_of_lt (by omega)] at hr
  omega

theorem square_gap {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    a (p^2) - a (p^2-1) =
      (a (p^2-1) / a (p-1) - 1) % a p + 1 := by
  let C := a (p^2-1)
  let g := a (p^2) - C
  let t := C / a (p-1)
  have hsq : 3 ≤ p^2 := by nlinarith
  have hgt := term_strict (show p^2-1 < p^2 by omega)
  have hcg : C+g = a (p^2) := by dsimp [C,g]; omega
  have hdiv : a (p-1) ∣ C := by
    apply term_dvd
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 2
  have hmul : t*a (p-1) = C := Nat.div_mul_cancel hdiv
  have hgt' : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro ht
    rw [ht, zero_mul] at hmul
    have := term_pos (n := p^2-1) (by omega)
    dsimp [C] at hmul
    omega
  have hmod : g ≡ t [MOD a p] := by
    apply Nat.ModEq.add_left_cancel' C
    have hz : a p ∣ C+g := hcg ▸ term_dvd (dvd_pow_self p (by decide : 2 ≠ 0))
    have ht' : t*a p = C+t := by rw [prime_step hp h3, Nat.mul_succ, hmul]
    exact hz.modEq_zero_nat.trans (ht' ▸ (dvd_mul_left (a p) t).zero_modEq_nat)
  apply positive_repr (positive_gap (by omega : 0 < p^2)) _ hgt' hmod
  have hh := gap_le_lcm hsq
  rw [prime_power_lcm (k := 1) hp, pow_one] at hh
  exact hh

end A211384Partial
