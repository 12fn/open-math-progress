import DyLowFinish
open Finset OMA.S_oeis_a268298
namespace A268298


lemma dy_first_two {p s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hs : s ≤ 2) : a (p*2^(2*s)) ≠ 1 := by
  by_cases hs0 : s=0
  · subst s
    simpa using prime_cofactor hp hp3 0
  have h4 : 4 ∣ 2^(2*s) := pow_dvd_pow 2 (by omega : 2 ≤ 2*s)
  have h3 : ¬3 ∣ p*2^(2*s) := by
    rw [Nat.prime_three.dvd_mul]
    exact not_or.mpr ⟨fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm,
      fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)⟩
  by_cases hb : 3*2^(2*s)<p
  · simpa [mul_comm] using large_even_four (k:=0) hp (by positivity) h4 (by rwa [mul_comm]) hb
  have hl := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2*s ≤ 4)
  have hh := Nat.mul_le_mul (by omega : p≤48) hl
  have hp0 := hp.pos
  intro he
  obtain ⟨k,hk⟩ := (checked_prefix (by positivity) (by omega : p*2^(2*s) ≤ 1000)).mp he
  have hd : 2 ∣ 3^k := hk ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : 2*s≠0)) p
  exact (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd)

theorem dy_seven {p : ℕ} (hp : p.Prime) (hp8 : p%8=7) (s : ℕ) :
    a (p*2^(2*s)) ≠ 1 := by
  have hp3 : p≠3 := by omega
  have h3 : ¬3 ∣ p*2^(2*s) := by
    rw [Nat.prime_three.dvd_mul]
    exact not_or.mpr ⟨fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm,
      fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)⟩
  by_cases hs : s ≤ 2
  · exact dy_first_two hp hp3 hs
  by_cases hl : 24*p ≤ 2^(2*s)
  · exact prime_dyad hp hl
  by_cases hu : 3*p ≤ 2^(2*s)+1
  · by_cases hs3 : s=3
    · subst s
      have hp7 : p=7 := by norm_num at hu h3;omega
      subst p
      exact dy_few hp (by decide) (by decide) dy_few_calc.2.2
    exact dy_low_exclusion hp hp8 (by omega) (by omega) hu h3
  exact dy_middle_exclusion hp (by omega) (by omega) (by omega) h3

