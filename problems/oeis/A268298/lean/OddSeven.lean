import OddMiddle
open Finset OMA.S_oeis_a268298
namespace A268298

theorem dy_odd_seven {p : ℕ} (hp : p.Prime) (hp8 : p%8=7) (s : ℕ) :
    a (p*2^(2*s+1)) ≠ 1 := by
  have hp3 : p≠3 := by omega
  have h3 : ¬3 ∣ p*2^(2*s+1) := by
    rw [Nat.prime_three.dvd_mul]
    exact not_or.mpr ⟨fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm,
      fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)⟩
  by_cases hs : s ≤ 2
  · by_cases hs0 : s=0
    · subst s
      simpa [mul_comm] using double_prime hp (by omega)
    by_cases hb : 3*2^(2*s+1)<p
    · simpa [mul_comm] using large_even_four (k:=0) hp (by positivity)
        (pow_dvd_pow 2 (by omega : 2 ≤ 2*s+1)) (by rwa [mul_comm]) hb
    have h3p : ¬3 ∣ p := fun h => h3 (dvd_mul_of_dvd_left h _)
    have h5p : ¬5 ∣ p := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
    have hs1 : 1 ≤ s := by omega
    interval_cases s <;> norm_num at hb
    · exact odd_few_3_7 hp (by omega)
    exact odd_few_5_7 hp (by by_cases h : p≤55 <;> by_cases hh : p≤87 <;> omega)
  by_cases hl : 24*p ≤ 2^(2*s+1)
  · exact prime_dyad hp hl
  by_cases hu : 3*p ≤ 2^(2*s+1)+1
  · exact dy_odd_low hp hp8 (by omega) (by omega) hu h3
  exact dy_middle_odd_exclusion hp hp8 (by omega) (by omega) h3

theorem dy_all_seven {p : ℕ} (hp : p.Prime) (hp8 : p%8=7) (r : ℕ) :
    a (p*2^r) ≠ 1 := by
  rcases (show r=2*(r/2) ∨ r=2*(r/2)+1 by omega) with h|h
  · rw [h]
    exact dy_seven hp hp8 _
  rw [h]
  exact dy_odd_seven hp hp8 _
