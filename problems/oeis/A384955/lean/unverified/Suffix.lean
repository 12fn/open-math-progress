import Balance
import Res180

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem binary_sum_twenty_four (s : ℕ) (hs : 180 ≤ s) : 24*(Nat.digits 2 s).sum < s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hb : s < 360
    · have ht : ∀ j : Fin 180, 24*(Nat.digits 2 (180+j.val)).sum < 180+j.val := by decide +kernel
      simpa [Nat.add_sub_of_le hs] using ht ⟨s-180,by omega⟩
    · have hh := ih (s/2) (by omega) (by omega)
      rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < s), List.sum_cons]
      omega

theorem binary_valuation_without_four_eight {m t : ℕ} (hm : 0 < m) (hn : a (10^t*m) = 10^t*m)
    (h₄ : 4 ∉ Nat.digits 10 m) (h₈ : 8 ∉ Nat.digits 10 m) (hs : 180 ≤ decimalSum m) :
    decimalSum m < 24*m.factorization 2 := by
  have h := stripped_valuation_bound m t hm hn
  dsimp only at h
  rw [sum_otherMass h₄ h₈] at h
  have hb := binary_sum_twenty_four _ hs
  unfold decimalSum at *
  omega

theorem forced_suffix {m j : ℕ} (hm : 0 < m) (hu : ¬10 ∣ m) (hj : 0 < j)
    (he : j ≤ m.factorization 2) : 2^j ≤ m % 10^j := by
  have htwo : 2^j ∣ m := (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mpr he
  have hdiv : 2^j ∣ 10^j := pow_dvd_pow_of_dvd (by decide) j
  have hh : 2^j ∣ m%10^j := (Nat.dvd_mod_iff hdiv).mpr htwo
  have hne : m%10^j ≠ 0 := by
    intro hz
    exact hu ((dvd_pow_self 10 hj.ne').trans (Nat.dvd_of_mod_eq_zero hz))
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hh

theorem forced_suffix_without_four_eight {m t j : ℕ} (hm : 0 < m) (hu : ¬10 ∣ m)
    (hn : a (10^t*m) = 10^t*m) (h₄ : 4 ∉ Nat.digits 10 m) (h₈ : 8 ∉ Nat.digits 10 m)
    (hs : 180 ≤ decimalSum m) (hj : 0 < j) (hj' : 24*j ≤ decimalSum m) : 2^j ≤ m%10^j := by
  have hv := binary_valuation_without_four_eight hm hn h₄ h₈ hs
  exact forced_suffix hm hu hj (by omega)

theorem even_alphabet {m t : ℕ} (hm : 0 < m) (hu : ¬10 ∣ m)
    (hd : ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 2 ∨ d = 6)
    (hn : a (10^t*m) = 10^t*m) : 10^t*m = 1 ∨ 10^t*m = 1512 := by
  by_cases h : decimalSum m ≤ 180
  · apply fixed_through_180 hn
    simpa [decimalSum,trailing_digits m t hm] using h
  have ha : 4 ∉ Nat.digits 10 m := fun hh => by have := hd 4 hh; omega
  have hb : 8 ∉ Nat.digits 10 m := fun hh => by have := hd 8 hh; omega
  have hv := binary_valuation_without_four_eight hm hn ha hb (by omega)
  have hh : 4 ∣ m := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hm.ne').mpr (by omega)
  have htail := Nat.digits_def' (by decide : 1 < 10) hm
  rw [htail] at hd
  have h₁ := hd (m%10) List.mem_cons_self
  have h₂ : (m/10)%10 = 0 ∨ (m/10)%10 = 2 ∨ (m/10)%10 = 6 := by
    by_cases ht : m/10 = 0
    · simp [ht]
    · apply hd _ (List.mem_cons_of_mem _ ?_)
      rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero ht)]
      exact List.mem_cons_self
  omega

end OMA.DecimalMultinomial
#print axioms OMA.DecimalMultinomial.even_alphabet
