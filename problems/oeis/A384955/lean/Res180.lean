import Boxes180
import Conclusions
import Cutoff

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

set_option maxRecDepth 8192

theorem fixed_through_180 {n : ℕ} (hn : a n = n) (hs : decimalSum n ≤ 180) : n = 1 ∨ n = 1512 := by
  by_cases h : decimalSum n < 45
  · exact fixed_below_45 h hn
  let s := decimalSum n
  change ¬s < 45 at h
  change s ≤ 180 at hs
  have h₃ : 3 ∣ s := three_dvd_sum hn (show 27 ≤ s by omega)
  exfalso
  suffices he : excluded s from he n rfl hn
  by_cases ht : s < 54
  · have hh : s = 45 ∨ s = 48 ∨ s = 51 := by omega
    rcases hh with hh | hh | hh <;> rw [hh]
    · exact exclude_45
    · exact exclude_48
    · exact exclude_51
  · have h₉ : 9 ∣ s := nine_dvd_sum hn (show 54 ≤ s by omega)
    obtain ⟨i,hi⟩ := h₉
    have lo : 6 ≤ i := by omega
    have up : i ≤ 20 := by omega
    rw [hi]
    interval_cases i
    · exact exclude_54
    · exact exclude_63
    · exact exclude_72
    · exact exclude_81
    · exact exclude_90
    · exact exclude_99
    · exact exclude_108
    · exact exclude_117
    · exact exclude_126
    · exact exclude_135
    · exact exclude_144
    · exact exclude_153
    · exact exclude_162
    · exact exclude_171
    · exact exclude_180

theorem fixed_below_ten_pow_232 {n : ℕ} (hn : a n = n) (hlen : n < 10^232) : n = 1 ∨ n = 1512 := by
  apply fixed_through_180 hn
  by_contra! hs
  have h₉ := nine_dvd_sum hn (show 54 ≤ decimalSum n by omega)
  have hsk : 9*21 ≤ decimalSum n := by change 9 ∣ decimalSum n at h₉; omega
  have hm := magnitude_from_sum hn 21 (by decide) hsk
  have hnum : 10^232 ≤ (189 : ℕ).factorial/(Nat.factorial 9)^21 := by decide +kernel
  exact (Nat.not_lt_of_ge (hnum.trans hm)) hlen

end OMA.DecimalMultinomial
#print axioms OMA.DecimalMultinomial.fixed_below_ten_pow_232
