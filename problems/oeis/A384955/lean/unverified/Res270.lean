import Boxes270
import Conclusions
import Cutoff

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

set_option maxRecDepth 8192

theorem fixed_through_270 {n : ℕ} (hn : a n = n) (hs : decimalSum n ≤ 270) : n = 1 ∨ n = 1512 := by
  by_cases h : decimalSum n < 45
  · exact fixed_below_45 h hn
  let s := decimalSum n
  change ¬s < 45 at h
  change s ≤ 270 at hs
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
    have up : i ≤ 30 := by omega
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
    · exact exclude_189
    · exact exclude_198
    · exact exclude_207
    · exact exclude_216
    · exact exclude_225
    · exact exclude_234
    · exact exclude_243
    · exact exclude_252
    · exact exclude_261
    · exact exclude_270

theorem fixed_below_ten_pow_390 {n : ℕ} (hn : a n = n) (hlen : n < 10^390) : n = 1 ∨ n = 1512 := by
  apply fixed_through_270 hn
  by_contra! hs
  have h₉ := nine_dvd_sum hn (show 54 ≤ decimalSum n by omega)
  have hsk : 9*31 ≤ decimalSum n := by change 9 ∣ decimalSum n at h₉; omega
  have hm := magnitude_from_sum hn 31 (by decide) hsk
  have hnum : 10^390 ≤ (279 : ℕ).factorial/(Nat.factorial 9)^31 := by decide +kernel
  exact (Nat.not_lt_of_ge (hnum.trans hm)) hlen

end OMA.DecimalMultinomial
#print axioms OMA.DecimalMultinomial.fixed_below_ten_pow_390
