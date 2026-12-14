import Forty

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem two_fifths_from
    (hsmall : ∀ {n : ℕ}, a n = n → decimalSum n ≤ 270 → n = 1 ∨ n = 1512)
    (hcert : ∀ i, 31 ≤ i → i ≤ 169 → tooDense (9*i))
    (m t : ℕ) (hm : 0 < m)
    (hr : 2*(Nat.digits 10 m).length ≤ 5*total nonzeroPlace (Nat.digits 10 m))
    (hn : a (10^t*m) = 10^t*m) : 10^t*m = 1 ∨ 10^t*m = 1512 := by
  let s := decimalSum m
  have hsum : decimalSum (10^t*m) = s := by simp [s,decimalSum,trailing_digits m t hm]
  by_cases hs : s ≤ 270
  · exact hsmall hn (hsum.trans_le hs)
  exfalso
  have h9 := nine_dvd_sum hn (show 54 ≤ decimalSum (10^t*m) by omega)
  change 9 ∣ decimalSum (10^t*m) at h9
  rw [hsum] at h9
  have hu : s < 1530 := by
    by_contra! hh
    have ht := twentyTail hh
    have hw := fixed_budget 20 m t (by unfold digitEstimate; decide +kernel) hm
      (by change 8*_ ≤ 20*total nonzeroPlace (Nat.digits 10 m); omega) hn
    change _ + 8*Nat.log 10 s.factorial < 20*s+8*(s/4) at hw
    omega
  obtain ⟨i,hi⟩ := h9
  exact hcert i (by omega) (by omega) m t hm hi hr hn

end OMA.DecimalMultinomial
