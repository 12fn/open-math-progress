import ReflectMain
open Finset OMA.S_oeis_a268298
namespace A268298


lemma central_even_residue {p t a b s d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd1 : 1 ≤ d) (hd6 : d ≤ 6) (hs : 2*d ≤ s+1) (ht : p^s < t) (hd : p^s ∣ t-1)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=2*s) :
    G (t*p^a) (p^b) ≡ (if b ≤ s then (p:ℤ)^a else 0) [ZMOD (p:ℤ)^(s+d)] := by
  have hp0 := hp.pos
  have ht0 : 0 < t := by omega
  by_cases h : s+d ≤ a
  · rw [if_pos (by omega : b ≤ s)]
    apply (G_both hp (by omega : 0 < s+d) (dvd_mul_of_dvd_right (pow_dvd_pow _ h) _)
      (dvd_pow_self _ hb.ne') (by positivity) (by positivity)).trans
    exact (Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ h)).symm
  by_cases h' : s+d ≤ b
  · rw [if_neg (by omega : ¬ b ≤ s), G_swap]
    simpa only [neg_zero] using (G_both hp (by omega : 0 < s+d) (pow_dvd_pow p h')
      (dvd_mul_of_dvd_right (dvd_pow_self p ha.ne') t) (by positivity) (by positivity)).neg
  apply (central_even_approx hp (hp.odd_of_ne_two (by omega)) hd1 hs ht hd
    (by omega) (by omega) hab).trans
  split
  · rcases lt_or_eq_of_le (by omega : b ≤ a) with hh|hh
    · exact (central_even_strong hp hp5 hh).of_dvd (pow_dvd_pow _ (by omega))
    rw [hh,Nat.choose_self,Nat.cast_one,mul_one]
  rw [Nat.choose_eq_zero_of_lt (pow_lt_pow_right₀ hp.one_lt (by omega : a < b)),Nat.cast_zero,mul_zero]

