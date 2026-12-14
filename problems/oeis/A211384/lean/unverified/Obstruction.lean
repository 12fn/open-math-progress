import Base
import Mathlib.Algebra.Ring.GeomSum

namespace A211384Partial
open OMA.S_oeis_a211384

theorem no_unit_of_common_factor {m n d e c : ℕ} (hc : 1 < c)
    (hd : d ∣ m) (he : e ∣ n) (hcd : c ∣ a d) (hce : c ∣ a e) :
    a n ≠ a m + 1 := by
  intro h
  have hm := dvd_trans hcd (term_dvd hd)
  have hn := dvd_trans hce (term_dvd he)
  rw [h, Nat.dvd_add_right hm] at hn
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hc) hn

theorem no_unit_power_of_common_factor {b j k c : ℕ} (hjk : j ≤ k) (hc : 1 < c)
    (h1 : c ∣ a (b ^ j)) (h2 : c ∣ a (b - 1)) :
    a (b ^ k) ≠ a (b ^ k - 1) + 1 := by
  apply no_unit_of_common_factor hc _ (pow_dvd_pow b hjk) h2 h1
  simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow b 1 k

/-- Both sides of an odd member of the index pair are excluded. -/
theorem no_unit_around_odd_multiple {d m : ℕ} (hm : m % 2 = 1)
    (hd : d ∣ m) (ht : 3 ∣ a d) :
    a m ≠ a (m - 1) + 1 ∧ a (m + 1) ≠ a m + 1 := by
  have htwo : 3 ∣ a 2 := by decide
  exact ⟨no_unit_of_common_factor (by decide : 1 < 3) (by omega : 2 ∣ m - 1) hd htwo ht,
    no_unit_of_common_factor (by decide : 1 < 3) hd (by omega : 2 ∣ m + 1) ht htwo⟩

end A211384Partial
