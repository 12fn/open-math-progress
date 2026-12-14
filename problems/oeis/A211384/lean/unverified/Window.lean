import Gaps

namespace A211384Partial
open OMA.S_oeis_a211384

theorem anchored_gap {d m n : ℕ} (hd : d ∣ m) (he : d+1 ∣ n)
    (hm : m ≤ n-1) (hu : a n = a (n-1) + 1) :
    (a (n-1) - a m + 1) ≡
      (a m / a d) * (a (d+1) - a d) [MOD a (d+1)] := by
  have hle := term_strict.monotone hm
  have hlt : a d < a (d+1) := term_strict (Nat.lt_succ_self d)
  let t := a m / a d
  have hmul : t*a d = a m := Nat.div_mul_cancel (term_dvd hd)
  apply Nat.ModEq.add_left_cancel' (a m)
  have h1 : a m + (a (n-1)-a m+1) = a n := by omega
  have h2 : a m + t*(a (d+1)-a d) = t*a (d+1) := by
    rw [← hmul, ← Nat.mul_add]
    congr 1
    omega
  change _ ≡ a m + t*(a (d+1)-a d) [MOD a (d+1)]
  rw [h1, h2]
  exact (term_dvd he).modEq_zero_nat.trans (dvd_mul_left _ _).zero_modEq_nat

theorem no_unit_at_double_of_window {d : ℕ} (hd : 0 < d)
    (hwindow : (2*d+1).properDivisors.lcm a + 1 <
      (a (2*d) / a d * (a (d+1) - a d)) % a (d+1)) :
    a (2*(d+1)) ≠ a (2*d+1) + 1 := by
  intro hu
  have he : 2*(d+1)-1 = 2*d+1 := by omega
  have h := anchored_gap (dvd_mul_left d 2) (dvd_mul_left (d+1) 2)
    (by omega : 2*d ≤ 2*(d+1)-1) (he ▸ hu)
  rw [he] at h
  change (_ % a (d+1)) = _ at h
  have hg := gap_le_lcm (n := 2*d+1) (by omega)
  simp only [Nat.add_sub_cancel] at hg
  have hm := Nat.mod_le (a (2*d+1)-a (2*d)+1) (a (d+1))
  omega

end A211384Partial
