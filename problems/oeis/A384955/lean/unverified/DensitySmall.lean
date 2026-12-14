import Density
import Certified

namespace OMA.DecimalMultinomial

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem density_rows_12 : ∀ i : Fin 54, ∀ j : Fin 9, checkDensity 12 (9*i.val+j.val) = true := by
  intro i
  fin_cases i <;> decide +kernel

theorem dense_fixed_proof (b : ℕ) (hb : b ≤ 16) (he : digitEstimate b)
    (tab : ∀ i : Fin 54, ∀ j : Fin 9, checkDensity b (9*i.val+j.val) = true)
    (m t : ℕ) (hm : 0 < m)
    (hr : 8*(Nat.digits 10 m).length ≤ b*((Nat.digits 10 m).map nonzeroPlace).sum)
    (hn : OMA.S_oeis_a384955.a (10^t*m) = 10^t*m) :
    10^t*m = 1 ∨ 10^t*m = 1512 := by
  let s := (Nat.digits 10 m).sum
  by_cases hs : s < 45
  · apply fixed_below_45 _ hn
    simpa [trailing_digits m t hm, s] using hs
  have hw := fixed_budget b m t he hm hr hn
  have hs' : s < 479 := by
    by_contra! hh
    have h := factorial_sparse_tail hh
    have h' := Nat.mul_le_mul_right s hb
    change _ + 8*Nat.log 10 s.factorial < b*s+8*(s/4) at hw
    omega
  apply checkDensity_sound b m t he hm hr hn (by omega : 45 ≤ s)
  have h := tab ⟨s/9, by omega⟩ ⟨s%9, Nat.mod_lt _ (by decide)⟩
  simpa [Nat.div_add_mod] using h

theorem two_thirds_nonzero (m t : ℕ) (hm : 0 < m)
    (hr : 2*(Nat.digits 10 m).length ≤ 3*((Nat.digits 10 m).map nonzeroPlace).sum)
    (hn : OMA.S_oeis_a384955.a (10^t*m) = 10^t*m) : 10^t*m = 1 ∨ 10^t*m = 1512 := by
  apply dense_fixed_proof 12 (by decide) (by unfold digitEstimate; decide +kernel) density_rows_12 m t hm _ hn
  omega

end OMA.DecimalMultinomial
