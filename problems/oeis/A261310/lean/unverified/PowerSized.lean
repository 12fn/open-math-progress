import PowerCover
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

def thresholdPower (b : ℕ) := max 78 ((Nat.log 2 (X b)-27)/4)

def primePeriod : ℕ := 256596987775268852148914337861

theorem prime_period_dvd (x : ℕ) (hx : x.Coprime 10) (hl : x ≤ 78) : x ∣ primePeriod := by
  have hv : ∀ t : Fin 79, t.val.Coprime 10 → t.val ∣ primePeriod := by decide +kernel
  exact hv ⟨x,by omega⟩ hx

namespace Cycle
variable (h : Cycle b n)
include h

theorem power78 (hc : ¬(X n).Prime) : 533 ≤ (powerEvents b n 78).card := by
  have hb := h.starts_after hc
  apply h.power_many hc _ (by decide : 0 < primePeriod) prime_period_dvd
  apply Nat.le_sqrt.mpr
  unfold N₂ at hb
  unfold X primePeriod
  omega

theorem power_mass (hc : ¬(X n).Prime) :
    533 ≤ (powerEvents b n (thresholdPower b)).card := by
  unfold thresholdPower
  rcases le_total ((Nat.log 2 (X b)-27)/4) 78 with ha|ha
  · rw [max_eq_left ha]
    exact h.power78 hc
  rw [max_eq_right ha]
  apply h.growing_power hc
  apply Nat.le_sqrt'.mpr
  rw [←pow_mul]
  have hh := h.log_lower hc
  apply le_trans (b:=2^(Nat.log 2 (X b)+3)) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_add]
  have := Nat.pow_log_le_self 2 (show X b ≠ 0 by unfold X;omega)
  omega

end Cycle
end ZeroSpacing
