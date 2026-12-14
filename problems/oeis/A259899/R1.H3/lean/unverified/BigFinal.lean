import DPrefix
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Real
namespace HeightSwitch.Wide
noncomputable section
open Threshold

set_option exponentiation.threshold 2100 in
theorem prefix_4096 : Repeat.RepeatsThrough (10^2048) := by
  apply Repeat.prefix_recurs
  apply lt_trans _ power_limit
  rw [show (10:ℕ)^2048 = 10^2047*10 by rw [← pow_succ]]
  have h : (1:ℕ) ≤ 10^2047 := one_le_pow₀ (by decide)
  omega

end
end HeightSwitch.Wide
