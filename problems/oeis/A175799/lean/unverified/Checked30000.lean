import Group00
import Group01
import Group02
import Group03
import Group04
import Group05
import Group06
import Group07
import Group08
import Group09
import Group10
import Group11
import Group12
import Group13
import Group14
namespace PiPrefix.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem checked_30000 : ∀n, 1 ≤ n → n ≤ 30000 → (OMA.S_oeis_a175799.P n).Separable := by
  have h : Covers 0 300 := (covers_join (covers_join (covers_join group0 (covers_join group1 group2)) (covers_join (covers_join group3 group4) (covers_join group5 group6))) (covers_join (covers_join (covers_join group7 group8) (covers_join group9 group10)) (covers_join (covers_join group11 group12) (covers_join group13 group14))))
  exact verified_prefixes (width := 100) (q := 300) inc30 inc30030 (by decide) (by decide) floor_pi_30000 (by decide) (fun j hj => h j (Nat.zero_le _) hj)
#print axioms checked_30000
end PiPrefix.Window
