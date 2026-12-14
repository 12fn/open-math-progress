import SmallMaps
import CycleCertificate
open OMA.A198014Work OMA.S_oeis_a198014
#synth DecidableEq (Fin patchOne.size)
#synth Fintype (Fin patchOne.size)
#check Nat.decidableForallFin
set_option diagnostics true in
example : ∀ a : Fin 40, @Eq (Fin 40) ((patchOne.turn ^ 2) a) a ∨ @Ne (Fin 40) ((patchOne.turn ^ 2) a) a := by
  unfold patchOne
  decide
example : ∀ a : Fin 40, @Eq (Fin 40) ((patchOne.turn ^ 6) a) a := by
  unfold patchOne
  decide
