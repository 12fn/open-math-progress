import SmallMaps
namespace OMA.A198014Work
open OMA.S_oeis_a198014
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def patchTwo : MapData where
  size := 46
  flip := {
    toFun := ![45, 44, 43, 26, 25, 33, 32, 31, 39, 38, 37, 14, 13, 12, 11, 36, 18, 40, 16, 35, 29, 23, 41, 21, 28, 4, 3, 42, 24, 20, 34, 7, 6, 5, 30, 19, 15, 10, 9, 8, 17, 22, 27, 2, 1, 0]
    invFun := ![45, 44, 43, 26, 25, 33, 32, 31, 39, 38, 37, 14, 13, 12, 11, 36, 18, 40, 16, 35, 29, 23, 41, 21, 28, 4, 3, 42, 24, 20, 34, 7, 6, 5, 30, 19, 15, 10, 9, 8, 17, 22, 27, 2, 1, 0]
    left_inv := by decide
    right_inv := by decide }
  turn := {
    toFun := ![40, 45, 44, 27, 26, 28, 33, 32, 34, 39, 38, 15, 14, 0, 12, 37, 19, 41, 17, 36, 30, 24, 42, 22, 29, 5, 4, 43, 25, 21, 35, 8, 7, 6, 31, 20, 16, 11, 10, 9, 13, 18, 23, 3, 2, 1]
    invFun := ![13, 45, 44, 43, 26, 25, 33, 32, 31, 39, 38, 37, 14, 40, 12, 11, 36, 18, 41, 16, 35, 29, 23, 42, 21, 28, 4, 3, 5, 24, 20, 34, 7, 6, 8, 30, 19, 15, 10, 9, 0, 17, 22, 27, 2, 1]
    left_inv := by decide
    right_inv := by decide }
  root := 0

theorem patchTwo_flip : ∀ d, patchTwo.flip (patchTwo.flip d) = d ∧ patchTwo.flip d ≠ d := by decide
theorem patchTwo_no_loops : ∀ d, ¬ patchTwo.turn.SameCycle d (patchTwo.flip d) := by decide
theorem patchTwo_simple : ∀ d e, patchTwo.turn.SameCycle d e → patchTwo.turn.SameCycle (patchTwo.flip d) (patchTwo.flip e) → d = e := by decide
end OMA.A198014Work
