import Reach
import WalkInvariant

namespace OMA.S_oeis_a197988.Two0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def sampleFlip : Equiv.Perm (Fin 54) where
  toFun := ![3, 33, 6, 0, 8, 36, 2, 11, 4, 13, 41, 7, 15, 9, 18, 12, 20, 47, 14, 23, 16, 25, 50, 19, 27, 21, 30, 24, 32, 53, 26, 35, 28, 1, 38, 31, 5, 42, 34, 46, 43, 10, 37, 40, 51, 49, 39, 17, 52, 45, 22, 44, 48, 29]
  invFun := ![3, 33, 6, 0, 8, 36, 2, 11, 4, 13, 41, 7, 15, 9, 18, 12, 20, 47, 14, 23, 16, 25, 50, 19, 27, 21, 30, 24, 32, 53, 26, 35, 28, 1, 38, 31, 5, 42, 34, 46, 43, 10, 37, 40, 51, 49, 39, 17, 52, 45, 22, 44, 48, 29]
  left_inv := by intro d; fin_cases d <;> rfl
  right_inv := by intro d; fin_cases d <;> rfl

def sampleTurn : Equiv.Perm (Fin 54) where
  toFun := ![1, 0, 3, 2, 5, 6, 4, 8, 7, 10, 11, 9, 13, 12, 15, 14, 17, 18, 16, 20, 19, 22, 23, 21, 25, 24, 27, 26, 29, 30, 28, 32, 31, 34, 35, 33, 37, 38, 36, 40, 41, 39, 43, 44, 42, 46, 47, 45, 49, 50, 48, 52, 53, 51]
  invFun := ![1, 0, 3, 2, 6, 4, 5, 8, 7, 11, 9, 10, 13, 12, 15, 14, 18, 16, 17, 20, 19, 23, 21, 22, 25, 24, 27, 26, 30, 28, 29, 32, 31, 35, 33, 34, 38, 36, 37, 41, 39, 40, 44, 42, 43, 47, 45, 46, 50, 48, 49, 53, 51, 52]
  left_inv := by intro d; fin_cases d <;> rfl
  right_inv := by intro d; fin_cases d <;> rfl

abbrev sample : MapData := ⟨54, sampleFlip, sampleTurn, 0⟩


#check sample
end OMA.S_oeis_a197988.Two0
