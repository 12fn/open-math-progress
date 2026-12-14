import Reach
import WalkInvariant

namespace OMA.S_oeis_a197988.Two0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def sampleFlip : Equiv.Perm (Fin 54) where
  toFun := fun d => (#[3, 33, 6, 0, 8, 36, 2, 11, 4, 13, 41, 7, 15, 9, 18, 12, 20, 47, 14, 23, 16, 25, 50, 19, 27, 21, 30, 24, 32, 53, 26, 35, 28, 1, 38, 31, 5, 42, 34, 46, 43, 10, 37, 40, 51, 49, 39, 17, 52, 45, 22, 44, 48, 29] : Array (Fin 54)).getD d.val 0
  invFun := fun d => (#[3, 33, 6, 0, 8, 36, 2, 11, 4, 13, 41, 7, 15, 9, 18, 12, 20, 47, 14, 23, 16, 25, 50, 19, 27, 21, 30, 24, 32, 53, 26, 35, 28, 1, 38, 31, 5, 42, 34, 46, 43, 10, 37, 40, 51, 49, 39, 17, 52, 45, 22, 44, 48, 29] : Array (Fin 54)).getD d.val 0
  left_inv := by intro d; fin_cases d <;> rfl
  right_inv := by intro d; fin_cases d <;> rfl


#check sampleFlip
end OMA.S_oeis_a197988.Two0
