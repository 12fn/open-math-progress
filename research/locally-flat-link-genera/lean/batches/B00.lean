import Extra
open Annuli
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
theorem checked_L6a5_10 : (certify [[-1, -1, -1, 1], [0, -1, -1, 1], [0, 0, -1, 0], [0, 0, 0, 1]] [] 3 1 && (gauss [[-1, -1, -1, 1], [0, -1, -1, 1], [0, 0, -1, 0], [0, 0, 0, 1]] < 0)) = true := by decide +kernel
#print axioms checked_L6a5_10
theorem checked_L6a5_01 : (certify [[-1, 0, 1, -1], [-1, -1, 1, -1], [0, 0, 1, 0], [0, 0, 0, -1]] [] 3 1 && (gauss [[-1, 0, 1, -1], [-1, -1, 1, -1], [0, 0, 1, 0], [0, 0, 0, -1]] < 0)) = true := by decide +kernel
#print axioms checked_L6a5_01
theorem checked_L6a5_11 : (certify [[-1, 0, -1, 0], [1, 1, 0, 1], [0, 0, -1, 0], [-1, 0, -1, -1]] [] 3 1 && (gauss [[-1, 0, -1, 0], [1, 1, 0, 1], [0, 0, -1, 0], [-1, 0, -1, -1]] < 0)) = true := by decide +kernel
#print axioms checked_L6a5_11
theorem checked_L7a7_00 : (certify [[-1, -1, 1, -1], [0, -1, 1, -1], [0, 0, 1, 0], [0, 0, 0, 1]] [] 3 1 && (gauss [[-1, -1, 1, -1], [0, -1, 1, -1], [0, 0, 1, 0], [0, 0, 0, 1]] < 0)) = true := by decide +kernel
#print axioms checked_L7a7_00
theorem checked_L7a7_10 : (certify [[-1, 0, -1, 1], [-1, 1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]] [] 3 1 && (gauss [[-1, 0, -1, 1], [-1, 1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]] < 0)) = true := by decide +kernel
#print axioms checked_L7a7_10
theorem checked_L7a7_01 : (certify [[-1, -1, 1, -1], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, -1]] [] 3 1 && (gauss [[-1, -1, 1, -1], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, -1]] < 0)) = true := by decide +kernel
#print axioms checked_L7a7_01
theorem checked_L8a15_00 : (certify [[1, 0, 0, 0], [1, -1, 1, -1], [0, 0, 1, 0], [0, 0, 0, 1]] [] 3 1 && (gauss [[1, 0, 0, 0], [1, -1, 1, -1], [0, 0, 1, 0], [0, 0, 0, 1]] < 0)) = true := by decide +kernel
#print axioms checked_L8a15_00
theorem checked_L8a21_100 : (certify [[-1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [-1, 1, -1, -1, 1], [-1, 1, 0, -1, 1], [0, 0, 0, 0, 1]] [] 4 1 && (gauss [[-1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [-1, 1, -1, -1, 1], [-1, 1, 0, -1, 1], [0, 0, 0, 0, 1]] < 0)) = true := by decide +kernel
#print axioms checked_L8a21_100
