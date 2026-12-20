-- Generated using encode.py. Each Boolean check is proved in the kernel.
import Lower
namespace Diversity
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def D6 : Domain := List.map rankOf [5517840, 4534800, 5514000, 4530960, 3482640, 3417360, 5509920, 4526880, 3478560, 3413280, 2430000, 2364720, 2299200, 2298960, 5517825, 4534785, 5513985, 4530945, 3482625, 3417345, 5505825, 4522785, 3474465, 3409185, 2425905, 2360625, 2295105, 2294865, 1377330, 1312050, 1246530, 1246290, 1180995, 1180755, 1180500, 332850, 267570, 202050, 201810, 136515, 136275, 136020, 75075, 74835, 74580]
def rows6 : List (List Nat) := [[19, 18, 17, 16, 15, 14, 44, 41, 34, 43, 40, 33, 42, 39, 32, 38, 31, 37, 30, 36, 29, 35, 28, 27, 26, 25, 24, 23, 22, 21, 20, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]]

theorem valid6 : validB (List.range 6) D6 := by decide +kernel
theorem free6 : freeB (List.range 6) D6 := by decide +kernel
theorem views6 : allSix 45 D6 ((List.range 6).sublistsLen 6) rows6 := by decide +kernel

theorem witness6 : Valid (List.range 6) D6 ∧ CD (List.range 6) D6 ∧
    Abundant (List.range 6) D6 45 :=
  lower valid6 free6 views6
#print axioms witness6
end Diversity
