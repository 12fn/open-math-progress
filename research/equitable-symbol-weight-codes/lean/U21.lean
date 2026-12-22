import UnitFrame
namespace U21
open UnitFrame
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def B : List Entry := [(15, [16, 10, 11, 17]), (7, [91, 37, 20, 43]), (20, [29, 101, 0, 65]), (16, [87, 2, 18, 64]), (11, [25, 3, 19, 44]), (21, [15, 8, 9, 14, 1]), (18, [24, 6, 60, 100, 72]), (5, [88, 7, 82, 38, 52]), (8, [12, 51, 81, 28, 4]), (14, [13, 73, 61, 92, 5]), (2, [54, 79, 83, 99, 22]), (0, [98, 31, 27, 74, 46]), (9, [35, 94, 90, 53, 67]), (12, [75, 58, 62, 36, 85]), (1, [59, 33, 47, 49, 71]), (3, [93, 56, 84, 103, 39]), (6, [30, 77, 21, 40, 102]), (19, [80, 96, 68, 70, 50]), (17, [42, 76, 45, 104, 32]), (4, [89, 34, 86, 69, 57]), (10, [26, 97, 23, 48, 78]), (13, [63, 55, 66, 41, 95])]
def E : List Block := [[0, 21, 42, 63, 84], [5, 26, 47, 68, 89], [18, 39, 60, 81, 102], [19, 40, 61, 82, 103]]
theorem testshape : shape 21 B E = true := by decide +kernel
#print axioms testshape
theorem testrows : rows 21 B E = true := by decide +kernel
#print axioms testrows
theorem testbalance : balance 21 B E = true := by decide +kernel
#print axioms testbalance
end U21
