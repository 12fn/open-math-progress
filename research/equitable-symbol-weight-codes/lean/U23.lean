import UnitFrame
namespace U23
open UnitFrame
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def B : List Entry := [(15, [7, 4, 8, 3]), (1, [94, 18, 76, 107]), (18, [26, 19, 54, 39]), (2, [31, 83, 22, 74]), (16, [101, 61, 0, 52]), (20, [5, 15, 1, 2, 6]), (12, [89, 9, 60, 25, 109]), (10, [67, 10, 84, 95, 41]), (23, [11, 13, 66, 16, 40]), (19, [12, 14, 90, 17, 110]), (11, [53, 20, 100, 38, 51]), (14, [77, 21, 32, 108, 75]), (0, [102, 24, 114, 46, 87]), (13, [82, 68, 70, 92, 28]), (9, [59, 91, 47, 23, 97]), (22, [33, 93, 45, 69, 64]), (17, [73, 112, 62, 106, 34]), (5, [42, 72, 99, 78, 58]), (21, [111, 49, 30, 55, 81]), (8, [50, 43, 85, 37, 103]), (6, [104, 96, 36, 29, 48]), (7, [80, 88, 56, 63, 113]), (4, [57, 65, 79, 86, 44]), (3, [35, 27, 105, 98, 71])]
def E : List Block := [[5, 28, 51, 74, 97], [12, 35, 58, 81, 104], [16, 39, 62, 85, 108], [18, 41, 64, 87, 110]]
theorem testshape : shape 23 B E = true := by decide +kernel
#print axioms testshape
theorem testrows : rows 23 B E = true := by decide +kernel
#print axioms testrows
theorem testbalance : balance 23 B E = true := by decide +kernel
#print axioms testbalance
end U23
