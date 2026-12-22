import UnitFrame
namespace U18
open UnitFrame
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def B : List Entry := [(14, [0, 3, 9, 12]), (6, [78, 74, 79, 37]), (13, [33, 29, 34, 64]), (17, [76, 42, 61, 46]), (10, [31, 69, 52, 55]), (15, [85, 68, 11, 53, 45]), (11, [22, 41, 2, 62, 54]), (3, [48, 80, 4, 71, 51]), (0, [57, 35, 13, 44, 60]), (18, [14, 1, 7, 26, 72]), (16, [5, 10, 16, 89, 27]), (5, [82, 23, 47, 21, 8]), (4, [19, 86, 56, 84, 17]), (12, [32, 59, 81, 24, 88]), (8, [77, 50, 18, 87, 25]), (1, [83, 38, 36, 58, 28]), (9, [20, 65, 63, 49, 73]), (2, [30, 40, 6, 70, 39]), (7, [75, 67, 15, 43, 66])]
def E : List Block := [[4, 22, 40, 58, 76], [8, 26, 44, 62, 80], [9, 27, 45, 63, 81], [13, 31, 49, 67, 85]]
theorem testshape : shape 18 B E = true := by decide +kernel
#print axioms testshape
theorem testrows : rows 18 B E = true := by decide +kernel
#print axioms testrows
theorem testbalance : balance 18 B E = true := by decide +kernel
#print axioms testbalance
end U18
