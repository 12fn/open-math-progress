import UnitFrame
namespace U22
open UnitFrame
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def B : List Entry := [(11, [0, 8, 11, 19]), (14, [16, 85, 3, 101]), (0, [5, 52, 14, 24]), (4, [21, 4, 13, 6]), (1, [10, 15, 2, 17]), (17, [18, 20, 35, 74, 1]), (7, [7, 9, 90, 63, 12]), (3, [54, 79, 26, 109, 78]), (18, [99, 30, 61, 66, 31]), (21, [33, 96, 83, 44, 97]), (12, [76, 57, 92, 43, 56]), (20, [58, 27, 103, 68, 64]), (13, [95, 60, 72, 41, 89]), (9, [29, 82, 50, 107, 23]), (16, [80, 93, 37, 46, 86]), (10, [84, 108, 59, 104, 36]), (22, [25, 67, 94, 71, 51]), (8, [91, 45, 28, 49, 73]), (2, [62, 42, 81, 38, 102]), (6, [69, 65, 53, 105, 32]), (15, [40, 88, 100, 70, 55]), (5, [106, 22, 34, 48, 77]), (19, [47, 87, 75, 39, 98])]
def E : List Block := [[3, 25, 47, 69, 91], [5, 27, 49, 71, 93], [8, 30, 52, 74, 96], [15, 37, 59, 81, 103]]
theorem testshape : shape 22 B E = true := by decide +kernel
#print axioms testshape
theorem testrows : rows 22 B E = true := by decide +kernel
#print axioms testrows
theorem testbalance : balance 22 B E = true := by decide +kernel
#print axioms testbalance
end U22
