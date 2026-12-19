import Checker
namespace Schur
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
private def witness : Tree :=
(.fork 2
(.fork 3
(.force false [1, 1, 2, 3]
(.force false [1, 2, 2, 3]
(.force false [1, 2, 3, 3]
(.force true [7, 7, 8, 9]
(.force false [1, 1, 2, 31]
(.fork 4
(.force false [2, 3, 3, 4]
(.leaf true [7, 8, 8, 12]))
(.force true [7, 7, 8, 4]
(.force true [8, 9, 9, 4]
(.leaf false [1, 1, 2, 26])))))))))
(.fork 4
(.force false [1, 1, 2, 4]
(.force false [1, 2, 2, 4]
(.force true [3, 3, 8, 9]
(.force true [3, 8, 8, 9]
(.leaf false [1, 2, 2, 23])))))
(.fork 5
(.force false [1, 1, 2, 5]
(.force false [1, 2, 5, 5]
(.force true [3, 3, 4, 9]
(.force true [3, 3, 4, 13]
(.leaf false [1, 1, 2, 19])))))
(.force true [3, 3, 4, 5]
(.force false [1, 1, 2, 15]
(.force false [1, 2, 15, 15]
(.leaf true [4, 5, 5, 19])))))))
(.fork 3
(.fork 4
(.force false [1, 1, 3, 4]
(.force false [1, 3, 3, 4]
(.force true [2, 2, 9, 11]
(.force true [2, 9, 9, 11]
(.leaf false [1, 3, 3, 24])))))
(.fork 5
(.force false [1, 1, 3, 5]
(.force true [2, 2, 4, 10]
(.force false [1, 1, 3, 18]
(.force false [3, 5, 5, 18]
(.leaf true [2, 2, 4, 23])))))
(.force true [2, 2, 4, 5]
(.force true [2, 4, 5, 5]
(.force false [1, 1, 3, 13]
(.force false [1, 1, 13, 16]
(.leaf true [4, 4, 5, 18])))))))
(.fork 4
(.fork 5
(.force false [1, 1, 4, 5]
(.force true [2, 2, 3, 11]
(.force true [2, 3, 11, 11]
(.leaf false [1, 4, 4, 18]))))
(.force true [2, 2, 3, 5]
(.force true [2, 3, 3, 5]
(.force false [1, 1, 4, 12]
(.force false [1, 1, 12, 13]
(.leaf true [2, 2, 5, 18]))))))
(.force true [2, 2, 3, 4]
(.force true [2, 3, 3, 4]
(.force false [1, 1, 11, 12]
(.force false [1, 11, 11, 12]
(.leaf true [3, 3, 4, 25]))))))))

theorem case34 : Forces false 4 3 (N 4 3) :=
  certified witness (by decide +kernel)
#print axioms case34
end Schur
