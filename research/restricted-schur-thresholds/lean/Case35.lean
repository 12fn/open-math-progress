import Checker
namespace Schur
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
private def witness : Tree :=
(.fork 2
(.fork 3
(.force false [1, 1, 1, 2, 3]
(.force false [1, 1, 2, 2, 3]
(.force false [1, 2, 2, 2, 3]
(.force false [1, 2, 2, 3, 3]
(.force true [8, 8, 8, 9, 10]
(.force true [9, 9, 9, 10, 11]
(.leaf false [1, 1, 1, 2, 43])))))))
(.fork 4
(.force false [1, 1, 1, 2, 4]
(.force false [1, 1, 2, 2, 4]
(.force false [1, 2, 2, 2, 4]
(.force false [1, 2, 2, 4, 4]
(.force true [3, 3, 3, 9, 10]
(.force true [3, 3, 3, 11, 13]
(.leaf false [1, 1, 1, 2, 28])))))))
(.fork 5
(.force false [1, 1, 1, 2, 5]
(.force false [1, 1, 2, 5, 5]
(.force true [3, 3, 3, 4, 10]
(.force true [3, 3, 4, 4, 14]
(.leaf false [1, 1, 1, 2, 23])))))
(.force true [3, 3, 3, 4, 5]
(.force false [1, 1, 1, 2, 18]
(.force false [1, 1, 2, 18, 18]
(.leaf true [4, 4, 4, 5, 23])))))))
(.fork 3
(.fork 4
(.force false [1, 1, 1, 3, 4]
(.force false [1, 1, 3, 3, 4]
(.force false [1, 1, 3, 4, 4]
(.force false [1, 3, 3, 4, 4]
(.force true [2, 2, 2, 10, 12]
(.force true [2, 2, 2, 13, 15]
(.leaf false [1, 1, 1, 3, 28])))))))
(.fork 5
(.force false [1, 1, 1, 3, 5]
(.force false [1, 1, 3, 3, 5]
(.force true [2, 2, 2, 4, 11]
(.force true [2, 4, 4, 4, 13]
(.leaf false [1, 1, 1, 3, 21])))))
(.force true [2, 2, 2, 4, 5]
(.force true [2, 4, 5, 5, 5]
(.leaf false [1, 1, 1, 3, 15])))))
(.fork 4
(.fork 5
(.force false [1, 1, 1, 4, 5]
(.force false [1, 4, 4, 4, 5]
(.force true [2, 2, 2, 3, 12]
(.force true [2, 2, 3, 3, 18]
(.leaf false [1, 1, 1, 4, 21])))))
(.force true [2, 2, 2, 3, 5]
(.force true [2, 2, 3, 5, 5]
(.force false [1, 1, 1, 4, 14]
(.force false [1, 4, 4, 4, 17]
(.leaf true [2, 2, 2, 3, 21]))))))
(.force true [2, 2, 2, 3, 4]
(.force true [2, 2, 3, 3, 4]
(.force false [1, 1, 1, 13, 14]
(.force false [1, 1, 13, 14, 14]
(.leaf true [3, 3, 3, 4, 30]))))))))

theorem case35 : Forces false 5 3 (N 5 3) :=
  certified witness (by decide +kernel)
#print axioms case35
end Schur
