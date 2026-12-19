import Checker
namespace Schur
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
private def witness : Tree :=
(.fork 2
(.fork 3
(.force false [1, 1, 1, 1, 2, 3]
(.force false [1, 1, 1, 2, 2, 3]
(.force false [1, 1, 2, 2, 2, 3]
(.force true [9, 9, 9, 9, 10, 11]
(.force true [9, 10, 11, 11, 11, 11]
(.leaf false [1, 1, 1, 1, 2, 57]))))))
(.fork 4
(.force false [1, 1, 1, 1, 2, 4]
(.force false [1, 1, 1, 2, 2, 4]
(.force false [1, 2, 2, 2, 2, 4]
(.force false [1, 1, 2, 2, 4, 4]
(.force true [3, 3, 3, 3, 10, 11]
(.force true [3, 3, 3, 3, 13, 14]
(.leaf false [1, 1, 1, 1, 2, 33])))))))
(.fork 5
(.force false [1, 1, 1, 1, 2, 5]
(.force false [1, 2, 2, 2, 2, 5]
(.force true [3, 3, 3, 3, 4, 11]
(.force true [3, 4, 4, 4, 4, 14]
(.leaf false [1, 1, 1, 1, 2, 27])))))
(.force true [3, 3, 3, 3, 4, 5]
(.force true [3, 4, 5, 5, 5, 5]
(.leaf false [1, 1, 1, 1, 2, 21]))))))
(.fork 3
(.fork 4
(.force false [1, 1, 1, 1, 3, 4]
(.force false [1, 1, 1, 3, 3, 4]
(.force false [1, 3, 3, 3, 3, 4]
(.force false [1, 1, 1, 3, 4, 4]
(.force true [2, 2, 2, 2, 11, 13]
(.force true [2, 2, 2, 2, 17, 14]
(.leaf false [1, 1, 1, 1, 3, 32])))))))
(.fork 5
(.force false [1, 1, 1, 1, 3, 5]
(.force false [1, 3, 5, 5, 5, 5]
(.leaf true [2, 2, 2, 2, 4, 12])))
(.force true [2, 2, 2, 2, 4, 5]
(.force true [2, 4, 4, 4, 5, 5]
(.leaf false [1, 1, 1, 1, 3, 17])))))
(.fork 4
(.fork 5
(.force false [1, 1, 1, 1, 4, 5]
(.force false [1, 4, 4, 5, 5, 5]
(.leaf true [2, 2, 2, 2, 3, 13])))
(.force true [2, 2, 2, 3, 3, 5]
(.force true [2, 3, 5, 5, 5, 5]
(.leaf false [1, 1, 1, 1, 4, 17]))))
(.force true [2, 2, 2, 2, 3, 4]
(.force true [2, 2, 2, 3, 3, 4]
(.force false [1, 1, 1, 1, 15, 16]
(.force false [1, 1, 1, 15, 15, 16]
(.leaf true [2, 3, 3, 3, 3, 35]))))))))

theorem case36 : Forces false 6 3 (N 6 3) :=
  certified witness (by decide +kernel)
#print axioms case36
end Schur
