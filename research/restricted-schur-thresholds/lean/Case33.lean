import Checker
namespace Schur
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
private def witness : Tree :=
(.fork 2
(.fork 3
(.force false [1, 2, 3]
(.fork 4
(.force false [1, 2, 4]
(.force false [1, 3, 4]
(.force false [2, 3, 4]
(.force true [6, 7, 8]
(.force true [7, 8, 9]
(.leaf false [1, 2, 21]))))))
(.fork 5
(.force false [1, 2, 5]
(.force false [1, 3, 5]
(.force true [6, 4, 8]
(.force true [4, 8, 9]
(.leaf false [1, 2, 18])))))
(.force true [6, 4, 5]
(.force false [1, 2, 15]
(.force false [2, 3, 15]
(.fork 7
(.force false [1, 2, 7]
(.leaf true [6, 4, 10]))
(.leaf true [6, 5, 7]))))))))
(.fork 4
(.force false [1, 2, 4]
(.fork 5
(.force false [1, 2, 5]
(.force false [1, 4, 5]
(.force true [3, 7, 8]
(.force true [3, 8, 10]
(.leaf false [1, 2, 18])))))
(.force true [3, 7, 5]
(.force false [1, 2, 15]
(.force false [2, 4, 15]
(.fork 6
(.force false [1, 2, 6]
(.leaf true [7, 5, 9]))
(.leaf true [7, 5, 6])))))))
(.fork 5
(.force false [1, 2, 5]
(.force true [3, 4, 8]
(.force false [1, 2, 15]
(.force false [1, 5, 15]
(.fork 6
(.force false [1, 2, 6]
(.leaf true [4, 8, 9]))
(.leaf true [4, 8, 6]))))))
(.force true [3, 4, 5]
(.force false [1, 2, 12]
(.force true [3, 5, 15]
(.fork 6
(.force false [1, 2, 6]
(.force true [3, 4, 9]
(.leaf false [1, 6, 16])))
(.leaf true [4, 5, 6]))))))))
(.fork 3
(.fork 4
(.force false [1, 3, 4]
(.fork 5
(.force false [1, 3, 5]
(.force false [3, 4, 5]
(.force true [2, 8, 9]
(.force true [2, 9, 12]
(.leaf false [1, 3, 19])))))
(.force true [2, 8, 5]
(.force false [1, 3, 15]
(.force false [1, 4, 15]
(.fork 6
(.force false [1, 3, 6]
(.leaf true [2, 8, 10]))
(.leaf true [8, 5, 6])))))))
(.fork 5
(.force false [1, 3, 5]
(.force true [2, 4, 9]
(.force false [1, 3, 15]
(.force false [1, 5, 15]
(.fork 6
(.force false [1, 3, 6]
(.leaf true [2, 9, 10]))
(.leaf true [4, 9, 6]))))))
(.force true [2, 4, 5]
(.force false [1, 3, 11]
(.force true [2, 4, 15]
(.fork 6
(.force false [1, 3, 6]
(.force true [2, 5, 10]
(.leaf false [1, 3, 17])))
(.leaf true [4, 5, 6])))))))
(.fork 4
(.fork 5
(.force false [1, 4, 5]
(.force true [2, 3, 10]
(.force false [1, 5, 15]
(.fork 6
(.leaf false [4, 5, 6])
(.force true [2, 3, 6]
(.force false [1, 4, 11]
(.leaf true [2, 3, 16])))))))
(.force true [2, 3, 5]
(.force false [1, 4, 10]
(.force true [2, 3, 15]
(.force true [2, 5, 15]
(.fork 6
(.leaf false [4, 10, 6])
(.force true [2, 3, 6]
(.leaf false [1, 10, 11]))))))))
(.force true [2, 3, 4]
(.fork 5
(.force false [1, 9, 5]
(.force true [2, 3, 15]
(.force true [2, 4, 15]
(.fork 6
(.leaf false [9, 5, 6])
(.force true [2, 3, 6]
(.leaf false [1, 9, 11]))))))
(.force true [2, 3, 5]
(.force true [2, 4, 5]
(.force false [1, 9, 10]
(.force false [1, 9, 11]
(.force false [1, 10, 11]
(.fork 6
(.force false [1, 9, 6]
(.leaf true [2, 3, 16]))
(.fork 7
(.force false [1, 9, 7]
(.leaf true [2, 3, 17]))
(.force true [5, 6, 7]
(.fork 8
(.leaf false [1, 9, 8])
(.leaf true [5, 7, 8])))))))))))))))

theorem case33 : Forces false 3 3 (N 3 3) :=
  certified witness (by decide +kernel)
#print axioms case33
end Schur
