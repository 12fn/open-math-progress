import Checker
namespace Schur
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
private def witness : Tree :=
(.fork 2
(.fork 3
(.fork 4
(.force false [1, 1, 1, 2, 3, 4]
(.force false [1, 1, 2, 2, 3, 4]
(.force false [1, 2, 2, 2, 3, 4]
(.force false [1, 2, 2, 3, 3, 4]
(.force false [1, 2, 3, 3, 3, 4]
(.force true [12, 12, 12, 13, 14, 15]
(.force true [13, 14, 14, 14, 15, 16]
(.leaf false [1, 1, 1, 2, 3, 78]))))))))
(.fork 5
(.force false [1, 1, 1, 2, 3, 5]
(.force false [1, 1, 2, 2, 3, 5]
(.force false [1, 2, 2, 2, 3, 5]
(.force false [1, 2, 3, 3, 3, 5]
(.force false [1, 2, 2, 3, 5, 5]
(.force true [4, 4, 4, 13, 14, 15]
(.force true [4, 4, 4, 15, 17, 18]
(.leaf false [1, 1, 1, 2, 3, 54]))))))))
(.fork 6
(.force false [1, 1, 1, 2, 3, 6]
(.force false [1, 1, 2, 2, 3, 6]
(.force false [1, 2, 2, 3, 3, 6]
(.force false [1, 2, 3, 3, 3, 6]
(.force true [4, 4, 4, 5, 14, 15]
(.force true [4, 5, 5, 5, 17, 18]
(.leaf false [1, 1, 1, 2, 3, 46])))))))
(.fork 7
(.force false [1, 1, 1, 2, 3, 7]
(.force false [1, 2, 3, 3, 3, 7]
(.force true [4, 4, 4, 5, 6, 15]
(.force true [4, 5, 6, 6, 6, 19]
(.leaf false [1, 1, 1, 2, 3, 38])))))
(.force true [4, 4, 4, 5, 6, 7]
(.force true [4, 4, 5, 5, 6, 7]
(.force false [1, 1, 1, 2, 3, 30]
(.force false [1, 1, 1, 2, 30, 31]
(.leaf true [5, 5, 5, 6, 7, 38])))))))))
(.fork 4
(.fork 5
(.force false [1, 1, 1, 2, 4, 5]
(.force false [1, 1, 2, 2, 4, 5]
(.force false [1, 2, 2, 2, 4, 5]
(.force false [1, 2, 2, 4, 4, 5]
(.force false [1, 2, 4, 4, 4, 5]
(.force true [3, 3, 3, 14, 15, 16]
(.force true [3, 3, 3, 16, 18, 20]
(.leaf false [1, 1, 1, 2, 4, 54]))))))))
(.fork 6
(.force false [1, 1, 1, 2, 4, 6]
(.force false [1, 1, 2, 2, 4, 6]
(.force false [1, 2, 2, 2, 4, 6]
(.force false [1, 2, 2, 4, 4, 6]
(.force true [3, 3, 3, 5, 15, 16]
(.force true [3, 5, 5, 5, 17, 19]
(.leaf false [1, 1, 1, 2, 4, 45])))))))
(.fork 7
(.force false [1, 1, 1, 2, 4, 7]
(.force false [1, 1, 2, 4, 4, 7]
(.force true [3, 3, 3, 5, 6, 16]
(.force true [3, 5, 6, 6, 6, 19]
(.leaf false [1, 1, 1, 2, 4, 36])))))
(.force true [3, 3, 3, 5, 6, 7]
(.force true [3, 3, 5, 5, 6, 7]
(.force false [1, 1, 1, 2, 4, 27]
(.force false [1, 1, 1, 2, 27, 29]
(.leaf true [3, 5, 5, 6, 6, 36]))))))))
(.fork 5
(.fork 6
(.force false [1, 1, 1, 2, 5, 6]
(.force false [1, 1, 2, 2, 5, 6]
(.force false [1, 1, 2, 5, 5, 6]
(.force false [1, 2, 2, 5, 5, 6]
(.force true [3, 3, 3, 4, 16, 17]
(.force true [3, 4, 4, 4, 20, 21]
(.leaf false [1, 1, 1, 2, 5, 46])))))))
(.fork 7
(.force false [1, 1, 1, 2, 5, 7]
(.force false [1, 1, 2, 5, 5, 7]
(.force true [3, 3, 3, 4, 6, 17]
(.force true [3, 4, 6, 6, 6, 21]
(.leaf false [1, 1, 1, 2, 5, 36])))))
(.force true [3, 3, 3, 4, 6, 7]
(.force true [3, 3, 4, 4, 6, 7]
(.force false [1, 1, 1, 2, 5, 26]
(.force false [1, 1, 1, 2, 26, 27]
(.leaf true [3, 3, 4, 6, 6, 36])))))))
(.fork 6
(.fork 7
(.force false [1, 1, 1, 2, 6, 7]
(.force false [1, 2, 6, 6, 6, 7]
(.force true [3, 3, 3, 4, 5, 18]
(.force true [3, 3, 4, 4, 5, 28]
(.leaf false [1, 1, 1, 2, 6, 36])))))
(.force true [3, 3, 3, 4, 5, 7]
(.force true [3, 4, 5, 7, 7, 7]
(.force false [1, 1, 1, 2, 6, 25]
(.force false [1, 2, 6, 6, 6, 33]
(.leaf true [3, 3, 3, 4, 5, 36]))))))
(.force true [3, 3, 3, 4, 5, 6]
(.force true [3, 3, 4, 4, 5, 6]
(.force false [1, 1, 1, 2, 24, 25]
(.force false [1, 1, 2, 24, 24, 25]
(.leaf true [4, 4, 4, 5, 6, 54])))))))))
(.fork 3
(.fork 4
(.fork 5
(.force false [1, 1, 1, 3, 4, 5]
(.force false [1, 1, 3, 3, 4, 5]
(.force false [1, 3, 3, 3, 4, 5]
(.force false [1, 3, 3, 4, 4, 5]
(.force false [1, 3, 4, 4, 5, 5]
(.force true [2, 2, 2, 15, 17, 19]
(.force true [2, 2, 2, 19, 20, 22]
(.leaf false [1, 1, 1, 3, 4, 57]))))))))
(.fork 6
(.force false [1, 1, 1, 3, 4, 6]
(.force false [1, 1, 3, 3, 4, 6]
(.force false [1, 3, 3, 3, 4, 6]
(.force true [2, 2, 2, 5, 16, 18]
(.force true [2, 5, 5, 5, 18, 20]
(.leaf false [1, 1, 1, 3, 4, 45]))))))
(.fork 7
(.force false [1, 1, 1, 3, 4, 7]
(.force false [1, 1, 3, 3, 4, 7]
(.force true [2, 2, 2, 5, 6, 17]
(.force true [2, 5, 6, 6, 6, 19]
(.leaf false [1, 1, 1, 3, 4, 34])))))
(.force true [2, 2, 2, 5, 6, 7]
(.force true [2, 5, 6, 7, 7, 7]
(.leaf false [1, 1, 1, 3, 4, 24]))))))
(.fork 5
(.fork 6
(.force false [1, 1, 1, 3, 5, 6]
(.force false [1, 1, 3, 3, 5, 6]
(.force false [1, 3, 3, 3, 5, 6]
(.force false [1, 1, 3, 5, 6, 6]
(.force true [2, 2, 2, 4, 17, 19]
(.force true [2, 4, 4, 4, 21, 22]
(.leaf false [1, 1, 1, 3, 5, 46])))))))
(.fork 7
(.force false [1, 1, 1, 3, 5, 7]
(.force false [1, 1, 3, 3, 5, 7]
(.force false [1, 3, 3, 3, 5, 7]
(.force true [2, 2, 2, 4, 6, 18]
(.force true [6, 6, 6, 18, 20, 22]
(.leaf false [1, 1, 3, 5, 34, 34]))))))
(.force true [2, 2, 2, 4, 6, 7]
(.force true [2, 4, 6, 6, 6, 7]
(.force false [1, 1, 1, 3, 5, 23]
(.force false [1, 3, 5, 5, 5, 31]
(.leaf true [2, 2, 2, 4, 6, 34])))))))
(.fork 6
(.fork 7
(.force false [1, 1, 1, 3, 6, 7]
(.force false [1, 3, 3, 6, 6, 7]
(.force true [2, 2, 2, 4, 5, 19]
(.force true [2, 4, 4, 5, 5, 26]
(.leaf false [1, 1, 1, 3, 6, 34])))))
(.force true [2, 2, 2, 4, 5, 7]
(.force true [2, 4, 4, 5, 5, 7]
(.force false [1, 1, 1, 3, 6, 22]
(.force false [1, 3, 6, 6, 6, 27]
(.leaf true [2, 2, 2, 4, 5, 34]))))))
(.force true [2, 2, 2, 4, 5, 6]
(.force true [2, 2, 4, 4, 5, 6]
(.force true [2, 4, 5, 5, 5, 6]
(.force true [2, 4, 5, 5, 6, 6]
(.force false [1, 1, 1, 3, 21, 23]
(.force false [1, 3, 3, 3, 27, 28]
(.leaf true [2, 2, 2, 4, 5, 50]))))))))))
(.fork 4
(.fork 5
(.fork 6
(.force false [1, 1, 1, 4, 5, 6]
(.force false [1, 1, 4, 4, 5, 6]
(.force false [1, 4, 4, 4, 5, 6]
(.force false [1, 4, 4, 5, 5, 6]
(.force true [2, 2, 2, 3, 18, 21]
(.force true [2, 3, 3, 3, 24, 25]
(.leaf false [1, 1, 1, 4, 5, 48])))))))
(.fork 7
(.force false [1, 1, 1, 4, 5, 7]
(.force false [1, 1, 4, 5, 5, 7]
(.force true [2, 2, 2, 3, 6, 19]
(.force true [2, 3, 6, 6, 6, 23]
(.leaf false [1, 1, 1, 4, 5, 34])))))
(.force true [2, 2, 2, 3, 6, 7]
(.force true [2, 3, 6, 6, 6, 7]
(.force false [1, 1, 1, 4, 5, 22]
(.force false [1, 4, 4, 5, 5, 30]
(.leaf true [2, 2, 2, 3, 6, 34])))))))
(.fork 6
(.fork 7
(.force false [1, 1, 1, 4, 6, 7]
(.force false [1, 4, 6, 6, 6, 7]
(.force true [2, 2, 2, 3, 5, 20]
(.force true [2, 2, 3, 5, 5, 30]
(.leaf false [1, 1, 1, 4, 6, 34])))))
(.force true [2, 2, 2, 3, 5, 7]
(.force true [2, 3, 3, 5, 5, 7]
(.force false [1, 1, 1, 4, 6, 21]
(.force false [1, 4, 6, 6, 6, 25]
(.leaf true [2, 2, 2, 3, 5, 34]))))))
(.force true [2, 2, 2, 3, 5, 6]
(.force true [2, 2, 3, 3, 5, 6]
(.force true [2, 2, 3, 5, 5, 6]
(.force true [2, 3, 5, 5, 5, 6]
(.force false [1, 1, 1, 4, 20, 21]
(.force false [1, 4, 4, 4, 23, 26]
(.leaf true [2, 2, 2, 3, 5, 48])))))))))
(.fork 5
(.fork 6
(.fork 7
(.force false [1, 1, 1, 5, 6, 7]
(.force false [1, 5, 6, 6, 6, 7]
(.force true [2, 2, 2, 3, 4, 21]
(.force true [2, 3, 4, 4, 4, 31]
(.leaf false [1, 1, 1, 5, 6, 34])))))
(.force true [2, 2, 2, 3, 4, 7]
(.force true [2, 3, 3, 4, 4, 7]
(.force false [1, 1, 1, 5, 6, 20]
(.force false [1, 5, 6, 6, 6, 23]
(.leaf true [2, 2, 2, 3, 4, 34]))))))
(.force true [2, 2, 2, 3, 4, 6]
(.force true [2, 2, 3, 3, 4, 6]
(.force true [2, 3, 3, 3, 4, 6]
(.force true [2, 3, 4, 4, 4, 6]
(.force false [1, 1, 1, 5, 19, 20]
(.force false [1, 5, 5, 5, 21, 23]
(.leaf true [2, 2, 2, 3, 4, 47]))))))))
(.force true [2, 2, 2, 3, 4, 5]
(.force true [2, 2, 3, 3, 4, 5]
(.force true [2, 3, 3, 3, 4, 5]
(.force false [1, 1, 1, 18, 19, 20]
(.force false [1, 1, 18, 18, 19, 20]
(.leaf true [2, 3, 4, 4, 4, 60]))))))))))

theorem case46 : Forces false 6 4 (N 6 4) :=
  certified witness (by decide +kernel)
#print axioms case46
end Schur
