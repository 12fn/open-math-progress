import Checker
namespace Schur
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
private def witness : Tree :=
(.fork 2
(.fork 3
(.fork 4
(.force false [1, 1, 2, 3, 4]
(.force false [1, 2, 2, 3, 4]
(.force false [1, 2, 3, 3, 4]
(.force false [1, 2, 3, 4, 4]
(.force true [11, 11, 12, 13, 14]
(.force false [1, 1, 2, 3, 61]
(.fork 5
(.force false [2, 2, 3, 4, 5]
(.leaf true [12, 13, 13, 14, 16]))
(.force true [11, 11, 12, 13, 5]
(.leaf false [1, 2, 3, 3, 52])))))))))
(.fork 5
(.force false [1, 1, 2, 3, 5]
(.force false [1, 2, 2, 3, 5]
(.force false [1, 2, 3, 3, 5]
(.force true [4, 4, 12, 13, 14]
(.force true [4, 12, 12, 13, 14]
(.leaf false [1, 2, 2, 3, 47]))))))
(.fork 6
(.force false [1, 1, 2, 3, 6]
(.force false [1, 2, 2, 3, 6]
(.force false [1, 2, 3, 3, 6]
(.force false [1, 2, 3, 6, 6]
(.force true [4, 4, 5, 13, 14]
(.force true [4, 5, 5, 15, 18]
(.leaf false [1, 1, 2, 3, 40])))))))
(.fork 7
(.force false [1, 1, 2, 3, 7]
(.force false [1, 2, 3, 7, 7]
(.force true [4, 4, 5, 6, 14]
(.force true [4, 5, 5, 6, 20]
(.leaf false [1, 1, 2, 3, 33])))))
(.force true [4, 4, 5, 6, 7]
(.force true [4, 5, 5, 6, 7]
(.force false [1, 1, 2, 3, 26]
(.force false [1, 1, 2, 26, 27]
(.leaf true [5, 6, 6, 7, 33])))))))))
(.fork 4
(.fork 5
(.force false [1, 1, 2, 4, 5]
(.force false [1, 2, 2, 4, 5]
(.force false [1, 2, 4, 4, 5]
(.force true [3, 3, 13, 14, 16]
(.force true [3, 13, 14, 14, 16]
(.leaf false [1, 2, 4, 4, 49]))))))
(.fork 6
(.force false [1, 1, 2, 4, 6]
(.force false [1, 2, 2, 4, 6]
(.force false [1, 2, 4, 4, 6]
(.force false [1, 2, 4, 6, 6]
(.force true [3, 3, 5, 14, 15]
(.force true [3, 5, 5, 17, 19]
(.leaf false [1, 2, 2, 4, 40])))))))
(.fork 7
(.force false [1, 1, 2, 4, 7]
(.force false [1, 2, 4, 7, 7]
(.force true [3, 3, 5, 6, 15]
(.force true [3, 5, 5, 6, 21]
(.leaf false [1, 1, 2, 4, 32])))))
(.force true [3, 3, 5, 6, 7]
(.force false [1, 1, 2, 4, 24]
(.force false [1, 2, 4, 24, 24]
(.leaf true [5, 5, 6, 7, 32])))))))
(.fork 5
(.fork 6
(.force false [1, 1, 2, 5, 6]
(.force false [1, 2, 2, 5, 6]
(.force false [1, 2, 5, 5, 6]
(.force false [1, 2, 5, 6, 6]
(.force true [3, 3, 4, 15, 16]
(.force true [3, 4, 4, 19, 20]
(.leaf false [1, 1, 2, 5, 41])))))))
(.fork 7
(.force false [1, 1, 2, 5, 7]
(.force false [1, 2, 5, 7, 7]
(.force true [3, 3, 4, 6, 16]
(.force true [3, 4, 6, 6, 22]
(.leaf false [1, 1, 2, 5, 32])))))
(.force true [3, 3, 4, 6, 7]
(.force true [3, 4, 4, 6, 7]
(.force false [1, 1, 2, 5, 23]
(.force false [1, 1, 2, 23, 24]
(.leaf true [3, 4, 6, 6, 32])))))))
(.fork 6
(.fork 7
(.force false [1, 1, 2, 6, 7]
(.force false [1, 2, 2, 6, 7]
(.force true [3, 3, 4, 5, 17]
(.force true [4, 5, 5, 17, 18]
(.leaf false [2, 2, 6, 7, 32])))))
(.force true [3, 3, 4, 5, 7]
(.force true [3, 4, 4, 5, 7]
(.force false [1, 1, 2, 6, 22]
(.force false [1, 1, 2, 22, 23]
(.leaf true [3, 4, 5, 5, 32]))))))
(.force true [3, 3, 4, 5, 6]
(.force true [3, 4, 4, 5, 6]
(.force false [1, 1, 2, 21, 22]
(.force false [1, 2, 21, 21, 22]
(.leaf true [4, 5, 5, 6, 47])))))))))
(.fork 3
(.fork 4
(.fork 5
(.force false [1, 1, 3, 4, 5]
(.force false [1, 3, 3, 4, 5]
(.force false [1, 3, 4, 4, 5]
(.force true [2, 2, 14, 16, 17]
(.force true [2, 14, 14, 16, 17]
(.leaf false [1, 3, 4, 4, 51]))))))
(.fork 6
(.force false [1, 1, 3, 4, 6]
(.force false [1, 3, 3, 4, 6]
(.force false [1, 3, 4, 4, 6]
(.force false [1, 3, 4, 6, 6]
(.force true [2, 2, 5, 15, 17]
(.force true [2, 5, 5, 18, 20]
(.leaf false [1, 1, 3, 4, 41])))))))
(.fork 7
(.force false [1, 1, 3, 4, 7]
(.force false [1, 3, 4, 7, 7]
(.force true [2, 2, 5, 6, 16]
(.force true [2, 5, 5, 6, 22]
(.leaf false [1, 1, 3, 4, 31])))))
(.force true [2, 2, 5, 6, 7]
(.force true [2, 5, 5, 6, 7]
(.force false [1, 1, 3, 4, 22]
(.force false [1, 3, 3, 22, 25]
(.leaf true [5, 5, 6, 7, 31]))))))))
(.fork 5
(.fork 6
(.force false [1, 1, 3, 5, 6]
(.force false [1, 3, 3, 5, 6]
(.force true [2, 2, 4, 16, 18]
(.force true [2, 4, 16, 16, 18]
(.leaf false [1, 3, 5, 5, 42])))))
(.fork 7
(.force false [1, 1, 3, 5, 7]
(.force false [1, 3, 5, 7, 7]
(.force true [2, 2, 4, 6, 17]
(.force true [2, 4, 6, 6, 23]
(.leaf false [1, 1, 3, 5, 31])))))
(.force true [2, 2, 4, 6, 7]
(.force true [2, 4, 4, 6, 7]
(.force false [1, 1, 3, 5, 21]
(.force false [1, 1, 3, 21, 23]
(.leaf true [2, 4, 6, 6, 31])))))))
(.fork 6
(.fork 7
(.force false [1, 1, 3, 6, 7]
(.force true [2, 2, 4, 5, 18]
(.force true [2, 4, 5, 18, 18]
(.leaf false [1, 3, 6, 6, 31]))))
(.force true [2, 2, 4, 5, 7]
(.force true [2, 4, 4, 5, 7]
(.force false [1, 1, 3, 6, 20]
(.force false [1, 1, 3, 20, 22]
(.leaf true [2, 4, 5, 5, 31]))))))
(.force true [2, 2, 4, 5, 6]
(.force true [2, 4, 4, 5, 6]
(.force true [2, 4, 5, 5, 6]
(.force false [1, 1, 3, 19, 21]
(.force false [1, 3, 19, 19, 22]
(.leaf true [4, 4, 5, 6, 45])))))))))
(.fork 4
(.fork 5
(.fork 6
(.force false [1, 1, 4, 5, 6]
(.force false [1, 4, 4, 5, 6]
(.force true [2, 2, 3, 17, 20]
(.force true [2, 3, 17, 17, 20]
(.leaf false [1, 4, 5, 5, 44])))))
(.fork 7
(.force false [1, 1, 4, 5, 7]
(.force false [1, 4, 4, 5, 7]
(.force true [2, 2, 3, 6, 18]
(.force true [2, 2, 3, 18, 21]
(.leaf false [1, 4, 5, 5, 31])))))
(.force true [2, 2, 3, 6, 7]
(.force true [2, 3, 3, 6, 7]
(.force false [1, 1, 4, 5, 20]
(.force false [1, 1, 5, 20, 21]
(.leaf true [2, 3, 6, 6, 31])))))))
(.fork 6
(.fork 7
(.force false [1, 1, 4, 6, 7]
(.force true [2, 2, 3, 5, 19]
(.force true [2, 3, 5, 19, 19]
(.leaf false [1, 4, 6, 6, 31]))))
(.force true [2, 2, 3, 5, 7]
(.force true [2, 3, 3, 5, 7]
(.force false [1, 1, 4, 6, 19]
(.force false [1, 1, 4, 19, 20]
(.leaf true [2, 2, 3, 7, 31]))))))
(.force true [2, 2, 3, 5, 6]
(.force true [2, 3, 3, 5, 6]
(.force false [1, 1, 4, 18, 19]
(.force false [1, 4, 18, 18, 19]
(.leaf true [3, 3, 5, 6, 43])))))))
(.fork 5
(.fork 6
(.fork 7
(.force false [1, 1, 5, 6, 7]
(.force true [2, 2, 3, 4, 20]
(.force true [2, 3, 4, 20, 20]
(.leaf false [1, 5, 6, 6, 31]))))
(.force true [2, 2, 3, 4, 7]
(.force true [2, 3, 3, 4, 7]
(.force false [1, 1, 5, 6, 18]
(.force false [1, 1, 5, 18, 19]
(.leaf true [2, 3, 4, 4, 31]))))))
(.force true [2, 2, 3, 4, 6]
(.force true [2, 3, 3, 4, 6]
(.force true [2, 3, 4, 4, 6]
(.force false [1, 1, 5, 17, 18]
(.force false [1, 1, 17, 18, 19]
(.leaf true [2, 3, 3, 6, 42])))))))
(.force true [2, 2, 3, 4, 5]
(.force true [2, 3, 3, 4, 5]
(.force true [2, 3, 4, 4, 5]
(.force false [1, 1, 16, 17, 18]
(.force false [1, 16, 16, 17, 18]
(.leaf true [3, 3, 4, 5, 53]))))))))))

theorem case45 : Forces false 5 4 (N 5 4) :=
  certified witness (by decide +kernel)
#print axioms case45
end Schur
