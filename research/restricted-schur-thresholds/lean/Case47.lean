import Checker
namespace Schur
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
private def witness : Tree :=
(.fork 2
(.fork 3
(.fork 4
(.force false [1, 1, 1, 1, 2, 3, 4]
(.force false [1, 1, 1, 2, 2, 3, 4]
(.force false [1, 1, 2, 2, 2, 3, 4]
(.force false [1, 2, 2, 2, 2, 3, 4]
(.force true [13, 13, 13, 13, 14, 15, 16]
(.force true [13, 14, 15, 16, 16, 16, 16]
(.leaf false [1, 1, 1, 1, 2, 3, 97])))))))
(.fork 5
(.force false [1, 1, 1, 1, 2, 3, 5]
(.force false [1, 1, 1, 2, 2, 3, 5]
(.force false [1, 1, 2, 2, 2, 3, 5]
(.force false [1, 2, 2, 2, 2, 3, 5]
(.force false [1, 2, 2, 2, 3, 3, 5]
(.force false [1, 2, 2, 3, 3, 3, 5]
(.force true [4, 4, 4, 4, 14, 15, 16]
(.force true [4, 4, 4, 4, 17, 18, 19]
(.leaf false [1, 1, 1, 1, 2, 3, 61])))))))))
(.fork 6
(.force false [1, 1, 1, 1, 2, 3, 6]
(.force false [1, 1, 1, 2, 2, 3, 6]
(.force false [1, 2, 2, 2, 2, 3, 6]
(.force false [1, 2, 2, 2, 3, 3, 6]
(.force true [4, 4, 4, 4, 5, 15, 16]
(.force true [4, 5, 5, 5, 5, 18, 19]
(.leaf false [1, 1, 1, 1, 2, 3, 52])))))))
(.fork 7
(.force false [1, 1, 1, 1, 2, 3, 7]
(.force false [1, 2, 2, 2, 2, 3, 7]
(.force true [4, 4, 4, 4, 5, 6, 16]
(.force true [4, 5, 6, 6, 6, 6, 19]
(.leaf false [1, 1, 1, 1, 2, 3, 43])))))
(.force true [4, 4, 4, 4, 5, 6, 7]
(.force true [4, 5, 6, 7, 7, 7, 7]
(.leaf false [1, 1, 1, 1, 2, 3, 34])))))))
(.fork 4
(.fork 5
(.force false [1, 1, 1, 1, 2, 4, 5]
(.force false [1, 1, 1, 2, 2, 4, 5]
(.force false [1, 1, 2, 2, 2, 4, 5]
(.force false [1, 2, 2, 2, 2, 4, 5]
(.force false [1, 1, 2, 2, 4, 4, 5]
(.force false [1, 1, 2, 4, 4, 4, 5]
(.force true [3, 3, 3, 3, 15, 16, 17]
(.force true [3, 3, 3, 3, 18, 19, 21]
(.leaf false [1, 1, 1, 1, 2, 4, 60])))))))))
(.fork 6
(.force false [1, 1, 1, 1, 2, 4, 6]
(.force false [1, 1, 1, 2, 2, 4, 6]
(.force false [1, 1, 2, 2, 2, 4, 6]
(.force false [1, 2, 2, 2, 2, 4, 6]
(.force true [3, 3, 3, 3, 5, 16, 17]
(.force true [3, 5, 5, 5, 5, 18, 19]
(.leaf false [1, 1, 1, 1, 2, 4, 50])))))))
(.fork 7
(.force false [1, 1, 1, 1, 2, 4, 7]
(.force false [1, 1, 1, 2, 2, 4, 7]
(.force true [3, 3, 3, 3, 5, 6, 17]
(.force true [3, 5, 6, 6, 6, 6, 18]
(.leaf false [1, 1, 1, 1, 2, 4, 40])))))
(.force true [3, 3, 3, 3, 5, 6, 7]
(.force true [3, 5, 6, 6, 6, 7, 7]
(.leaf false [1, 1, 1, 1, 2, 4, 30]))))))
(.fork 5
(.fork 6
(.force false [1, 1, 1, 1, 2, 5, 6]
(.force false [1, 1, 1, 2, 2, 5, 6]
(.force false [1, 1, 1, 2, 5, 5, 6]
(.force false [1, 1, 2, 2, 5, 5, 6]
(.force true [3, 3, 3, 3, 4, 17, 18]
(.force true [3, 4, 4, 4, 4, 21, 22]
(.leaf false [1, 1, 1, 1, 2, 5, 51])))))))
(.fork 7
(.force false [1, 1, 1, 1, 2, 5, 7]
(.force false [1, 1, 2, 2, 2, 5, 7]
(.force true [3, 3, 3, 3, 4, 6, 18]
(.force true [3, 4, 6, 6, 6, 6, 20]
(.leaf false [1, 1, 1, 1, 2, 5, 40])))))
(.force true [3, 3, 3, 3, 4, 6, 7]
(.force true [3, 4, 6, 6, 7, 7, 7]
(.leaf false [1, 1, 1, 1, 2, 5, 29])))))
(.fork 6
(.fork 7
(.force false [1, 1, 1, 1, 2, 6, 7]
(.force false [1, 1, 2, 2, 6, 6, 7]
(.force true [3, 3, 3, 3, 4, 5, 19]
(.force true [3, 4, 5, 5, 5, 5, 25]
(.leaf false [1, 1, 1, 1, 2, 6, 40])))))
(.force true [3, 3, 3, 3, 4, 5, 7]
(.force true [3, 4, 5, 7, 7, 7, 7]
(.leaf false [1, 1, 1, 1, 2, 6, 28]))))
(.force true [3, 3, 3, 3, 4, 5, 6]
(.force true [3, 3, 3, 4, 4, 5, 6]
(.force false [1, 1, 1, 1, 2, 27, 28]
(.force false [1, 1, 1, 2, 27, 27, 28]
(.leaf true [3, 4, 4, 5, 5, 5, 61])))))))))
(.fork 3
(.fork 4
(.fork 5
(.force false [1, 1, 1, 1, 3, 4, 5]
(.force false [1, 1, 1, 3, 3, 4, 5]
(.force false [1, 1, 3, 3, 3, 4, 5]
(.force false [1, 3, 3, 3, 3, 4, 5]
(.force false [1, 3, 3, 3, 4, 4, 5]
(.force true [2, 2, 2, 2, 16, 18, 20]
(.force true [2, 2, 2, 2, 20, 22, 23]
(.leaf false [1, 1, 1, 1, 3, 4, 62]))))))))
(.fork 6
(.force false [1, 1, 1, 1, 3, 4, 6]
(.force false [1, 1, 1, 3, 3, 4, 6]
(.force false [1, 1, 3, 3, 3, 4, 6]
(.force true [2, 2, 2, 2, 5, 17, 19]
(.force true [2, 5, 5, 5, 5, 17, 21]
(.leaf false [1, 1, 1, 1, 3, 4, 49]))))))
(.fork 7
(.force false [1, 1, 1, 1, 3, 4, 7]
(.force true [2, 2, 2, 2, 5, 6, 18]
(.force true [2, 5, 5, 6, 6, 6, 18]
(.leaf false [1, 1, 1, 1, 3, 4, 37]))))
(.force true [2, 2, 2, 2, 5, 6, 7]
(.force true [2, 5, 5, 6, 6, 6, 7]
(.leaf false [1, 1, 1, 1, 3, 4, 26]))))))
(.fork 5
(.fork 6
(.force false [1, 1, 1, 1, 3, 5, 6]
(.force false [1, 1, 1, 3, 3, 5, 6]
(.force false [1, 3, 3, 3, 3, 5, 6]
(.force true [2, 2, 2, 2, 4, 18, 20]
(.force true [2, 4, 4, 4, 4, 20, 24]
(.leaf false [1, 1, 1, 1, 3, 5, 50]))))))
(.fork 7
(.force false [1, 1, 1, 1, 3, 5, 7]
(.force false [1, 3, 5, 7, 7, 7, 7]
(.leaf true [2, 2, 2, 2, 4, 6, 19])))
(.force true [2, 2, 2, 2, 4, 6, 7]
(.force true [2, 4, 6, 6, 6, 6, 7]
(.leaf false [1, 1, 1, 1, 3, 5, 25])))))
(.fork 6
(.fork 7
(.force false [1, 1, 1, 1, 3, 6, 7]
(.force false [1, 3, 6, 6, 7, 7, 7]
(.leaf true [2, 2, 2, 2, 4, 5, 20])))
(.force true [2, 2, 2, 2, 4, 5, 7]
(.force true [2, 4, 5, 5, 7, 7, 7]
(.leaf false [1, 1, 1, 1, 3, 6, 24]))))
(.force true [2, 2, 2, 2, 4, 5, 6]
(.force true [2, 2, 2, 4, 4, 5, 6]
(.force true [2, 4, 4, 4, 4, 5, 6]
(.force true [2, 4, 4, 4, 5, 5, 6]
(.force false [1, 1, 1, 1, 3, 23, 25]
(.force false [1, 3, 3, 3, 3, 29, 30]
(.leaf true [2, 2, 2, 2, 4, 5, 55]))))))))))
(.fork 4
(.fork 5
(.fork 6
(.force false [1, 1, 1, 1, 4, 5, 6]
(.force false [1, 1, 1, 4, 4, 5, 6]
(.force false [1, 1, 4, 4, 4, 5, 6]
(.force false [1, 4, 4, 4, 4, 5, 6]
(.force true [2, 2, 2, 2, 3, 19, 22]
(.force true [2, 2, 2, 3, 3, 25, 28]
(.leaf false [1, 1, 1, 1, 4, 5, 52])))))))
(.fork 7
(.force false [1, 1, 1, 1, 4, 5, 7]
(.force false [1, 4, 5, 7, 7, 7, 7]
(.leaf true [2, 2, 2, 3, 3, 6, 20])))
(.force true [2, 2, 2, 2, 3, 6, 7]
(.force true [2, 3, 6, 6, 6, 7, 7]
(.leaf false [1, 1, 1, 1, 4, 5, 24])))))
(.fork 6
(.fork 7
(.force false [1, 1, 1, 1, 4, 6, 7]
(.force false [1, 4, 6, 6, 6, 7, 7]
(.leaf true [2, 2, 2, 2, 3, 5, 21])))
(.force true [2, 2, 2, 3, 3, 5, 7]
(.force true [2, 3, 5, 7, 7, 7, 7]
(.leaf false [1, 1, 1, 1, 4, 6, 24]))))
(.force true [2, 2, 2, 2, 3, 5, 6]
(.force true [2, 2, 2, 3, 3, 5, 6]
(.force true [2, 3, 3, 3, 3, 5, 6]
(.force true [2, 3, 3, 3, 5, 5, 6]
(.force false [1, 1, 1, 1, 4, 22, 23]
(.force false [1, 4, 4, 4, 4, 25, 27]
(.leaf true [2, 2, 2, 2, 3, 5, 53])))))))))
(.fork 5
(.fork 6
(.fork 7
(.force false [1, 1, 1, 1, 5, 6, 7]
(.force false [1, 5, 6, 6, 6, 6, 7]
(.leaf true [2, 2, 2, 2, 3, 4, 22])))
(.force true [2, 2, 2, 2, 3, 4, 7]
(.force true [2, 3, 4, 7, 7, 7, 7]
(.leaf false [1, 1, 1, 1, 5, 6, 22]))))
(.force true [2, 2, 2, 2, 3, 4, 6]
(.force true [2, 2, 2, 3, 3, 4, 6]
(.force true [2, 3, 3, 3, 3, 4, 6]
(.force false [1, 1, 1, 1, 5, 21, 22]
(.force false [1, 5, 5, 5, 5, 22, 24]
(.leaf true [2, 2, 2, 2, 3, 4, 52])))))))
(.force true [2, 2, 2, 2, 3, 4, 5]
(.force true [2, 2, 2, 3, 3, 4, 5]
(.force true [2, 2, 3, 3, 3, 4, 5]
(.force true [2, 3, 3, 4, 4, 4, 5]
(.force true [2, 3, 4, 4, 4, 4, 5]
(.force true [2, 3, 4, 4, 4, 5, 5]
(.force false [1, 1, 1, 1, 20, 21, 22]
(.force false [1, 1, 1, 1, 25, 26, 27]
(.leaf true [2, 2, 2, 2, 3, 4, 67])))))))))))))

theorem case47 : Forces false 7 4 (N 7 4) :=
  certified witness (by decide +kernel)
#print axioms case47
end Schur
