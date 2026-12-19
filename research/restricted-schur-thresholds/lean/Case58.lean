import Checker
namespace Schur
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
private def witness : Tree :=
(.fork 2
(.fork 3
(.fork 4
(.fork 5
(.force false [1, 1, 1, 1, 2, 3, 4, 5]
(.force false [1, 1, 1, 2, 2, 3, 4, 5]
(.force false [1, 1, 2, 2, 2, 3, 4, 5]
(.force false [1, 2, 2, 2, 2, 3, 4, 5]
(.force false [1, 2, 2, 2, 3, 3, 4, 5]
(.force false [1, 2, 2, 3, 3, 3, 4, 5]
(.force true [18, 18, 18, 18, 19, 20, 21, 22]
(.force true [19, 20, 20, 21, 21, 21, 22, 23]
(.leaf false [1, 1, 1, 1, 2, 3, 4, 154])))))))))
(.fork 6
(.force false [1, 1, 1, 1, 2, 3, 4, 6]
(.force false [1, 1, 1, 2, 2, 3, 4, 6]
(.force false [1, 1, 2, 2, 2, 3, 4, 6]
(.force false [1, 2, 2, 2, 2, 3, 4, 6]
(.force false [1, 2, 2, 2, 3, 3, 4, 6]
(.force false [1, 2, 2, 3, 3, 3, 4, 6]
(.force false [1, 2, 3, 3, 3, 4, 4, 6]
(.force true [5, 5, 5, 5, 19, 20, 21, 22]
(.force true [5, 5, 5, 5, 22, 23, 24, 26]
(.leaf false [1, 1, 1, 1, 2, 3, 4, 102]))))))))))
(.fork 7
(.force false [1, 1, 1, 1, 2, 3, 4, 7]
(.force false [1, 1, 1, 2, 2, 3, 4, 7]
(.force false [1, 1, 2, 2, 2, 3, 4, 7]
(.force false [1, 2, 2, 2, 2, 3, 4, 7]
(.force false [1, 2, 2, 2, 3, 3, 4, 7]
(.force false [1, 2, 3, 3, 3, 3, 4, 7]
(.force true [5, 5, 5, 5, 6, 20, 21, 22]
(.force true [5, 6, 6, 6, 6, 23, 24, 26]
(.leaf false [1, 1, 1, 1, 2, 3, 4, 89])))))))))
(.fork 8
(.force false [1, 1, 1, 1, 2, 3, 4, 8]
(.force false [1, 1, 1, 2, 2, 3, 4, 8]
(.force false [1, 2, 2, 2, 2, 3, 4, 8]
(.force false [1, 2, 2, 3, 3, 3, 4, 8]
(.force true [5, 5, 5, 5, 6, 7, 21, 22]
(.force true [5, 6, 7, 7, 7, 7, 24, 26]
(.leaf false [1, 1, 1, 1, 2, 3, 4, 76])))))))
(.fork 9
(.force false [1, 1, 1, 1, 2, 3, 4, 9]
(.force false [1, 2, 2, 2, 3, 3, 4, 9]
(.force true [5, 5, 5, 5, 6, 7, 8, 22]
(.force true [5, 6, 7, 8, 8, 8, 8, 26]
(.leaf false [1, 1, 1, 1, 2, 3, 4, 63])))))
(.force true [5, 5, 5, 5, 6, 7, 8, 9]
(.force true [5, 5, 5, 6, 6, 7, 8, 9]
(.force false [1, 1, 1, 1, 2, 3, 4, 50]
(.force false [1, 1, 1, 1, 2, 3, 50, 51]
(.leaf true [5, 6, 7, 7, 7, 7, 8, 63]))))))))))
(.fork 5
(.fork 6
(.force false [1, 1, 1, 1, 2, 3, 5, 6]
(.force false [1, 1, 1, 2, 2, 3, 5, 6]
(.force false [1, 1, 2, 2, 2, 3, 5, 6]
(.force false [1, 2, 2, 2, 2, 3, 5, 6]
(.force false [1, 2, 2, 2, 3, 3, 5, 6]
(.force false [1, 2, 3, 3, 3, 3, 5, 6]
(.force false [1, 2, 2, 3, 3, 5, 5, 6]
(.force true [4, 4, 4, 4, 20, 21, 22, 23]
(.force true [4, 4, 4, 4, 23, 24, 26, 27]
(.leaf false [1, 1, 1, 1, 2, 3, 5, 102]))))))))))
(.fork 7
(.force false [1, 1, 1, 1, 2, 3, 5, 7]
(.force false [1, 1, 1, 2, 2, 3, 5, 7]
(.force false [1, 1, 2, 2, 2, 3, 5, 7]
(.force false [1, 2, 2, 2, 3, 3, 5, 7]
(.force false [1, 2, 2, 3, 3, 3, 5, 7]
(.force true [4, 4, 4, 4, 6, 21, 22, 23]
(.force true [4, 6, 6, 6, 6, 23, 25, 26]
(.leaf false [1, 1, 1, 1, 2, 3, 5, 88]))))))))
(.fork 8
(.force false [1, 1, 1, 1, 2, 3, 5, 8]
(.force false [1, 1, 1, 2, 2, 3, 5, 8]
(.force false [1, 1, 2, 2, 2, 3, 5, 8]
(.force false [1, 2, 2, 2, 3, 3, 5, 8]
(.force true [4, 4, 4, 4, 6, 7, 22, 23]
(.force true [4, 6, 7, 7, 7, 7, 24, 26]
(.leaf false [1, 1, 1, 1, 2, 3, 5, 74])))))))
(.fork 9
(.force false [1, 1, 1, 1, 2, 3, 5, 9]
(.force false [1, 1, 2, 2, 2, 3, 5, 9]
(.force true [4, 4, 4, 4, 6, 7, 8, 23]
(.force true [4, 6, 7, 8, 8, 8, 8, 25]
(.leaf false [1, 1, 1, 1, 2, 3, 5, 60])))))
(.force true [4, 4, 4, 4, 6, 7, 8, 9]
(.force true [4, 6, 7, 8, 8, 9, 9, 9]
(.leaf false [1, 1, 1, 1, 2, 3, 5, 46])))))))
(.fork 6
(.fork 7
(.force false [1, 1, 1, 1, 2, 3, 6, 7]
(.force false [1, 1, 1, 2, 2, 3, 6, 7]
(.force false [1, 1, 2, 2, 2, 3, 6, 7]
(.force false [1, 2, 2, 2, 3, 3, 6, 7]
(.force false [1, 2, 2, 3, 3, 3, 6, 7]
(.force false [1, 2, 3, 3, 3, 3, 6, 7]
(.force true [4, 4, 4, 4, 5, 22, 23, 24]
(.force true [4, 5, 5, 5, 5, 26, 27, 28]
(.leaf false [1, 1, 1, 1, 2, 3, 6, 90])))))))))
(.fork 8
(.force false [1, 1, 1, 1, 2, 3, 6, 8]
(.force false [1, 1, 1, 2, 2, 3, 6, 8]
(.force false [1, 2, 2, 2, 2, 3, 6, 8]
(.force false [1, 2, 2, 2, 3, 3, 6, 8]
(.force true [4, 4, 4, 4, 5, 7, 23, 24]
(.force true [4, 5, 7, 7, 7, 7, 26, 27]
(.leaf false [1, 1, 1, 1, 2, 3, 6, 75])))))))
(.fork 9
(.force false [1, 1, 1, 1, 2, 3, 6, 9]
(.force false [1, 2, 2, 2, 2, 3, 6, 9]
(.force true [4, 4, 4, 4, 5, 7, 8, 24]
(.force true [4, 5, 7, 8, 8, 8, 8, 27]
(.leaf false [1, 1, 1, 1, 2, 3, 6, 60])))))
(.force true [4, 4, 4, 4, 5, 7, 8, 9]
(.force true [4, 5, 7, 8, 9, 9, 9, 9]
(.leaf false [1, 1, 1, 1, 2, 3, 6, 45]))))))
(.fork 7
(.fork 8
(.force false [1, 1, 1, 1, 2, 3, 7, 8]
(.force false [1, 1, 1, 2, 2, 3, 7, 8]
(.force false [1, 2, 2, 3, 3, 3, 7, 8]
(.force false [1, 2, 3, 3, 3, 3, 7, 8]
(.force true [4, 4, 4, 4, 5, 6, 24, 25]
(.force true [4, 5, 6, 6, 6, 6, 29, 30]
(.leaf false [1, 1, 1, 1, 2, 3, 7, 76])))))))
(.fork 9
(.force false [1, 1, 1, 1, 2, 3, 7, 9]
(.force false [1, 2, 2, 2, 3, 3, 7, 9]
(.force true [4, 4, 4, 4, 5, 6, 8, 25]
(.force true [4, 5, 6, 8, 8, 8, 8, 29]
(.leaf false [1, 1, 1, 1, 2, 3, 7, 60])))))
(.force true [4, 4, 4, 4, 5, 6, 8, 9]
(.force true [4, 4, 4, 5, 5, 6, 8, 9]
(.force false [1, 1, 1, 1, 2, 3, 7, 44]
(.force false [1, 1, 1, 1, 2, 3, 44, 45]
(.leaf true [4, 5, 5, 5, 5, 6, 8, 60])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 1, 2, 3, 8, 9]
(.force false [1, 1, 2, 2, 3, 8, 8, 9]
(.force true [4, 4, 4, 4, 5, 6, 7, 26]
(.force true [4, 5, 6, 7, 7, 7, 7, 34]
(.leaf false [1, 1, 1, 1, 2, 3, 8, 60])))))
(.force true [4, 4, 4, 4, 5, 6, 7, 9]
(.force true [4, 5, 6, 7, 7, 9, 9, 9]
(.force false [1, 1, 1, 1, 2, 3, 8, 43]
(.force false [1, 2, 3, 8, 8, 8, 8, 56]
(.leaf true [4, 4, 4, 4, 5, 6, 7, 60]))))))
(.force true [4, 4, 4, 4, 5, 6, 7, 8]
(.force true [4, 4, 4, 5, 5, 6, 7, 8]
(.force false [1, 1, 1, 1, 2, 3, 42, 43]
(.force false [1, 1, 1, 2, 3, 42, 42, 43]
(.leaf true [4, 5, 6, 6, 6, 7, 7, 94]))))))))))
(.fork 4
(.fork 5
(.fork 6
(.force false [1, 1, 1, 1, 2, 4, 5, 6]
(.force false [1, 1, 1, 2, 2, 4, 5, 6]
(.force false [1, 1, 2, 2, 2, 4, 5, 6]
(.force false [1, 2, 2, 2, 2, 4, 5, 6]
(.force false [1, 2, 2, 2, 4, 4, 5, 6]
(.force false [1, 1, 2, 4, 4, 4, 5, 6]
(.force false [1, 2, 2, 4, 4, 4, 5, 6]
(.force true [3, 3, 3, 3, 21, 22, 23, 24]
(.force true [3, 3, 3, 3, 24, 26, 27, 28]
(.leaf false [1, 1, 1, 1, 2, 4, 5, 102]))))))))))
(.fork 7
(.force false [1, 1, 1, 1, 2, 4, 5, 7]
(.force false [1, 1, 1, 2, 2, 4, 5, 7]
(.force false [1, 1, 2, 2, 2, 4, 5, 7]
(.force false [1, 2, 2, 2, 2, 4, 5, 7]
(.force false [1, 1, 2, 2, 4, 4, 5, 7]
(.force true [3, 3, 3, 3, 6, 22, 23, 24]
(.force true [3, 6, 6, 6, 6, 24, 25, 26]
(.leaf false [1, 1, 1, 1, 2, 4, 5, 87]))))))))
(.fork 8
(.force false [1, 1, 1, 1, 2, 4, 5, 8]
(.force false [1, 1, 1, 2, 2, 4, 5, 8]
(.force false [1, 2, 2, 2, 2, 4, 5, 8]
(.force true [3, 3, 3, 3, 6, 7, 23, 24]
(.force true [3, 6, 7, 7, 7, 7, 24, 26]
(.leaf false [1, 1, 1, 1, 2, 4, 5, 72]))))))
(.fork 9
(.force false [1, 1, 1, 1, 2, 4, 5, 9]
(.force true [3, 3, 3, 3, 6, 7, 8, 24]
(.force true [3, 6, 7, 8, 8, 8, 8, 24]
(.leaf false [1, 1, 1, 1, 2, 4, 5, 57]))))
(.force true [3, 3, 3, 3, 6, 7, 8, 9]
(.force true [3, 6, 7, 8, 8, 8, 8, 9]
(.leaf false [1, 1, 1, 1, 2, 4, 5, 42])))))))
(.fork 6
(.fork 7
(.force false [1, 1, 1, 1, 2, 4, 6, 7]
(.force false [1, 1, 1, 2, 2, 4, 6, 7]
(.force false [1, 1, 2, 2, 2, 4, 6, 7]
(.force false [1, 2, 2, 2, 2, 4, 6, 7]
(.force false [1, 1, 2, 2, 4, 4, 6, 7]
(.force false [1, 1, 2, 4, 4, 4, 6, 7]
(.force true [3, 3, 3, 3, 5, 23, 24, 25]
(.force true [3, 5, 5, 5, 5, 26, 27, 29]
(.leaf false [1, 1, 1, 1, 2, 4, 6, 89])))))))))
(.fork 8
(.force false [1, 1, 1, 1, 2, 4, 6, 8]
(.force false [1, 1, 1, 2, 2, 4, 6, 8]
(.force false [1, 1, 2, 2, 2, 4, 6, 8]
(.force false [1, 2, 2, 2, 2, 4, 6, 8]
(.force true [3, 3, 3, 3, 5, 7, 24, 25]
(.force true [3, 5, 7, 7, 7, 7, 26, 27]
(.leaf false [1, 1, 1, 1, 2, 4, 6, 73])))))))
(.fork 9
(.force false [1, 1, 1, 1, 2, 4, 6, 9]
(.force false [1, 1, 1, 2, 2, 4, 6, 9]
(.force true [3, 3, 3, 3, 5, 7, 8, 25]
(.force true [3, 5, 7, 8, 8, 8, 8, 26]
(.leaf false [1, 1, 1, 1, 2, 4, 6, 57])))))
(.force true [3, 3, 3, 3, 5, 7, 8, 9]
(.force true [3, 5, 7, 8, 8, 8, 9, 9]
(.leaf false [1, 1, 1, 1, 2, 4, 6, 41]))))))
(.fork 7
(.fork 8
(.force false [1, 1, 1, 1, 2, 4, 7, 8]
(.force false [1, 1, 1, 2, 2, 4, 7, 8]
(.force false [1, 1, 2, 2, 4, 4, 7, 8]
(.force false [1, 2, 2, 2, 4, 4, 7, 8]
(.force true [3, 3, 3, 3, 5, 6, 25, 26]
(.force true [3, 5, 6, 6, 6, 6, 29, 30]
(.leaf false [1, 1, 1, 1, 2, 4, 7, 74])))))))
(.fork 9
(.force false [1, 1, 1, 1, 2, 4, 7, 9]
(.force false [1, 1, 2, 2, 2, 4, 7, 9]
(.force true [3, 3, 3, 3, 5, 6, 8, 26]
(.force true [3, 5, 6, 8, 8, 8, 8, 28]
(.leaf false [1, 1, 1, 1, 2, 4, 7, 57])))))
(.force true [3, 3, 3, 3, 5, 6, 8, 9]
(.force true [3, 5, 6, 8, 8, 9, 9, 9]
(.leaf false [1, 1, 1, 1, 2, 4, 7, 40])))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 1, 2, 4, 8, 9]
(.force false [1, 1, 2, 4, 4, 4, 8, 9]
(.force true [3, 3, 3, 3, 5, 6, 7, 27]
(.force true [3, 5, 6, 7, 7, 7, 7, 33]
(.leaf false [1, 1, 1, 1, 2, 4, 8, 57])))))
(.force true [3, 3, 3, 3, 5, 6, 7, 9]
(.force true [3, 5, 6, 7, 9, 9, 9, 9]
(.leaf false [1, 1, 1, 1, 2, 4, 8, 39]))))
(.force true [3, 3, 3, 3, 5, 6, 7, 8]
(.force true [3, 3, 3, 5, 5, 6, 7, 8]
(.force true [3, 5, 6, 6, 7, 7, 7, 8]
(.force true [3, 5, 6, 7, 7, 7, 7, 8]
(.force false [1, 1, 1, 1, 2, 4, 38, 40]
(.force false [1, 2, 4, 4, 4, 4, 49, 50]
(.leaf true [3, 3, 3, 3, 5, 6, 7, 88])))))))))))
(.fork 5
(.fork 6
(.fork 7
(.force false [1, 1, 1, 1, 2, 5, 6, 7]
(.force false [1, 1, 1, 2, 2, 5, 6, 7]
(.force false [1, 1, 2, 2, 2, 5, 6, 7]
(.force false [1, 1, 1, 2, 5, 5, 6, 7]
(.force false [1, 1, 2, 2, 5, 5, 6, 7]
(.force false [1, 1, 2, 5, 5, 5, 6, 7]
(.force true [3, 3, 3, 3, 4, 24, 25, 26]
(.force true [3, 4, 4, 4, 4, 28, 29, 32]
(.leaf false [1, 1, 1, 1, 2, 5, 6, 91])))))))))
(.fork 8
(.force false [1, 1, 1, 1, 2, 5, 6, 8]
(.force false [1, 1, 1, 2, 2, 5, 6, 8]
(.force false [1, 1, 2, 2, 2, 5, 6, 8]
(.force false [1, 1, 1, 2, 5, 5, 6, 8]
(.force true [3, 3, 3, 3, 4, 7, 25, 26]
(.force true [3, 4, 7, 7, 7, 7, 27, 29]
(.leaf false [1, 1, 1, 1, 2, 5, 6, 74])))))))
(.fork 9
(.force false [1, 1, 1, 1, 2, 5, 6, 9]
(.force false [1, 1, 2, 2, 2, 5, 6, 9]
(.force true [3, 3, 3, 3, 4, 7, 8, 26]
(.force true [3, 4, 7, 8, 8, 8, 8, 28]
(.leaf false [1, 1, 1, 1, 2, 5, 6, 57])))))
(.force true [3, 3, 3, 3, 4, 7, 8, 9]
(.force true [3, 4, 7, 8, 8, 9, 9, 9]
(.leaf false [1, 1, 1, 1, 2, 5, 6, 40]))))))
(.fork 7
(.fork 8
(.force false [1, 1, 1, 1, 2, 5, 7, 8]
(.force false [1, 1, 1, 2, 2, 5, 7, 8]
(.force false [1, 1, 1, 2, 5, 5, 7, 8]
(.force false [1, 2, 2, 2, 5, 5, 7, 8]
(.force true [3, 3, 3, 3, 4, 6, 26, 27]
(.force true [3, 4, 6, 6, 6, 6, 30, 32]
(.leaf false [1, 1, 1, 1, 2, 5, 7, 75])))))))
(.fork 9
(.force false [1, 1, 1, 1, 2, 5, 7, 9]
(.force false [1, 2, 2, 2, 2, 5, 7, 9]
(.force true [3, 3, 3, 3, 4, 6, 8, 27]
(.force true [3, 4, 6, 8, 8, 8, 8, 30]
(.leaf false [1, 1, 1, 1, 2, 5, 7, 57])))))
(.force true [3, 3, 3, 3, 4, 6, 8, 9]
(.force true [3, 4, 6, 8, 9, 9, 9, 9]
(.leaf false [1, 1, 1, 1, 2, 5, 7, 39])))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 1, 2, 5, 8, 9]
(.force false [1, 1, 2, 5, 5, 5, 8, 9]
(.force true [3, 3, 3, 3, 4, 6, 7, 28]
(.force true [3, 4, 6, 6, 7, 7, 7, 36]
(.leaf false [1, 1, 1, 1, 2, 5, 8, 57])))))
(.force true [3, 3, 3, 3, 4, 6, 7, 9]
(.force true [3, 4, 4, 6, 6, 7, 7, 9]
(.force false [1, 1, 1, 1, 2, 5, 8, 38]
(.force false [1, 2, 5, 8, 8, 8, 8, 46]
(.leaf true [3, 3, 3, 3, 4, 6, 7, 57]))))))
(.force true [3, 3, 3, 3, 4, 6, 7, 8]
(.force true [3, 3, 3, 4, 4, 6, 7, 8]
(.force true [3, 4, 4, 6, 6, 7, 7, 8]
(.force true [3, 4, 6, 6, 6, 7, 7, 8]
(.force false [1, 1, 1, 1, 2, 5, 37, 38]
(.force false [1, 2, 5, 5, 5, 5, 45, 47]
(.leaf true [3, 3, 3, 3, 4, 6, 7, 86]))))))))))
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 1, 1, 2, 6, 7, 8]
(.force false [1, 1, 1, 2, 2, 6, 7, 8]
(.force false [1, 1, 1, 2, 6, 6, 7, 8]
(.force false [1, 1, 2, 6, 6, 6, 7, 8]
(.force true [3, 3, 3, 3, 4, 5, 27, 28]
(.force true [3, 4, 4, 5, 5, 5, 32, 37]
(.leaf false [1, 1, 1, 1, 2, 6, 7, 76])))))))
(.fork 9
(.force false [1, 1, 1, 1, 2, 6, 7, 9]
(.force false [1, 2, 2, 2, 6, 6, 7, 9]
(.force true [3, 3, 3, 3, 4, 5, 8, 28]
(.force true [3, 4, 5, 5, 8, 8, 8, 35]
(.leaf false [1, 1, 1, 1, 2, 6, 7, 57])))))
(.force true [3, 3, 3, 3, 4, 5, 8, 9]
(.force true [3, 4, 4, 5, 8, 8, 8, 9]
(.force false [1, 1, 1, 1, 2, 6, 7, 38]
(.force false [1, 2, 6, 7, 7, 7, 7, 49]
(.leaf true [3, 3, 3, 3, 4, 5, 8, 57])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 1, 2, 6, 8, 9]
(.force false [1, 1, 2, 6, 6, 6, 8, 9]
(.force true [3, 3, 3, 3, 4, 5, 7, 29]
(.force true [3, 4, 5, 5, 7, 7, 7, 39]
(.leaf false [1, 1, 1, 1, 2, 6, 8, 57])))))
(.force true [3, 3, 3, 3, 4, 5, 7, 9]
(.force true [3, 4, 4, 5, 5, 7, 7, 9]
(.force false [1, 1, 1, 1, 2, 6, 8, 37]
(.force false [1, 2, 6, 8, 8, 8, 8, 44]
(.leaf true [3, 3, 3, 3, 4, 5, 7, 57]))))))
(.force true [3, 3, 3, 3, 4, 5, 7, 8]
(.force true [3, 3, 3, 4, 4, 5, 7, 8]
(.force true [3, 4, 5, 5, 5, 5, 7, 8]
(.force true [3, 4, 5, 5, 5, 7, 7, 8]
(.force false [1, 1, 1, 1, 2, 6, 36, 37]
(.force false [1, 2, 6, 6, 6, 6, 42, 44]
(.leaf true [3, 3, 3, 3, 4, 5, 7, 85])))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 1, 1, 2, 7, 8, 9]
(.force false [1, 1, 2, 7, 7, 7, 8, 9]
(.force true [3, 3, 3, 3, 4, 5, 6, 30]
(.force true [3, 4, 5, 6, 6, 6, 6, 42]
(.leaf false [1, 1, 1, 1, 2, 7, 8, 57])))))
(.force true [3, 3, 3, 3, 4, 5, 6, 9]
(.force true [3, 4, 5, 5, 5, 5, 6, 9]
(.force false [1, 1, 1, 1, 2, 7, 8, 36]
(.force false [1, 2, 7, 8, 8, 8, 8, 42]
(.leaf true [3, 3, 3, 3, 4, 5, 6, 57]))))))
(.force true [3, 3, 3, 3, 4, 5, 6, 8]
(.force true [3, 3, 3, 4, 4, 5, 6, 8]
(.force true [3, 4, 4, 4, 5, 5, 6, 8]
(.force true [3, 4, 5, 5, 5, 5, 6, 8]
(.force false [1, 1, 1, 1, 2, 7, 35, 36]
(.force false [1, 2, 7, 7, 7, 7, 39, 41]
(.leaf true [3, 3, 3, 3, 4, 5, 6, 84]))))))))
(.force true [3, 3, 3, 3, 4, 5, 6, 7]
(.force true [3, 3, 3, 4, 4, 5, 6, 7]
(.force true [3, 3, 4, 4, 4, 5, 6, 7]
(.force true [3, 4, 5, 5, 6, 6, 6, 7]
(.force true [3, 4, 5, 6, 6, 6, 6, 7]
(.force true [3, 4, 5, 6, 6, 6, 7, 7]
(.force false [1, 1, 1, 1, 2, 34, 35, 36]
(.force false [1, 2, 2, 2, 2, 42, 43, 44]
(.leaf true [3, 3, 3, 3, 4, 5, 6, 111]))))))))))))))
(.fork 3
(.fork 4
(.fork 5
(.fork 6
(.force false [1, 1, 1, 1, 3, 4, 5, 6]
(.force false [1, 1, 1, 3, 3, 4, 5, 6]
(.force false [1, 1, 3, 3, 3, 4, 5, 6]
(.force false [1, 3, 3, 3, 3, 4, 5, 6]
(.force false [1, 1, 3, 3, 4, 4, 5, 6]
(.force false [1, 3, 3, 4, 4, 4, 5, 6]
(.force false [1, 3, 4, 4, 4, 4, 5, 6]
(.force true [2, 2, 2, 2, 22, 24, 26, 28]
(.force true [2, 2, 2, 2, 28, 27, 30, 31]
(.leaf false [1, 1, 1, 1, 3, 4, 5, 108]))))))))))
(.fork 7
(.force false [1, 1, 1, 1, 3, 4, 5, 7]
(.force false [1, 1, 1, 3, 3, 4, 5, 7]
(.force false [1, 1, 3, 3, 3, 4, 5, 7]
(.force false [1, 3, 3, 3, 3, 4, 5, 7]
(.force true [2, 2, 2, 2, 6, 23, 25, 27]
(.force true [2, 6, 6, 6, 6, 23, 27, 29]
(.leaf false [1, 1, 1, 1, 3, 4, 5, 89])))))))
(.fork 8
(.force false [1, 1, 1, 1, 3, 4, 5, 8]
(.force false [1, 1, 1, 3, 3, 4, 5, 8]
(.force false [1, 1, 3, 3, 3, 4, 5, 8]
(.force true [2, 2, 2, 2, 6, 7, 24, 26]
(.force true [2, 6, 6, 7, 7, 7, 24, 28]
(.leaf false [1, 1, 1, 1, 3, 4, 5, 71]))))))
(.fork 9
(.force false [1, 1, 1, 1, 3, 4, 5, 9]
(.force true [2, 2, 2, 2, 6, 7, 8, 25]
(.force true [2, 6, 7, 7, 7, 8, 8, 25]
(.leaf false [1, 1, 1, 1, 3, 4, 5, 54]))))
(.force true [2, 2, 2, 2, 6, 7, 8, 9]
(.force true [2, 6, 7, 7, 7, 8, 8, 9]
(.leaf false [1, 1, 1, 1, 3, 4, 5, 38])))))))
(.fork 6
(.fork 7
(.force false [1, 1, 1, 1, 3, 4, 6, 7]
(.force false [1, 1, 1, 3, 3, 4, 6, 7]
(.force false [1, 1, 3, 3, 3, 4, 6, 7]
(.force false [1, 3, 3, 3, 3, 4, 6, 7]
(.force false [1, 1, 1, 3, 4, 4, 6, 7]
(.force false [1, 1, 3, 3, 4, 4, 6, 7]
(.force true [2, 2, 2, 2, 5, 24, 26, 28]
(.force true [2, 5, 5, 5, 5, 30, 27, 29]
(.leaf false [1, 1, 1, 1, 3, 4, 6, 91])))))))))
(.fork 8
(.force false [1, 1, 1, 1, 3, 4, 6, 8]
(.force false [1, 1, 1, 3, 3, 4, 6, 8]
(.force false [1, 1, 3, 3, 3, 4, 6, 8]
(.force true [2, 2, 2, 2, 5, 7, 25, 27]
(.force true [2, 5, 7, 7, 7, 7, 25, 29]
(.leaf false [1, 1, 1, 1, 3, 4, 6, 72]))))))
(.fork 9
(.force false [1, 1, 1, 1, 3, 4, 6, 9]
(.force true [2, 2, 2, 2, 5, 7, 8, 26]
(.force true [2, 5, 7, 7, 8, 8, 8, 26]
(.leaf false [1, 1, 1, 1, 3, 4, 6, 54]))))
(.force true [2, 2, 2, 2, 5, 7, 8, 9]
(.force true [2, 5, 7, 7, 8, 8, 8, 9]
(.leaf false [1, 1, 1, 1, 3, 4, 6, 37]))))))
(.fork 7
(.fork 8
(.force false [1, 1, 1, 1, 3, 4, 7, 8]
(.force false [1, 1, 1, 3, 3, 4, 7, 8]
(.force false [1, 3, 3, 3, 3, 4, 7, 8]
(.force true [2, 2, 2, 2, 5, 6, 26, 28]
(.force true [2, 5, 6, 6, 6, 6, 28, 32]
(.leaf false [1, 1, 1, 1, 3, 4, 7, 73]))))))
(.fork 9
(.force false [1, 1, 1, 1, 3, 4, 7, 9]
(.force true [2, 2, 2, 2, 5, 6, 8, 27]
(.force true [2, 5, 6, 8, 8, 8, 8, 27]
(.leaf false [1, 1, 1, 1, 3, 4, 7, 54]))))
(.force true [2, 2, 2, 2, 5, 6, 8, 9]
(.force true [2, 5, 6, 8, 8, 8, 8, 9]
(.leaf false [1, 1, 1, 1, 3, 4, 7, 36])))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 1, 3, 4, 8, 9]
(.force false [1, 1, 3, 3, 3, 4, 8, 9]
(.force true [2, 2, 2, 2, 5, 6, 7, 28]
(.force true [2, 5, 6, 7, 7, 7, 7, 32]
(.leaf false [1, 1, 1, 1, 3, 4, 8, 54])))))
(.force true [2, 2, 2, 2, 5, 6, 7, 9]
(.force true [2, 5, 6, 7, 7, 9, 9, 9]
(.leaf false [1, 1, 1, 1, 3, 4, 8, 35]))))
(.force true [2, 2, 2, 2, 5, 6, 7, 8]
(.force true [2, 2, 2, 5, 5, 6, 7, 8]
(.force true [2, 5, 5, 5, 5, 6, 7, 8]
(.force true [2, 5, 5, 6, 6, 6, 7, 8]
(.force false [1, 1, 1, 1, 3, 4, 34, 37]
(.force false [1, 3, 4, 4, 4, 4, 43, 45]
(.leaf true [2, 2, 2, 2, 5, 6, 7, 82])))))))))))
(.fork 5
(.fork 6
(.fork 7
(.force false [1, 1, 1, 1, 3, 5, 6, 7]
(.force false [1, 1, 1, 3, 3, 5, 6, 7]
(.force false [1, 1, 3, 3, 3, 5, 6, 7]
(.force false [1, 3, 3, 3, 3, 5, 6, 7]
(.force false [1, 3, 3, 3, 5, 5, 6, 7]
(.force true [2, 2, 2, 2, 4, 25, 27, 29]
(.force true [2, 4, 4, 4, 4, 29, 31, 33]
(.leaf false [1, 1, 1, 1, 3, 5, 6, 93]))))))))
(.fork 8
(.force false [1, 1, 1, 1, 3, 5, 6, 8]
(.force false [1, 1, 1, 3, 3, 5, 6, 8]
(.force false [1, 3, 3, 3, 3, 5, 6, 8]
(.force true [2, 2, 2, 2, 4, 7, 26, 28]
(.force true [2, 4, 4, 7, 7, 7, 28, 32]
(.leaf false [1, 1, 1, 1, 3, 5, 6, 73]))))))
(.fork 9
(.force false [1, 1, 1, 1, 3, 5, 6, 9]
(.force true [2, 2, 2, 2, 4, 7, 8, 27]
(.force true [2, 4, 7, 8, 8, 8, 8, 27]
(.leaf false [1, 1, 1, 1, 3, 5, 6, 54]))))
(.force true [2, 2, 2, 2, 4, 7, 8, 9]
(.force true [2, 4, 7, 8, 8, 8, 8, 9]
(.leaf false [1, 1, 1, 1, 3, 5, 6, 36]))))))
(.fork 7
(.fork 8
(.force false [1, 1, 1, 1, 3, 5, 7, 8]
(.force false [1, 1, 1, 3, 3, 5, 7, 8]
(.force false [1, 1, 1, 3, 5, 7, 8, 8]
(.force true [2, 2, 2, 2, 4, 6, 27, 29]
(.force true [2, 4, 6, 6, 6, 6, 29, 34]
(.leaf false [1, 1, 1, 1, 3, 5, 7, 74]))))))
(.fork 9
(.force false [1, 1, 1, 1, 3, 5, 7, 9]
(.force false [1, 1, 1, 3, 3, 5, 7, 9]
(.force false [1, 1, 3, 3, 3, 5, 7, 9]
(.force true [2, 2, 2, 2, 4, 6, 8, 28]
(.force true [6, 6, 8, 8, 8, 28, 30, 32]
(.leaf false [1, 1, 1, 3, 5, 7, 54, 54]))))))
(.force true [2, 2, 2, 2, 4, 6, 8, 9]
(.force true [2, 4, 6, 8, 8, 8, 9, 9]
(.leaf false [1, 1, 1, 1, 3, 5, 7, 35])))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 1, 3, 5, 8, 9]
(.force false [1, 3, 3, 3, 3, 5, 8, 9]
(.force true [2, 2, 2, 2, 4, 6, 7, 29]
(.force true [2, 4, 6, 6, 7, 7, 7, 35]
(.leaf false [1, 1, 1, 1, 3, 5, 8, 54])))))
(.force true [2, 2, 2, 2, 4, 6, 7, 9]
(.force true [2, 2, 4, 4, 4, 6, 7, 9]
(.force false [1, 1, 1, 1, 3, 5, 8, 34]
(.force false [1, 3, 5, 8, 8, 8, 8, 38]
(.leaf true [2, 2, 2, 2, 4, 6, 7, 54]))))))
(.force true [2, 2, 2, 2, 4, 6, 7, 8]
(.force true [2, 2, 2, 4, 4, 6, 7, 8]
(.force true [2, 4, 4, 6, 6, 6, 7, 8]
(.force true [2, 2, 2, 4, 6, 7, 7, 8]
(.force false [1, 1, 1, 1, 3, 5, 33, 35]
(.force false [1, 3, 5, 5, 5, 5, 43, 38]
(.leaf true [2, 2, 2, 2, 4, 6, 7, 80]))))))))))
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 1, 1, 3, 6, 7, 8]
(.force false [1, 1, 1, 3, 3, 6, 7, 8]
(.force false [1, 3, 3, 3, 3, 6, 7, 8]
(.force false [1, 1, 3, 3, 6, 6, 7, 8]
(.force true [2, 2, 2, 2, 4, 5, 28, 30]
(.force true [2, 4, 5, 5, 5, 5, 34, 35]
(.leaf false [1, 1, 1, 1, 3, 6, 7, 75])))))))
(.fork 9
(.force false [1, 1, 1, 1, 3, 6, 7, 9]
(.force false [1, 1, 1, 3, 3, 6, 7, 9]
(.force true [2, 2, 2, 2, 4, 5, 8, 29]
(.force true [2, 4, 5, 8, 8, 8, 8, 31]
(.leaf false [1, 1, 1, 1, 3, 6, 7, 54])))))
(.force true [2, 2, 2, 2, 4, 5, 8, 9]
(.force true [2, 4, 5, 8, 8, 9, 9, 9]
(.leaf false [1, 1, 1, 1, 3, 6, 7, 34])))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 1, 3, 6, 8, 9]
(.force false [1, 3, 6, 8, 9, 9, 9, 9]
(.leaf true [2, 2, 2, 2, 4, 5, 7, 30])))
(.force true [2, 2, 2, 2, 4, 5, 7, 9]
(.force true [2, 4, 5, 7, 9, 9, 9, 9]
(.leaf false [1, 1, 1, 1, 3, 6, 8, 33]))))
(.force true [2, 2, 2, 2, 4, 5, 7, 8]
(.force true [2, 2, 2, 4, 4, 5, 7, 8]
(.force true [2, 4, 4, 4, 4, 5, 7, 8]
(.force true [2, 2, 4, 4, 5, 5, 7, 8]
(.force false [1, 1, 1, 1, 3, 6, 32, 34]
(.force false [1, 3, 6, 6, 6, 6, 38, 37]
(.leaf true [2, 2, 2, 2, 4, 5, 7, 79])))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 1, 1, 3, 7, 8, 9]
(.force false [1, 3, 7, 8, 8, 9, 9, 9]
(.leaf true [2, 2, 2, 2, 4, 5, 6, 31])))
(.force true [2, 2, 2, 2, 4, 5, 6, 9]
(.force true [2, 2, 2, 4, 4, 5, 6, 9]
(.force false [1, 1, 1, 1, 3, 7, 8, 32]
(.force false [1, 3, 7, 8, 8, 8, 8, 34]
(.leaf true [2, 2, 2, 2, 4, 5, 6, 54]))))))
(.force true [2, 2, 2, 2, 4, 5, 6, 8]
(.force true [2, 2, 2, 4, 4, 5, 6, 8]
(.force true [2, 2, 4, 4, 4, 5, 6, 8]
(.force true [2, 2, 2, 4, 5, 5, 6, 8]
(.force false [1, 1, 1, 1, 3, 7, 31, 33]
(.force false [1, 3, 7, 7, 7, 7, 35, 34]
(.leaf true [2, 2, 2, 2, 4, 5, 6, 78]))))))))
(.force true [2, 2, 2, 2, 4, 5, 6, 7]
(.force true [2, 2, 2, 4, 4, 5, 6, 7]
(.force true [2, 2, 4, 4, 4, 5, 6, 7]
(.force true [2, 4, 4, 4, 4, 5, 6, 7]
(.force true [2, 4, 4, 5, 5, 5, 6, 7]
(.force true [2, 4, 5, 5, 5, 5, 6, 7]
(.force false [1, 1, 1, 1, 3, 30, 32, 34]
(.force false [1, 3, 3, 3, 3, 36, 38, 39]
(.leaf true [2, 2, 2, 2, 4, 5, 6, 103])))))))))))))
(.fork 4
(.fork 5
(.fork 6
(.fork 7
(.force false [1, 1, 1, 1, 4, 5, 6, 7]
(.force false [1, 1, 1, 4, 4, 5, 6, 7]
(.force false [1, 1, 4, 4, 4, 5, 6, 7]
(.force false [1, 4, 4, 4, 4, 5, 6, 7]
(.force false [1, 4, 4, 4, 5, 5, 6, 7]
(.force true [2, 2, 2, 2, 3, 26, 29, 32]
(.force true [2, 3, 3, 3, 3, 32, 35, 36]
(.leaf false [1, 1, 1, 1, 4, 5, 6, 98]))))))))
(.fork 8
(.force false [1, 1, 1, 1, 4, 5, 6, 8]
(.force false [1, 1, 1, 4, 4, 5, 6, 8]
(.force false [1, 4, 4, 4, 4, 5, 6, 8]
(.force true [2, 2, 2, 2, 3, 7, 27, 30]
(.force true [2, 2, 3, 7, 7, 7, 30, 36]
(.leaf false [1, 1, 1, 1, 4, 5, 6, 75]))))))
(.fork 9
(.force false [1, 1, 1, 1, 4, 5, 6, 9]
(.force false [1, 1, 1, 4, 4, 5, 6, 9]
(.force true [2, 2, 2, 2, 3, 7, 8, 28]
(.force true [2, 3, 7, 7, 7, 8, 8, 31]
(.leaf false [1, 1, 1, 1, 4, 5, 6, 54])))))
(.force true [2, 2, 2, 2, 3, 7, 8, 9]
(.force true [2, 3, 7, 8, 8, 8, 9, 9]
(.leaf false [1, 1, 1, 1, 4, 5, 6, 35]))))))
(.fork 7
(.fork 8
(.force false [1, 1, 1, 1, 4, 5, 7, 8]
(.force false [1, 1, 1, 4, 4, 5, 7, 8]
(.force false [1, 1, 4, 4, 4, 5, 7, 8]
(.force false [1, 4, 4, 4, 4, 5, 7, 8]
(.force true [2, 2, 2, 2, 3, 6, 28, 31]
(.force true [2, 2, 3, 6, 6, 6, 34, 37]
(.leaf false [1, 1, 1, 1, 4, 5, 7, 76])))))))
(.fork 9
(.force false [1, 1, 1, 1, 4, 5, 7, 9]
(.force false [1, 1, 4, 4, 4, 5, 7, 9]
(.force true [2, 2, 2, 2, 3, 6, 8, 29]
(.force true [2, 3, 6, 6, 6, 8, 8, 35]
(.leaf false [1, 1, 1, 1, 4, 5, 7, 54])))))
(.force true [2, 2, 2, 2, 3, 6, 8, 9]
(.force true [2, 3, 6, 8, 8, 9, 9, 9]
(.leaf false [1, 1, 1, 1, 4, 5, 7, 34])))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 1, 4, 5, 8, 9]
(.force false [1, 4, 5, 8, 9, 9, 9, 9]
(.leaf true [2, 2, 2, 2, 3, 6, 7, 30])))
(.force true [2, 2, 2, 2, 3, 6, 7, 9]
(.force true [2, 3, 6, 7, 9, 9, 9, 9]
(.leaf false [1, 1, 1, 1, 4, 5, 8, 33]))))
(.force true [2, 2, 2, 2, 3, 6, 7, 8]
(.force true [2, 2, 2, 3, 3, 6, 7, 8]
(.force true [2, 2, 3, 3, 6, 6, 7, 8]
(.force true [2, 2, 3, 6, 6, 6, 7, 8]
(.force false [1, 1, 1, 1, 4, 5, 32, 33]
(.force false [1, 4, 5, 5, 5, 5, 37, 40]
(.leaf true [2, 2, 2, 2, 3, 6, 7, 78]))))))))))
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 1, 1, 4, 6, 7, 8]
(.force false [1, 1, 1, 4, 4, 6, 7, 8]
(.force false [1, 1, 4, 4, 4, 6, 7, 8]
(.force false [1, 4, 4, 4, 4, 6, 7, 8]
(.force true [2, 2, 2, 2, 3, 5, 29, 32]
(.force true [2, 3, 5, 5, 5, 5, 35, 38]
(.leaf false [1, 1, 1, 1, 4, 6, 7, 77])))))))
(.fork 9
(.force false [1, 1, 1, 1, 4, 6, 7, 9]
(.force false [1, 4, 6, 7, 9, 9, 9, 9]
(.leaf true [2, 2, 2, 2, 3, 5, 8, 30])))
(.force true [2, 2, 2, 2, 3, 5, 8, 9]
(.force true [2, 3, 5, 8, 9, 9, 9, 9]
(.leaf false [1, 1, 1, 1, 4, 6, 7, 33])))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 1, 4, 6, 8, 9]
(.force false [1, 4, 6, 8, 8, 9, 9, 9]
(.leaf true [2, 2, 2, 2, 3, 5, 7, 31])))
(.force true [2, 2, 2, 2, 3, 5, 7, 9]
(.force true [2, 2, 3, 3, 3, 5, 7, 9]
(.force false [1, 1, 1, 1, 4, 6, 8, 32]
(.force false [1, 4, 6, 8, 8, 8, 8, 34]
(.leaf true [2, 2, 2, 2, 3, 5, 7, 54]))))))
(.force true [2, 2, 2, 2, 3, 5, 7, 8]
(.force true [2, 2, 2, 3, 3, 5, 7, 8]
(.force true [2, 2, 3, 3, 5, 5, 7, 8]
(.force true [2, 3, 3, 3, 5, 5, 7, 8]
(.force false [1, 1, 1, 1, 4, 6, 31, 32]
(.force false [1, 4, 6, 6, 6, 6, 35, 36]
(.leaf true [2, 2, 2, 2, 3, 5, 7, 77])))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 1, 1, 4, 7, 8, 9]
(.force false [1, 4, 7, 8, 8, 8, 9, 9]
(.leaf true [2, 2, 2, 2, 3, 5, 6, 32])))
(.force true [2, 2, 2, 2, 3, 5, 6, 9]
(.force true [2, 2, 2, 3, 3, 5, 6, 9]
(.force false [1, 1, 1, 1, 4, 7, 8, 31]
(.force false [1, 4, 7, 8, 8, 8, 8, 32]
(.leaf true [2, 2, 2, 2, 3, 5, 6, 54]))))))
(.force true [2, 2, 2, 2, 3, 5, 6, 8]
(.force true [2, 2, 2, 3, 3, 5, 6, 8]
(.force true [2, 2, 3, 3, 3, 5, 6, 8]
(.force true [2, 3, 3, 3, 3, 5, 6, 8]
(.force false [1, 1, 1, 1, 4, 7, 30, 31]
(.force false [1, 4, 7, 7, 7, 7, 32, 33]
(.leaf true [2, 2, 2, 2, 3, 5, 6, 76]))))))))
(.force true [2, 2, 2, 2, 3, 5, 6, 7]
(.force true [2, 2, 2, 3, 3, 5, 6, 7]
(.force true [2, 2, 3, 3, 3, 5, 6, 7]
(.force true [2, 2, 3, 3, 5, 5, 6, 7]
(.force true [2, 3, 3, 3, 5, 5, 6, 7]
(.force true [2, 3, 3, 5, 5, 5, 6, 7]
(.force false [1, 1, 1, 1, 4, 29, 30, 31]
(.force false [1, 4, 4, 4, 4, 33, 34, 36]
(.leaf true [2, 2, 2, 2, 3, 5, 6, 98]))))))))))))
(.fork 5
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 1, 1, 5, 6, 7, 8]
(.force false [1, 1, 1, 5, 5, 6, 7, 8]
(.force false [1, 1, 5, 5, 5, 6, 7, 8]
(.force false [1, 5, 5, 5, 5, 6, 7, 8]
(.force true [2, 2, 2, 2, 3, 4, 30, 34]
(.force true [2, 3, 4, 4, 4, 4, 38, 42]
(.leaf false [1, 1, 1, 1, 5, 6, 7, 79])))))))
(.fork 9
(.force false [1, 1, 1, 1, 5, 6, 7, 9]
(.force false [1, 5, 6, 7, 9, 9, 9, 9]
(.leaf true [2, 2, 2, 3, 3, 4, 8, 31])))
(.force true [2, 2, 2, 2, 3, 4, 8, 9]
(.force true [2, 3, 3, 4, 4, 4, 8, 9]
(.force false [1, 1, 1, 1, 5, 6, 7, 32]
(.force false [1, 5, 6, 7, 7, 7, 7, 37]
(.leaf true [2, 2, 2, 2, 3, 4, 8, 54])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 1, 5, 6, 8, 9]
(.force false [1, 5, 6, 8, 8, 8, 9, 9]
(.leaf true [2, 2, 2, 2, 3, 4, 7, 32])))
(.force true [2, 2, 2, 2, 3, 4, 7, 9]
(.force true [2, 2, 2, 3, 3, 4, 7, 9]
(.force false [1, 1, 1, 1, 5, 6, 8, 31]
(.force false [1, 5, 6, 8, 8, 8, 8, 32]
(.leaf true [2, 2, 2, 2, 3, 4, 7, 54]))))))
(.force true [2, 2, 2, 2, 3, 4, 7, 8]
(.force true [2, 2, 2, 3, 3, 4, 7, 8]
(.force true [2, 3, 3, 3, 3, 4, 7, 8]
(.force true [2, 3, 3, 4, 4, 4, 7, 8]
(.force false [1, 1, 1, 1, 5, 6, 30, 31]
(.force false [1, 5, 6, 6, 6, 6, 33, 35]
(.leaf true [2, 2, 2, 2, 3, 4, 7, 76])))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 1, 1, 5, 7, 8, 9]
(.force false [1, 5, 7, 8, 8, 8, 8, 9]
(.leaf true [2, 2, 2, 2, 3, 4, 6, 33])))
(.force true [2, 2, 2, 2, 3, 4, 6, 9]
(.force false [1, 1, 1, 1, 5, 7, 8, 30]
(.force false [1, 5, 7, 8, 8, 8, 8, 30]
(.leaf true [2, 2, 2, 2, 3, 4, 6, 54])))))
(.force true [2, 2, 2, 2, 3, 4, 6, 8]
(.force true [2, 2, 2, 3, 3, 4, 6, 8]
(.force true [2, 3, 3, 3, 3, 4, 6, 8]
(.force false [1, 1, 1, 1, 5, 7, 29, 30]
(.force false [1, 5, 7, 7, 7, 7, 30, 32]
(.leaf true [2, 2, 2, 2, 3, 4, 6, 75])))))))
(.force true [2, 2, 2, 2, 3, 4, 6, 7]
(.force true [2, 2, 2, 3, 3, 4, 6, 7]
(.force true [2, 2, 3, 3, 3, 4, 6, 7]
(.force true [2, 3, 3, 3, 3, 4, 6, 7]
(.force true [2, 3, 3, 3, 4, 4, 6, 7]
(.force true [2, 3, 3, 4, 4, 4, 6, 7]
(.force false [1, 1, 1, 1, 5, 28, 29, 30]
(.force false [1, 5, 5, 5, 5, 31, 32, 33]
(.leaf true [2, 2, 2, 2, 3, 4, 6, 96])))))))))))
(.fork 6
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 1, 1, 6, 7, 8, 9]
(.force false [1, 6, 7, 7, 8, 8, 8, 9]
(.leaf true [2, 2, 2, 2, 3, 4, 5, 34])))
(.force true [2, 2, 2, 2, 3, 4, 5, 9]
(.force false [1, 1, 1, 1, 6, 7, 8, 29]
(.force false [1, 6, 7, 7, 8, 8, 8, 29]
(.leaf true [2, 2, 2, 2, 3, 4, 5, 54])))))
(.force true [2, 2, 2, 2, 3, 4, 5, 8]
(.force true [2, 2, 2, 3, 3, 4, 5, 8]
(.force true [2, 2, 3, 3, 3, 4, 5, 8]
(.force false [1, 1, 1, 1, 6, 7, 28, 29]
(.force false [1, 6, 7, 7, 7, 7, 29, 30]
(.leaf true [2, 2, 2, 2, 3, 4, 5, 74])))))))
(.force true [2, 2, 2, 2, 3, 4, 5, 7]
(.force true [2, 2, 2, 3, 3, 4, 5, 7]
(.force true [2, 2, 3, 3, 3, 4, 5, 7]
(.force true [2, 3, 3, 3, 3, 4, 5, 7]
(.force true [2, 3, 3, 3, 4, 4, 5, 7]
(.force false [1, 1, 1, 1, 6, 27, 28, 29]
(.force false [1, 6, 6, 6, 6, 28, 30, 31]
(.leaf true [2, 2, 2, 2, 3, 4, 5, 94])))))))))
(.force true [2, 2, 2, 2, 3, 4, 5, 6]
(.force true [2, 2, 2, 3, 3, 4, 5, 6]
(.force true [2, 2, 3, 3, 3, 4, 5, 6]
(.force true [2, 3, 3, 3, 3, 4, 5, 6]
(.force true [2, 3, 3, 4, 4, 4, 5, 6]
(.force true [2, 3, 4, 4, 4, 4, 5, 6]
(.force true [2, 3, 4, 4, 4, 5, 5, 6]
(.force true [2, 3, 4, 4, 5, 5, 5, 6]
(.force false [1, 1, 1, 1, 26, 27, 28, 29]
(.force false [1, 1, 1, 1, 31, 32, 33, 34]
(.leaf true [2, 2, 2, 2, 3, 4, 5, 114]))))))))))))))))

theorem case58 : Forces false 8 5 (N 8 5) :=
  certified witness (by decide +kernel)
#print axioms case58
end Schur
