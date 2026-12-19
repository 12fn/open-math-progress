import Checker
namespace Schur
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
private def witness : Tree :=
(.fork 2
(.fork 3
(.fork 4
(.fork 5
(.fork 6
(.force false [1, 1, 2, 3, 4, 5, 6]
(.force false [1, 2, 2, 3, 4, 5, 6]
(.force false [1, 2, 3, 3, 4, 5, 6]
(.force false [1, 2, 3, 4, 4, 5, 6]
(.force false [1, 2, 3, 4, 5, 5, 6]
(.force false [1, 2, 3, 4, 5, 6, 6]
(.force true [22, 22, 23, 24, 25, 26, 27]
(.force false [1, 1, 2, 3, 4, 5, 169]
(.fork 7
(.force false [2, 2, 3, 4, 5, 6, 7]
(.force false [2, 3, 3, 4, 5, 6, 7]
(.leaf true [24, 24, 25, 26, 27, 29, 30])))
(.force true [22, 22, 23, 24, 25, 26, 7]
(.leaf false [1, 2, 3, 4, 5, 5, 149])))))))))))
(.fork 7
(.force false [1, 1, 2, 3, 4, 5, 7]
(.force false [1, 2, 2, 3, 4, 5, 7]
(.force false [1, 2, 3, 3, 4, 5, 7]
(.force false [1, 2, 3, 4, 4, 5, 7]
(.force false [1, 2, 3, 4, 5, 5, 7]
(.force true [6, 6, 23, 24, 25, 26, 27]
(.force true [6, 23, 23, 24, 25, 26, 27]
(.leaf false [1, 2, 2, 3, 4, 5, 137]))))))))
(.fork 8
(.force false [1, 1, 2, 3, 4, 5, 8]
(.force false [1, 2, 2, 3, 4, 5, 8]
(.force false [1, 2, 3, 3, 4, 5, 8]
(.force false [1, 2, 3, 4, 4, 5, 8]
(.force true [6, 6, 7, 24, 25, 26, 27]
(.force true [6, 7, 24, 24, 25, 26, 27]
(.leaf false [1, 2, 3, 3, 4, 5, 121])))))))
(.fork 9
(.force false [1, 1, 2, 3, 4, 5, 9]
(.force false [1, 2, 2, 3, 4, 5, 9]
(.force false [1, 2, 3, 3, 4, 5, 9]
(.force true [6, 6, 7, 8, 25, 26, 27]
(.force true [6, 7, 8, 25, 25, 26, 27]
(.leaf false [1, 2, 3, 4, 4, 5, 105]))))))
(.fork 10
(.force false [1, 1, 2, 3, 4, 5, 10]
(.force false [1, 2, 2, 3, 4, 5, 10]
(.force false [1, 2, 3, 3, 4, 5, 10]
(.force true [6, 6, 7, 8, 9, 26, 27]
(.force true [6, 6, 7, 8, 26, 27, 28]
(.leaf false [1, 2, 3, 4, 4, 5, 89]))))))
(.fork 11
(.force false [1, 1, 2, 3, 4, 5, 11]
(.force false [1, 2, 2, 3, 4, 5, 11]
(.force true [6, 6, 7, 8, 9, 10, 27]
(.force true [6, 6, 7, 8, 9, 27, 28]
(.leaf false [1, 2, 3, 3, 4, 5, 73])))))
(.force true [6, 6, 7, 8, 9, 10, 11]
(.force true [6, 7, 7, 8, 9, 10, 11]
(.force false [1, 1, 2, 3, 4, 5, 57]
(.force false [1, 1, 2, 3, 4, 57, 58]
(.leaf true [7, 8, 8, 9, 10, 11, 73])))))))))))
(.fork 6
(.fork 7
(.force false [1, 1, 2, 3, 4, 6, 7]
(.force false [1, 2, 2, 3, 4, 6, 7]
(.force false [1, 2, 3, 3, 4, 6, 7]
(.force false [1, 2, 3, 4, 4, 6, 7]
(.force false [1, 2, 3, 4, 6, 6, 7]
(.force true [5, 5, 24, 25, 26, 27, 29]
(.force true [5, 24, 24, 25, 26, 27, 29]
(.leaf false [1, 2, 3, 3, 4, 6, 141]))))))))
(.fork 8
(.force false [1, 1, 2, 3, 4, 6, 8]
(.force false [1, 2, 2, 3, 4, 6, 8]
(.force false [1, 2, 3, 3, 4, 6, 8]
(.force false [1, 2, 3, 4, 4, 6, 8]
(.force true [5, 5, 7, 25, 26, 27, 28]
(.force true [5, 7, 25, 25, 26, 27, 28]
(.leaf false [1, 2, 3, 4, 4, 6, 123])))))))
(.fork 9
(.force false [1, 1, 2, 3, 4, 6, 9]
(.force false [1, 2, 2, 3, 4, 6, 9]
(.force false [1, 2, 3, 3, 4, 6, 9]
(.force true [5, 5, 7, 8, 26, 27, 28]
(.force true [5, 7, 8, 26, 27, 27, 28]
(.leaf false [1, 2, 3, 4, 6, 6, 106]))))))
(.fork 10
(.force false [1, 1, 2, 3, 4, 6, 10]
(.force false [1, 2, 2, 3, 4, 6, 10]
(.force false [1, 2, 3, 4, 6, 6, 10]
(.force false [1, 2, 3, 4, 6, 10, 10]
(.force true [5, 5, 7, 8, 9, 27, 28]
(.force true [5, 7, 8, 9, 9, 32, 36]
(.leaf false [1, 1, 2, 3, 4, 6, 89])))))))
(.fork 11
(.force false [1, 1, 2, 3, 4, 6, 11]
(.force false [1, 2, 2, 3, 4, 6, 11]
(.force true [5, 5, 7, 8, 9, 10, 28]
(.force true [5, 5, 7, 8, 9, 28, 29]
(.leaf false [1, 2, 3, 3, 4, 6, 72])))))
(.force true [5, 5, 7, 8, 9, 10, 11]
(.force true [5, 7, 7, 8, 9, 10, 11]
(.force false [1, 1, 2, 3, 4, 6, 55]
(.force false [1, 2, 2, 3, 4, 55, 57]
(.leaf true [7, 7, 8, 9, 10, 11, 72]))))))))))
(.fork 7
(.fork 8
(.force false [1, 1, 2, 3, 4, 7, 8]
(.force false [1, 2, 2, 3, 4, 7, 8]
(.force false [1, 2, 3, 3, 4, 7, 8]
(.force false [1, 2, 3, 4, 4, 7, 8]
(.force true [5, 5, 6, 26, 27, 28, 29]
(.force true [5, 6, 26, 26, 27, 28, 29]
(.leaf false [1, 2, 3, 4, 4, 7, 126])))))))
(.fork 9
(.force false [1, 1, 2, 3, 4, 7, 9]
(.force false [1, 2, 2, 3, 4, 7, 9]
(.force false [1, 2, 3, 3, 4, 7, 9]
(.force true [5, 5, 6, 8, 27, 28, 29]
(.force true [5, 6, 8, 27, 28, 29, 29]
(.leaf false [1, 2, 3, 4, 7, 7, 108]))))))
(.fork 10
(.force false [1, 1, 2, 3, 4, 7, 10]
(.force false [1, 2, 2, 3, 4, 7, 10]
(.force false [1, 2, 3, 4, 7, 7, 10]
(.force false [1, 2, 3, 4, 7, 10, 10]
(.force true [5, 5, 6, 8, 9, 28, 29]
(.force true [5, 6, 8, 9, 9, 34, 37]
(.leaf false [1, 1, 2, 3, 4, 7, 90])))))))
(.fork 11
(.force false [1, 1, 2, 3, 4, 7, 11]
(.force false [1, 2, 2, 3, 4, 7, 11]
(.force true [5, 5, 6, 8, 9, 10, 29]
(.force true [5, 5, 6, 8, 9, 29, 30]
(.leaf false [1, 2, 3, 3, 4, 7, 72])))))
(.force true [5, 5, 6, 8, 9, 10, 11]
(.force true [5, 6, 6, 8, 9, 10, 11]
(.force false [1, 1, 2, 3, 4, 7, 54]
(.force false [1, 1, 2, 3, 4, 54, 55]
(.leaf true [5, 6, 8, 9, 10, 10, 72])))))))))
(.fork 8
(.fork 9
(.force false [1, 1, 2, 3, 4, 8, 9]
(.force false [1, 2, 2, 3, 4, 8, 9]
(.force false [1, 2, 3, 3, 4, 8, 9]
(.force true [5, 5, 6, 7, 28, 29, 30]
(.force true [5, 6, 7, 28, 28, 29, 30]
(.leaf false [1, 2, 3, 4, 4, 9, 110]))))))
(.fork 10
(.force false [1, 1, 2, 3, 4, 8, 10]
(.force false [1, 2, 2, 3, 4, 8, 10]
(.force false [1, 2, 3, 4, 8, 8, 10]
(.force false [1, 2, 3, 4, 8, 10, 10]
(.force true [5, 5, 6, 7, 9, 29, 30]
(.force true [5, 6, 7, 9, 9, 36, 38]
(.leaf false [1, 1, 2, 3, 4, 8, 91])))))))
(.fork 11
(.force false [1, 1, 2, 3, 4, 8, 11]
(.force false [1, 2, 2, 3, 4, 8, 11]
(.force true [5, 5, 6, 7, 9, 10, 30]
(.force true [5, 5, 6, 7, 9, 30, 31]
(.leaf false [1, 2, 3, 3, 4, 8, 72])))))
(.force true [5, 5, 6, 7, 9, 10, 11]
(.force true [5, 6, 6, 7, 9, 10, 11]
(.force false [1, 1, 2, 3, 4, 8, 53]
(.force false [1, 1, 2, 3, 4, 53, 54]
(.leaf true [5, 6, 7, 9, 9, 10, 72]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 2, 3, 4, 9, 10]
(.force false [1, 2, 2, 3, 4, 9, 10]
(.force false [1, 2, 3, 3, 4, 9, 10]
(.force true [5, 5, 6, 7, 8, 30, 31]
(.force true [6, 6, 7, 8, 30, 31, 32]
(.leaf false [1, 2, 3, 4, 9, 9, 92]))))))
(.fork 11
(.force false [1, 1, 2, 3, 4, 9, 11]
(.force false [1, 2, 2, 3, 4, 9, 11]
(.force true [5, 5, 6, 7, 8, 10, 31]
(.force true [5, 5, 6, 7, 8, 31, 32]
(.leaf false [1, 2, 3, 3, 4, 9, 72])))))
(.force true [5, 5, 6, 7, 8, 10, 11]
(.force true [5, 6, 6, 7, 8, 10, 11]
(.force false [1, 1, 2, 3, 4, 9, 52]
(.force false [1, 1, 2, 3, 4, 52, 53]
(.leaf true [5, 6, 7, 8, 8, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 2, 3, 4, 10, 11]
(.force false [1, 2, 2, 3, 4, 10, 11]
(.force true [5, 5, 6, 7, 8, 9, 32]
(.force true [5, 5, 6, 7, 8, 32, 33]
(.leaf false [1, 2, 3, 4, 4, 10, 72])))))
(.force true [5, 5, 6, 7, 8, 9, 11]
(.force true [5, 6, 6, 7, 8, 9, 11]
(.force false [1, 1, 2, 3, 4, 10, 51]
(.force false [1, 1, 2, 3, 4, 51, 52]
(.leaf true [5, 6, 7, 7, 8, 9, 72]))))))
(.force true [5, 5, 6, 7, 8, 9, 10]
(.force true [5, 6, 6, 7, 8, 9, 10]
(.force true [5, 6, 7, 7, 8, 9, 10]
(.force false [1, 1, 2, 3, 4, 50, 51]
(.force false [1, 1, 2, 3, 50, 51, 52]
(.leaf true [6, 7, 8, 8, 9, 10, 112]))))))))))))
(.fork 5
(.fork 6
(.fork 7
(.force false [1, 1, 2, 3, 5, 6, 7]
(.force false [1, 2, 2, 3, 5, 6, 7]
(.force false [1, 2, 3, 3, 5, 6, 7]
(.force false [1, 2, 3, 5, 5, 6, 7]
(.force false [1, 2, 3, 5, 6, 6, 7]
(.force true [4, 4, 25, 26, 27, 29, 30]
(.force true [4, 25, 26, 26, 27, 29, 30]
(.leaf false [1, 2, 3, 5, 5, 6, 145]))))))))
(.fork 8
(.force false [1, 1, 2, 3, 5, 6, 8]
(.force false [1, 2, 2, 3, 5, 6, 8]
(.force false [1, 2, 3, 3, 5, 6, 8]
(.force false [1, 2, 3, 5, 5, 6, 8]
(.force true [4, 4, 7, 26, 27, 28, 30]
(.force true [4, 7, 26, 26, 27, 28, 30]
(.leaf false [1, 2, 3, 5, 5, 6, 126])))))))
(.fork 9
(.force false [1, 1, 2, 3, 5, 6, 9]
(.force false [1, 2, 2, 3, 5, 6, 9]
(.force false [1, 2, 3, 3, 5, 6, 9]
(.force false [1, 2, 3, 5, 5, 6, 9]
(.force false [1, 2, 3, 5, 6, 6, 9]
(.force false [1, 2, 3, 5, 6, 9, 9]
(.force true [4, 4, 7, 8, 27, 28, 29]
(.force true [4, 7, 8, 8, 31, 32, 35]
(.leaf false [1, 1, 2, 3, 5, 6, 107])))))))))
(.fork 10
(.force false [1, 1, 2, 3, 5, 6, 10]
(.force false [1, 2, 2, 3, 5, 6, 10]
(.force false [1, 2, 3, 5, 6, 6, 10]
(.force false [1, 2, 3, 5, 6, 10, 10]
(.force true [4, 4, 7, 8, 9, 28, 29]
(.force true [4, 7, 8, 9, 9, 33, 37]
(.leaf false [1, 1, 2, 3, 5, 6, 89])))))))
(.fork 11
(.force false [1, 1, 2, 3, 5, 6, 11]
(.force false [1, 2, 2, 3, 5, 6, 11]
(.force true [4, 4, 7, 8, 9, 10, 29]
(.force true [4, 4, 7, 8, 9, 29, 30]
(.leaf false [1, 2, 3, 3, 5, 6, 71])))))
(.force true [4, 4, 7, 8, 9, 10, 11]
(.force false [1, 1, 2, 3, 5, 6, 53]
(.force false [1, 2, 3, 5, 6, 53, 53]
(.leaf true [7, 7, 8, 9, 10, 11, 71])))))))))
(.fork 7
(.fork 8
(.force false [1, 1, 2, 3, 5, 7, 8]
(.force false [1, 2, 2, 3, 5, 7, 8]
(.force false [1, 2, 3, 3, 5, 7, 8]
(.force false [1, 2, 3, 5, 5, 7, 8]
(.force true [4, 4, 6, 27, 28, 29, 31]
(.force true [4, 6, 27, 27, 28, 29, 31]
(.leaf false [1, 2, 3, 5, 5, 7, 129])))))))
(.fork 9
(.force false [1, 1, 2, 3, 5, 7, 9]
(.force false [1, 2, 2, 3, 5, 7, 9]
(.force false [1, 2, 3, 3, 5, 7, 9]
(.force false [1, 2, 3, 5, 5, 7, 9]
(.force false [1, 2, 3, 5, 7, 7, 9]
(.force false [1, 2, 3, 5, 7, 9, 9]
(.force true [4, 4, 6, 8, 28, 29, 30]
(.force true [4, 6, 8, 8, 32, 34, 36]
(.leaf false [1, 1, 2, 3, 5, 7, 109])))))))))
(.fork 10
(.force false [1, 1, 2, 3, 5, 7, 10]
(.force false [1, 2, 2, 3, 5, 7, 10]
(.force false [1, 2, 3, 5, 7, 7, 10]
(.force false [1, 2, 3, 5, 7, 10, 10]
(.force true [4, 4, 6, 8, 9, 29, 30]
(.force true [4, 6, 8, 9, 9, 35, 38]
(.leaf false [1, 1, 2, 3, 5, 7, 90])))))))
(.fork 11
(.force false [1, 1, 2, 3, 5, 7, 11]
(.force false [1, 2, 2, 3, 5, 7, 11]
(.force true [4, 4, 6, 8, 9, 10, 30]
(.force true [4, 4, 6, 8, 9, 30, 31]
(.leaf false [1, 2, 3, 3, 5, 7, 71])))))
(.force true [4, 4, 6, 8, 9, 10, 11]
(.force true [4, 6, 6, 8, 9, 10, 11]
(.force false [1, 1, 2, 3, 5, 7, 52]
(.force false [1, 1, 2, 3, 5, 52, 54]
(.leaf true [4, 6, 8, 9, 10, 10, 71])))))))))
(.fork 8
(.fork 9
(.force false [1, 1, 2, 3, 5, 8, 9]
(.force false [1, 2, 2, 3, 5, 8, 9]
(.force false [1, 2, 3, 3, 5, 8, 9]
(.force true [4, 4, 6, 7, 29, 30, 31]
(.force true [4, 6, 7, 29, 30, 31, 31]
(.leaf false [1, 2, 3, 5, 8, 8, 111]))))))
(.fork 10
(.force false [1, 1, 2, 3, 5, 8, 10]
(.force false [1, 2, 2, 3, 5, 8, 10]
(.force false [1, 2, 3, 5, 8, 8, 10]
(.force false [1, 2, 3, 5, 8, 10, 10]
(.force true [4, 4, 6, 7, 9, 30, 31]
(.force true [4, 6, 7, 9, 9, 37, 39]
(.leaf false [1, 1, 2, 3, 5, 8, 91])))))))
(.fork 11
(.force false [1, 1, 2, 3, 5, 8, 11]
(.force false [1, 2, 2, 3, 5, 8, 11]
(.force true [4, 4, 6, 7, 9, 10, 31]
(.force true [4, 4, 6, 7, 9, 31, 32]
(.leaf false [1, 2, 3, 3, 5, 8, 71])))))
(.force true [4, 4, 6, 7, 9, 10, 11]
(.force true [4, 6, 6, 7, 9, 10, 11]
(.force false [1, 1, 2, 3, 5, 8, 51]
(.force false [1, 1, 2, 3, 5, 51, 53]
(.leaf true [4, 6, 7, 9, 9, 10, 71]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 2, 3, 5, 9, 10]
(.force false [1, 2, 2, 3, 5, 9, 10]
(.force false [1, 2, 3, 3, 5, 9, 10]
(.force true [4, 4, 6, 7, 8, 31, 32]
(.force true [4, 4, 6, 7, 31, 32, 33]
(.leaf false [1, 2, 3, 5, 5, 9, 92]))))))
(.fork 11
(.force false [1, 1, 2, 3, 5, 9, 11]
(.force false [1, 2, 2, 3, 5, 9, 11]
(.force true [4, 4, 6, 7, 8, 10, 32]
(.force true [4, 4, 6, 7, 8, 32, 33]
(.leaf false [1, 2, 3, 3, 5, 9, 71])))))
(.force true [4, 4, 6, 7, 8, 10, 11]
(.force true [4, 6, 6, 7, 8, 10, 11]
(.force false [1, 1, 2, 3, 5, 9, 50]
(.force false [1, 1, 2, 3, 5, 50, 52]
(.leaf true [4, 6, 7, 8, 8, 10, 71])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 2, 3, 5, 10, 11]
(.force false [1, 2, 2, 3, 5, 10, 11]
(.force true [4, 4, 6, 7, 8, 9, 33]
(.force true [4, 4, 6, 7, 9, 33, 34]
(.leaf false [1, 2, 3, 5, 5, 10, 71])))))
(.force true [4, 4, 6, 7, 8, 9, 11]
(.force true [4, 6, 6, 7, 8, 9, 11]
(.force false [1, 1, 2, 3, 5, 10, 49]
(.force false [1, 1, 2, 3, 5, 49, 51]
(.leaf true [4, 6, 7, 7, 8, 9, 71]))))))
(.force true [4, 4, 6, 7, 8, 9, 10]
(.force true [4, 6, 6, 7, 8, 9, 10]
(.force true [4, 6, 7, 7, 8, 9, 10]
(.force false [1, 1, 2, 3, 5, 48, 50]
(.force false [1, 1, 2, 3, 48, 50, 51]
(.leaf true [6, 6, 7, 8, 9, 10, 110])))))))))))
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 2, 3, 6, 7, 8]
(.force false [1, 2, 2, 3, 6, 7, 8]
(.force false [1, 2, 3, 3, 6, 7, 8]
(.force false [1, 2, 3, 6, 6, 7, 8]
(.force true [4, 4, 5, 28, 29, 30, 33]
(.force true [4, 5, 28, 29, 29, 30, 33]
(.leaf false [1, 2, 3, 6, 6, 7, 133])))))))
(.fork 9
(.force false [1, 1, 2, 3, 6, 7, 9]
(.force false [1, 2, 2, 3, 6, 7, 9]
(.force false [1, 2, 3, 3, 6, 7, 9]
(.force false [1, 2, 3, 6, 6, 7, 9]
(.force false [1, 2, 3, 6, 7, 7, 9]
(.force false [1, 2, 3, 6, 7, 9, 9]
(.force true [4, 4, 5, 8, 29, 30, 31]
(.force true [4, 5, 8, 8, 34, 35, 37]
(.leaf false [1, 1, 2, 3, 6, 7, 111])))))))))
(.fork 10
(.force false [1, 1, 2, 3, 6, 7, 10]
(.force false [1, 2, 2, 3, 6, 7, 10]
(.force false [1, 2, 3, 3, 6, 7, 10]
(.force true [4, 4, 5, 8, 9, 30, 31]
(.force true [4, 5, 5, 9, 30, 31, 32]
(.leaf false [1, 2, 3, 6, 6, 7, 91]))))))
(.fork 11
(.force false [1, 1, 2, 3, 6, 7, 11]
(.force false [1, 2, 2, 3, 6, 7, 11]
(.force true [4, 4, 5, 8, 9, 10, 31]
(.force true [4, 4, 5, 8, 9, 31, 32]
(.leaf false [1, 2, 3, 3, 6, 7, 71])))))
(.force true [4, 4, 5, 8, 9, 10, 11]
(.force true [4, 5, 5, 8, 9, 10, 11]
(.force false [1, 1, 2, 3, 6, 7, 51]
(.force false [1, 1, 2, 3, 6, 51, 52]
(.leaf true [4, 5, 8, 9, 9, 10, 71])))))))))
(.fork 8
(.fork 9
(.force false [1, 1, 2, 3, 6, 8, 9]
(.force false [1, 2, 2, 3, 6, 8, 9]
(.force false [1, 2, 3, 3, 6, 8, 9]
(.force true [4, 4, 5, 7, 30, 31, 32]
(.force true [4, 5, 7, 30, 30, 31, 32]
(.leaf false [1, 2, 3, 6, 6, 8, 113]))))))
(.fork 10
(.force false [1, 1, 2, 3, 6, 8, 10]
(.force false [1, 2, 2, 3, 6, 8, 10]
(.force false [1, 2, 3, 3, 6, 8, 10]
(.force true [4, 4, 5, 7, 9, 31, 32]
(.force true [4, 4, 5, 9, 31, 32, 33]
(.leaf false [1, 2, 3, 6, 6, 8, 92]))))))
(.fork 11
(.force false [1, 1, 2, 3, 6, 8, 11]
(.force false [1, 2, 2, 3, 6, 8, 11]
(.force true [4, 4, 5, 7, 9, 10, 32]
(.force true [4, 4, 5, 7, 9, 32, 33]
(.leaf false [1, 2, 3, 3, 6, 8, 71])))))
(.force true [4, 4, 5, 7, 9, 10, 11]
(.force true [4, 5, 5, 7, 9, 10, 11]
(.force false [1, 1, 2, 3, 6, 8, 50]
(.force false [1, 2, 2, 3, 6, 50, 51]
(.leaf true [4, 5, 7, 9, 9, 10, 71]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 2, 3, 6, 9, 10]
(.force false [1, 2, 2, 3, 6, 9, 10]
(.force false [1, 2, 3, 3, 6, 9, 10]
(.force true [4, 4, 5, 7, 8, 32, 33]
(.force true [4, 5, 5, 7, 32, 33, 34]
(.leaf false [1, 2, 3, 6, 6, 9, 93]))))))
(.fork 11
(.force false [1, 1, 2, 3, 6, 9, 11]
(.force false [1, 2, 2, 3, 6, 9, 11]
(.force true [4, 4, 5, 7, 8, 10, 33]
(.force true [4, 4, 5, 7, 8, 33, 34]
(.leaf false [1, 2, 3, 3, 6, 9, 71])))))
(.force true [4, 4, 5, 7, 8, 10, 11]
(.force true [4, 5, 5, 7, 8, 10, 11]
(.force false [1, 1, 2, 3, 6, 9, 49]
(.force false [1, 1, 2, 3, 6, 49, 50]
(.leaf true [4, 5, 7, 7, 8, 10, 71])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 2, 3, 6, 10, 11]
(.force false [1, 2, 2, 3, 6, 10, 11]
(.force true [4, 4, 5, 7, 8, 9, 34]
(.force true [4, 5, 5, 7, 9, 34, 35]
(.leaf false [1, 2, 3, 6, 6, 10, 71])))))
(.force true [4, 4, 5, 7, 8, 9, 11]
(.force true [4, 5, 5, 7, 8, 9, 11]
(.force false [1, 1, 2, 3, 6, 10, 48]
(.force false [1, 2, 2, 3, 6, 48, 49]
(.leaf true [4, 5, 7, 7, 8, 9, 71]))))))
(.force true [4, 4, 5, 7, 8, 9, 10]
(.force true [4, 5, 5, 7, 8, 9, 10]
(.force true [4, 5, 7, 7, 8, 9, 10]
(.force false [1, 1, 2, 3, 6, 47, 48]
(.force false [1, 1, 2, 3, 47, 48, 50]
(.leaf true [5, 5, 7, 8, 9, 10, 108]))))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 2, 3, 7, 8, 9]
(.force false [1, 2, 2, 3, 7, 8, 9]
(.force false [1, 2, 3, 3, 7, 8, 9]
(.force true [4, 4, 5, 6, 31, 32, 33]
(.force true [4, 5, 6, 31, 32, 32, 33]
(.leaf false [1, 2, 3, 7, 7, 8, 115]))))))
(.fork 10
(.force false [1, 1, 2, 3, 7, 8, 10]
(.force false [1, 2, 2, 3, 7, 8, 10]
(.force true [4, 4, 5, 6, 9, 32, 33]
(.force true [4, 5, 6, 9, 32, 32, 33]
(.leaf false [1, 2, 3, 7, 7, 8, 93])))))
(.fork 11
(.force false [1, 1, 2, 3, 7, 8, 11]
(.force false [1, 2, 2, 3, 7, 8, 11]
(.force true [4, 4, 5, 6, 9, 10, 33]
(.force true [4, 4, 5, 6, 9, 33, 34]
(.leaf false [1, 2, 3, 3, 7, 8, 71])))))
(.force true [4, 4, 5, 6, 9, 10, 11]
(.force true [4, 5, 5, 6, 9, 10, 11]
(.force false [1, 1, 2, 3, 7, 8, 49]
(.force false [1, 2, 2, 3, 7, 49, 50]
(.leaf true [4, 5, 6, 9, 9, 10, 71]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 2, 3, 7, 9, 10]
(.force false [1, 2, 2, 3, 7, 9, 10]
(.force true [4, 4, 5, 6, 8, 33, 34]
(.force true [4, 5, 6, 8, 33, 33, 34]
(.leaf false [1, 2, 3, 7, 7, 9, 94])))))
(.fork 11
(.force false [1, 1, 2, 3, 7, 9, 11]
(.force false [1, 2, 2, 3, 7, 9, 11]
(.force true [4, 4, 5, 6, 8, 10, 34]
(.force true [4, 4, 5, 6, 8, 34, 35]
(.leaf false [1, 2, 3, 3, 7, 9, 71])))))
(.force true [4, 4, 5, 6, 8, 10, 11]
(.force true [4, 5, 5, 6, 8, 10, 11]
(.force false [1, 1, 2, 3, 7, 9, 48]
(.force false [1, 2, 2, 3, 7, 48, 49]
(.leaf true [4, 5, 6, 8, 8, 10, 71])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 2, 3, 7, 10, 11]
(.force false [1, 2, 2, 3, 7, 10, 11]
(.force true [4, 4, 5, 6, 8, 9, 35]
(.force true [4, 5, 6, 6, 9, 35, 36]
(.leaf false [1, 2, 3, 7, 7, 10, 71])))))
(.force true [4, 4, 5, 6, 8, 9, 11]
(.force true [4, 5, 5, 6, 8, 9, 11]
(.force false [1, 1, 2, 3, 7, 10, 47]
(.force false [1, 1, 2, 3, 7, 47, 48]
(.leaf true [4, 5, 6, 6, 8, 9, 71]))))))
(.force true [4, 4, 5, 6, 8, 9, 10]
(.force true [4, 5, 5, 6, 8, 9, 10]
(.force true [4, 5, 6, 6, 8, 9, 10]
(.force false [1, 1, 2, 3, 7, 46, 47]
(.force false [1, 1, 2, 3, 46, 47, 48]
(.leaf true [4, 5, 6, 8, 9, 9, 107])))))))))
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 2, 3, 8, 9, 10]
(.force false [1, 2, 2, 3, 8, 9, 10]
(.force true [4, 4, 5, 6, 7, 34, 35]
(.force true [4, 5, 6, 7, 34, 35, 35]
(.leaf false [1, 2, 3, 8, 8, 9, 95])))))
(.fork 11
(.force false [1, 1, 2, 3, 8, 9, 11]
(.force false [1, 2, 2, 3, 8, 9, 11]
(.force true [4, 4, 5, 6, 7, 10, 35]
(.force true [4, 4, 5, 6, 7, 35, 36]
(.leaf false [1, 2, 3, 3, 8, 9, 71])))))
(.force true [4, 4, 5, 6, 7, 10, 11]
(.force true [4, 5, 5, 6, 7, 10, 11]
(.force false [1, 1, 2, 3, 8, 9, 47]
(.force false [1, 1, 2, 3, 8, 47, 48]
(.leaf true [4, 5, 6, 7, 7, 10, 71])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 2, 3, 8, 10, 11]
(.force true [4, 4, 5, 6, 7, 9, 36]
(.force true [4, 5, 6, 7, 9, 36, 36]
(.leaf false [1, 2, 3, 8, 8, 10, 71]))))
(.force true [4, 4, 5, 6, 7, 9, 11]
(.force true [4, 5, 5, 6, 7, 9, 11]
(.force false [1, 1, 2, 3, 8, 10, 46]
(.force false [1, 1, 2, 3, 8, 46, 47]
(.leaf true [4, 5, 6, 6, 7, 9, 71]))))))
(.force true [4, 4, 5, 6, 7, 9, 10]
(.force true [4, 5, 5, 6, 7, 9, 10]
(.force true [4, 5, 6, 6, 7, 9, 10]
(.force false [1, 1, 2, 3, 8, 45, 46]
(.force false [1, 2, 2, 3, 45, 46, 47]
(.leaf true [4, 5, 6, 7, 9, 9, 106]))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 2, 3, 9, 10, 11]
(.force false [1, 2, 3, 3, 9, 10, 11]
(.force true [4, 4, 5, 6, 7, 8, 37]
(.force true [4, 5, 6, 7, 7, 37, 39]
(.leaf false [1, 2, 3, 9, 9, 10, 71])))))
(.force true [4, 4, 5, 6, 7, 8, 11]
(.force true [4, 5, 5, 6, 7, 8, 11]
(.force false [1, 1, 2, 3, 9, 10, 45]
(.force false [1, 1, 2, 3, 9, 45, 46]
(.leaf true [4, 5, 6, 6, 7, 8, 71]))))))
(.force true [4, 4, 5, 6, 7, 8, 10]
(.force true [4, 5, 5, 6, 7, 8, 10]
(.force true [4, 5, 6, 6, 7, 8, 10]
(.force false [1, 1, 2, 3, 9, 44, 45]
(.force false [1, 1, 2, 3, 44, 45, 46]
(.leaf true [4, 5, 6, 7, 7, 8, 105])))))))
(.force true [4, 4, 5, 6, 7, 8, 9]
(.force true [4, 5, 5, 6, 7, 8, 9]
(.force true [4, 5, 6, 6, 7, 8, 9]
(.force false [1, 1, 2, 3, 43, 44, 45]
(.force false [1, 2, 3, 43, 43, 44, 45]
(.leaf true [5, 6, 7, 7, 8, 9, 139]))))))))))))
(.fork 4
(.fork 5
(.fork 6
(.fork 7
(.force false [1, 1, 2, 4, 5, 6, 7]
(.force false [1, 2, 2, 4, 5, 6, 7]
(.force false [1, 2, 4, 4, 5, 6, 7]
(.force false [1, 2, 4, 5, 5, 6, 7]
(.force false [1, 2, 4, 5, 6, 6, 7]
(.force true [3, 3, 26, 27, 29, 30, 31]
(.force true [3, 26, 26, 27, 29, 30, 31]
(.leaf false [1, 2, 4, 5, 5, 6, 149]))))))))
(.fork 8
(.force false [1, 1, 2, 4, 5, 6, 8]
(.force false [1, 2, 2, 4, 5, 6, 8]
(.force false [1, 2, 4, 4, 5, 6, 8]
(.force false [1, 2, 4, 5, 5, 6, 8]
(.force true [3, 3, 7, 27, 28, 30, 31]
(.force true [3, 7, 27, 27, 28, 30, 31]
(.leaf false [1, 2, 4, 5, 6, 6, 129])))))))
(.fork 9
(.force false [1, 1, 2, 4, 5, 6, 9]
(.force false [1, 2, 2, 4, 5, 6, 9]
(.force false [1, 2, 4, 4, 5, 6, 9]
(.force false [1, 2, 4, 5, 5, 6, 9]
(.force true [3, 3, 7, 8, 28, 29, 31]
(.force true [3, 3, 7, 28, 29, 31, 32]
(.leaf false [1, 2, 4, 5, 6, 6, 109])))))))
(.fork 10
(.force false [1, 1, 2, 4, 5, 6, 10]
(.force false [1, 2, 2, 4, 5, 6, 10]
(.force false [1, 2, 4, 5, 6, 6, 10]
(.force false [1, 2, 4, 5, 6, 10, 10]
(.force true [3, 3, 7, 8, 9, 29, 30]
(.force true [3, 7, 8, 9, 9, 34, 38]
(.leaf false [1, 1, 2, 4, 5, 6, 89])))))))
(.fork 11
(.force false [1, 1, 2, 4, 5, 6, 11]
(.force false [1, 2, 2, 4, 5, 6, 11]
(.force true [3, 3, 7, 8, 9, 10, 30]
(.force true [3, 3, 7, 8, 10, 30, 31]
(.leaf false [1, 2, 4, 4, 5, 6, 70])))))
(.force true [3, 3, 7, 8, 9, 10, 11]
(.force true [3, 7, 7, 8, 9, 10, 11]
(.force false [1, 1, 2, 4, 5, 6, 51]
(.force false [1, 2, 4, 4, 5, 51, 55]
(.leaf true [7, 7, 8, 9, 10, 11, 70]))))))))))
(.fork 7
(.fork 8
(.force false [1, 1, 2, 4, 5, 7, 8]
(.force false [1, 2, 2, 4, 5, 7, 8]
(.force false [1, 2, 4, 4, 5, 7, 8]
(.force false [1, 2, 4, 5, 5, 7, 8]
(.force true [3, 3, 6, 28, 29, 31, 32]
(.force true [3, 6, 28, 29, 29, 31, 32]
(.leaf false [1, 2, 4, 5, 7, 7, 132])))))))
(.fork 9
(.force false [1, 1, 2, 4, 5, 7, 9]
(.force false [1, 2, 2, 4, 5, 7, 9]
(.force false [1, 2, 4, 4, 5, 7, 9]
(.force true [3, 3, 6, 8, 29, 30, 32]
(.force true [3, 6, 8, 29, 29, 30, 32]
(.leaf false [1, 2, 4, 5, 7, 7, 111]))))))
(.fork 10
(.force false [1, 1, 2, 4, 5, 7, 10]
(.force false [1, 2, 2, 4, 5, 7, 10]
(.force false [1, 2, 4, 5, 7, 7, 10]
(.force false [1, 2, 4, 5, 7, 10, 10]
(.force true [3, 3, 6, 8, 9, 30, 31]
(.force true [3, 6, 8, 9, 9, 36, 39]
(.leaf false [1, 1, 2, 4, 5, 7, 90])))))))
(.fork 11
(.force false [1, 1, 2, 4, 5, 7, 11]
(.force false [1, 2, 2, 4, 5, 7, 11]
(.force true [3, 3, 6, 8, 9, 10, 31]
(.force true [3, 3, 6, 8, 10, 31, 32]
(.leaf false [1, 2, 4, 4, 5, 7, 70])))))
(.force true [3, 3, 6, 8, 9, 10, 11]
(.force true [3, 6, 6, 8, 9, 10, 11]
(.force false [1, 1, 2, 4, 5, 7, 50]
(.force false [1, 1, 2, 4, 5, 50, 53]
(.leaf true [3, 6, 8, 9, 10, 10, 70])))))))))
(.fork 8
(.fork 9
(.force false [1, 1, 2, 4, 5, 8, 9]
(.force false [1, 2, 2, 4, 5, 8, 9]
(.force false [1, 2, 4, 4, 5, 8, 9]
(.force true [3, 3, 6, 7, 30, 31, 33]
(.force true [3, 6, 7, 30, 31, 31, 33]
(.leaf false [1, 2, 4, 5, 8, 8, 113]))))))
(.fork 10
(.force false [1, 1, 2, 4, 5, 8, 10]
(.force false [1, 2, 2, 4, 5, 8, 10]
(.force false [1, 2, 4, 5, 8, 8, 10]
(.force false [1, 2, 4, 5, 8, 10, 10]
(.force true [3, 3, 6, 7, 9, 31, 32]
(.force true [3, 6, 7, 9, 9, 38, 40]
(.leaf false [1, 1, 2, 4, 5, 8, 91])))))))
(.fork 11
(.force false [1, 1, 2, 4, 5, 8, 11]
(.force false [1, 2, 2, 4, 5, 8, 11]
(.force true [3, 3, 6, 7, 9, 10, 32]
(.force true [3, 3, 6, 7, 10, 32, 33]
(.leaf false [1, 2, 4, 4, 5, 8, 70])))))
(.force true [3, 3, 6, 7, 9, 10, 11]
(.force true [3, 6, 6, 7, 9, 10, 11]
(.force false [1, 1, 2, 4, 5, 8, 49]
(.force false [1, 1, 2, 4, 5, 49, 52]
(.leaf true [3, 6, 7, 9, 9, 10, 70]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 2, 4, 5, 9, 10]
(.force false [1, 2, 2, 4, 5, 9, 10]
(.force true [3, 3, 6, 7, 8, 32, 33]
(.force true [3, 6, 7, 8, 32, 33, 33]
(.leaf false [1, 2, 4, 5, 9, 9, 92])))))
(.fork 11
(.force false [1, 1, 2, 4, 5, 9, 11]
(.force false [1, 2, 2, 4, 5, 9, 11]
(.force true [3, 3, 6, 7, 8, 10, 33]
(.force true [3, 3, 6, 7, 10, 33, 34]
(.leaf false [1, 2, 4, 5, 5, 9, 70])))))
(.force true [3, 3, 6, 7, 8, 10, 11]
(.force true [3, 6, 6, 7, 8, 10, 11]
(.force false [1, 1, 2, 4, 5, 9, 48]
(.force false [1, 1, 2, 4, 5, 48, 51]
(.leaf true [3, 6, 7, 8, 8, 10, 70])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 2, 4, 5, 10, 11]
(.force false [1, 2, 2, 4, 5, 10, 11]
(.force true [3, 3, 6, 7, 8, 9, 34]
(.force true [3, 3, 6, 7, 8, 34, 35]
(.leaf false [1, 2, 4, 4, 5, 10, 70])))))
(.force true [3, 3, 6, 7, 8, 9, 11]
(.force true [3, 6, 6, 7, 8, 9, 11]
(.force false [1, 1, 2, 4, 5, 10, 47]
(.force false [1, 1, 2, 4, 5, 47, 50]
(.leaf true [3, 6, 7, 7, 8, 9, 70]))))))
(.force true [3, 3, 6, 7, 8, 9, 10]
(.force true [3, 6, 6, 7, 8, 9, 10]
(.force true [3, 6, 7, 7, 8, 9, 10]
(.force false [1, 1, 2, 4, 5, 46, 49]
(.force false [1, 2, 4, 5, 46, 46, 50]
(.leaf true [6, 6, 7, 8, 9, 10, 108])))))))))))
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 2, 4, 6, 7, 8]
(.force false [1, 2, 2, 4, 6, 7, 8]
(.force false [1, 2, 4, 4, 6, 7, 8]
(.force false [1, 2, 4, 6, 6, 7, 8]
(.force true [3, 3, 5, 29, 30, 32, 34]
(.force true [3, 5, 29, 29, 30, 32, 34]
(.leaf false [1, 2, 4, 6, 6, 7, 136])))))))
(.fork 9
(.force false [1, 1, 2, 4, 6, 7, 9]
(.force false [1, 2, 2, 4, 6, 7, 9]
(.force false [1, 2, 4, 4, 6, 7, 9]
(.force true [3, 3, 5, 8, 30, 31, 33]
(.force true [3, 5, 8, 30, 30, 31, 33]
(.leaf false [1, 2, 4, 6, 7, 7, 113]))))))
(.fork 10
(.force false [1, 1, 2, 4, 6, 7, 10]
(.force false [1, 2, 2, 4, 6, 7, 10]
(.force false [1, 2, 4, 4, 6, 7, 10]
(.force true [3, 3, 5, 8, 9, 31, 32]
(.force true [3, 3, 5, 9, 31, 32, 34]
(.leaf false [1, 2, 4, 6, 6, 7, 91]))))))
(.fork 11
(.force false [1, 1, 2, 4, 6, 7, 11]
(.force false [1, 2, 2, 4, 6, 7, 11]
(.force true [3, 3, 5, 8, 9, 10, 32]
(.force true [3, 3, 5, 8, 10, 32, 33]
(.leaf false [1, 2, 4, 4, 6, 7, 70])))))
(.force true [3, 3, 5, 8, 9, 10, 11]
(.force true [3, 5, 5, 8, 9, 10, 11]
(.force false [1, 1, 2, 4, 6, 7, 49]
(.force false [1, 1, 2, 4, 6, 49, 51]
(.leaf true [3, 5, 8, 9, 9, 10, 70])))))))))
(.fork 8
(.fork 9
(.force false [1, 1, 2, 4, 6, 8, 9]
(.force false [1, 2, 2, 4, 6, 8, 9]
(.force false [1, 2, 4, 4, 6, 8, 9]
(.force true [3, 3, 5, 7, 31, 32, 34]
(.force true [3, 5, 7, 31, 32, 32, 34]
(.leaf false [1, 2, 4, 6, 8, 8, 115]))))))
(.fork 10
(.force false [1, 1, 2, 4, 6, 8, 10]
(.force false [1, 2, 2, 4, 6, 8, 10]
(.force true [3, 3, 5, 7, 9, 32, 33]
(.force true [3, 5, 7, 9, 32, 32, 33]
(.leaf false [1, 2, 4, 6, 8, 8, 92])))))
(.fork 11
(.force false [1, 1, 2, 4, 6, 8, 11]
(.force false [1, 2, 2, 4, 6, 8, 11]
(.force true [3, 3, 5, 7, 9, 10, 33]
(.force true [3, 3, 5, 7, 10, 33, 34]
(.leaf false [1, 2, 4, 4, 6, 8, 70])))))
(.force true [3, 3, 5, 7, 9, 10, 11]
(.force true [3, 5, 5, 7, 9, 10, 11]
(.force false [1, 1, 2, 4, 6, 8, 48]
(.force false [1, 2, 2, 4, 6, 48, 50]
(.leaf true [3, 5, 7, 9, 9, 10, 70]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 2, 4, 6, 9, 10]
(.force false [1, 2, 2, 4, 6, 9, 10]
(.force false [1, 2, 4, 4, 6, 9, 10]
(.force true [3, 3, 5, 7, 8, 33, 34]
(.force true [3, 3, 5, 7, 33, 34, 36]
(.leaf false [1, 2, 4, 6, 6, 9, 93]))))))
(.fork 11
(.force false [1, 1, 2, 4, 6, 9, 11]
(.force false [1, 2, 2, 4, 6, 9, 11]
(.force true [3, 3, 5, 7, 8, 10, 34]
(.force true [3, 3, 5, 8, 10, 34, 35]
(.leaf false [1, 2, 4, 6, 6, 9, 70])))))
(.force true [3, 3, 5, 7, 8, 10, 11]
(.force true [3, 5, 5, 7, 8, 10, 11]
(.force false [1, 1, 2, 4, 6, 9, 47]
(.force false [1, 1, 2, 4, 6, 47, 49]
(.leaf true [3, 5, 7, 7, 8, 10, 70])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 2, 4, 6, 10, 11]
(.force false [1, 2, 2, 4, 6, 10, 11]
(.force true [3, 3, 5, 7, 8, 9, 35]
(.force true [3, 3, 5, 7, 8, 35, 36]
(.leaf false [1, 2, 4, 4, 6, 10, 70])))))
(.force true [3, 3, 5, 7, 8, 9, 11]
(.force true [3, 5, 5, 7, 8, 9, 11]
(.force false [1, 1, 2, 4, 6, 10, 46]
(.force false [1, 2, 2, 4, 6, 46, 48]
(.leaf true [3, 5, 7, 7, 8, 9, 70]))))))
(.force true [3, 3, 5, 7, 8, 9, 10]
(.force true [3, 5, 5, 7, 8, 9, 10]
(.force false [1, 1, 2, 4, 6, 45, 47]
(.force false [1, 2, 4, 6, 45, 45, 47]
(.leaf true [5, 5, 7, 8, 9, 10, 106])))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 2, 4, 7, 8, 9]
(.force false [1, 2, 2, 4, 7, 8, 9]
(.force false [1, 2, 4, 4, 7, 8, 9]
(.force true [3, 3, 5, 6, 32, 33, 35]
(.force true [3, 5, 6, 32, 32, 33, 35]
(.leaf false [1, 2, 4, 7, 7, 8, 117]))))))
(.fork 10
(.force false [1, 1, 2, 4, 7, 8, 10]
(.force false [1, 2, 2, 4, 7, 8, 10]
(.force false [1, 2, 4, 4, 7, 8, 10]
(.force true [3, 3, 5, 6, 9, 33, 34]
(.force true [3, 5, 5, 6, 33, 34, 36]
(.leaf false [1, 2, 4, 7, 7, 8, 93]))))))
(.fork 11
(.force false [1, 1, 2, 4, 7, 8, 11]
(.force false [1, 2, 2, 4, 7, 8, 11]
(.force true [3, 3, 5, 6, 9, 10, 34]
(.force true [3, 3, 5, 6, 10, 34, 35]
(.leaf false [1, 2, 4, 4, 7, 8, 70])))))
(.force true [3, 3, 5, 6, 9, 10, 11]
(.force true [3, 5, 5, 6, 9, 10, 11]
(.force false [1, 1, 2, 4, 7, 8, 47]
(.force false [1, 2, 2, 4, 7, 47, 49]
(.leaf true [3, 5, 6, 9, 9, 10, 70]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 2, 4, 7, 9, 10]
(.force false [1, 2, 2, 4, 7, 9, 10]
(.force true [3, 3, 5, 6, 8, 34, 35]
(.force true [3, 5, 6, 8, 34, 35, 35]
(.leaf false [1, 2, 4, 7, 9, 9, 94])))))
(.fork 11
(.force false [1, 1, 2, 4, 7, 9, 11]
(.force false [1, 2, 2, 4, 7, 9, 11]
(.force true [3, 3, 5, 6, 8, 10, 35]
(.force true [3, 5, 5, 6, 10, 35, 36]
(.leaf false [1, 2, 4, 7, 7, 9, 70])))))
(.force true [3, 3, 5, 6, 8, 10, 11]
(.force true [3, 5, 5, 6, 8, 10, 11]
(.force false [1, 1, 2, 4, 7, 9, 46]
(.force false [1, 2, 2, 4, 7, 46, 48]
(.leaf true [3, 5, 6, 8, 8, 10, 70])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 2, 4, 7, 10, 11]
(.force false [1, 2, 2, 4, 7, 10, 11]
(.force true [3, 3, 5, 6, 8, 9, 36]
(.force true [3, 3, 5, 6, 8, 36, 37]
(.leaf false [1, 2, 4, 4, 7, 10, 70])))))
(.force true [3, 3, 5, 6, 8, 9, 11]
(.force true [3, 5, 5, 6, 8, 9, 11]
(.force false [1, 1, 2, 4, 7, 10, 45]
(.force false [1, 1, 2, 4, 7, 45, 47]
(.leaf true [3, 5, 6, 6, 8, 9, 70]))))))
(.force true [3, 3, 5, 6, 8, 9, 10]
(.force true [3, 5, 5, 6, 8, 9, 10]
(.force true [3, 5, 6, 6, 8, 9, 10]
(.force false [1, 1, 2, 4, 7, 44, 46]
(.force false [1, 1, 2, 4, 44, 46, 47]
(.leaf true [3, 5, 6, 8, 9, 9, 105])))))))))
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 2, 4, 8, 9, 10]
(.force false [1, 2, 2, 4, 8, 9, 10]
(.force true [3, 3, 5, 6, 7, 35, 36]
(.force true [3, 5, 6, 7, 35, 35, 36]
(.leaf false [1, 2, 4, 8, 8, 9, 95])))))
(.fork 11
(.force false [1, 1, 2, 4, 8, 9, 11]
(.force false [1, 2, 2, 4, 8, 9, 11]
(.force true [3, 3, 5, 6, 7, 10, 36]
(.force true [3, 5, 5, 6, 10, 36, 37]
(.leaf false [1, 2, 4, 8, 8, 9, 70])))))
(.force true [3, 3, 5, 6, 7, 10, 11]
(.force true [3, 5, 5, 6, 7, 10, 11]
(.force false [1, 1, 2, 4, 8, 9, 45]
(.force false [1, 1, 2, 4, 8, 45, 47]
(.leaf true [3, 5, 6, 7, 7, 10, 70])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 2, 4, 8, 10, 11]
(.force false [1, 2, 2, 4, 8, 10, 11]
(.force true [3, 3, 5, 6, 7, 9, 37]
(.force true [3, 3, 5, 6, 7, 37, 38]
(.leaf false [1, 2, 4, 4, 8, 10, 70])))))
(.force true [3, 3, 5, 6, 7, 9, 11]
(.force true [3, 5, 5, 6, 7, 9, 11]
(.force false [1, 1, 2, 4, 8, 10, 44]
(.force false [1, 1, 2, 4, 8, 44, 46]
(.leaf true [3, 5, 6, 6, 7, 9, 70]))))))
(.force true [3, 3, 5, 6, 7, 9, 10]
(.force true [3, 5, 5, 6, 7, 9, 10]
(.force true [3, 5, 6, 6, 7, 9, 10]
(.force false [1, 1, 2, 4, 8, 43, 45]
(.force false [1, 2, 2, 4, 43, 45, 46]
(.leaf true [3, 5, 6, 7, 9, 9, 104]))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 2, 4, 9, 10, 11]
(.force true [3, 3, 5, 6, 7, 8, 38]
(.force true [3, 5, 6, 7, 8, 38, 38]
(.leaf false [1, 2, 4, 9, 9, 10, 70]))))
(.force true [3, 3, 5, 6, 7, 8, 11]
(.force true [3, 5, 5, 6, 7, 8, 11]
(.force false [1, 1, 2, 4, 9, 10, 43]
(.force false [1, 1, 2, 4, 9, 43, 45]
(.leaf true [3, 5, 6, 6, 7, 8, 70]))))))
(.force true [3, 3, 5, 6, 7, 8, 10]
(.force true [3, 5, 5, 6, 7, 8, 10]
(.force true [3, 5, 6, 6, 7, 8, 10]
(.force false [1, 1, 2, 4, 9, 42, 44]
(.force false [1, 1, 2, 4, 42, 44, 45]
(.leaf true [3, 5, 6, 7, 7, 8, 103])))))))
(.force true [3, 3, 5, 6, 7, 8, 9]
(.force true [3, 5, 5, 6, 7, 8, 9]
(.force true [3, 5, 6, 6, 7, 8, 9]
(.force false [1, 1, 2, 4, 41, 43, 44]
(.force false [1, 2, 4, 41, 41, 43, 44]
(.leaf true [5, 5, 6, 7, 8, 9, 136])))))))))))
(.fork 5
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 2, 5, 6, 7, 8]
(.force false [1, 2, 2, 5, 6, 7, 8]
(.force false [1, 2, 5, 5, 6, 7, 8]
(.force false [1, 2, 5, 6, 6, 7, 8]
(.force true [3, 3, 4, 30, 31, 34, 35]
(.force true [3, 4, 30, 30, 31, 34, 35]
(.leaf false [1, 2, 5, 6, 6, 7, 140])))))))
(.fork 9
(.force false [1, 1, 2, 5, 6, 7, 9]
(.force false [1, 2, 2, 5, 6, 7, 9]
(.force false [1, 2, 5, 5, 6, 7, 9]
(.force true [3, 3, 4, 8, 31, 32, 35]
(.force true [3, 4, 8, 31, 31, 32, 35]
(.leaf false [1, 2, 5, 6, 7, 7, 116]))))))
(.fork 10
(.force false [1, 1, 2, 5, 6, 7, 10]
(.force false [1, 2, 2, 5, 6, 7, 10]
(.force false [1, 2, 5, 5, 6, 7, 10]
(.force true [3, 3, 4, 8, 9, 32, 33]
(.force true [3, 3, 4, 8, 32, 33, 36]
(.leaf false [1, 2, 5, 6, 6, 7, 92]))))))
(.fork 11
(.force false [1, 1, 2, 5, 6, 7, 11]
(.force false [1, 2, 2, 5, 6, 7, 11]
(.force true [3, 3, 4, 8, 9, 10, 33]
(.force true [3, 4, 4, 8, 10, 33, 34]
(.leaf false [1, 2, 5, 5, 6, 7, 70])))))
(.force true [3, 3, 4, 8, 9, 10, 11]
(.force true [3, 4, 4, 8, 9, 10, 11]
(.force false [1, 1, 2, 5, 6, 7, 48]
(.force false [1, 1, 2, 5, 6, 48, 49]
(.leaf true [3, 4, 8, 8, 9, 10, 70])))))))))
(.fork 8
(.fork 9
(.force false [1, 1, 2, 5, 6, 8, 9]
(.force false [1, 2, 2, 5, 6, 8, 9]
(.force false [1, 2, 5, 5, 6, 8, 9]
(.force true [3, 3, 4, 7, 32, 33, 36]
(.force true [3, 4, 7, 32, 33, 33, 36]
(.leaf false [1, 2, 5, 6, 8, 8, 118]))))))
(.fork 10
(.force false [1, 1, 2, 5, 6, 8, 10]
(.force false [1, 2, 2, 5, 6, 8, 10]
(.force false [1, 2, 5, 5, 6, 8, 10]
(.force true [3, 3, 4, 7, 9, 33, 34]
(.force true [3, 3, 4, 7, 33, 34, 37]
(.leaf false [1, 2, 5, 6, 6, 8, 93]))))))
(.fork 11
(.force false [1, 1, 2, 5, 6, 8, 11]
(.force false [1, 2, 2, 5, 6, 8, 11]
(.force true [3, 3, 4, 7, 9, 10, 34]
(.force true [3, 4, 4, 7, 10, 34, 35]
(.leaf false [1, 2, 5, 5, 6, 8, 70])))))
(.force true [3, 3, 4, 7, 9, 10, 11]
(.force true [3, 4, 4, 7, 9, 10, 11]
(.force false [1, 1, 2, 5, 6, 8, 47]
(.force false [1, 1, 2, 5, 6, 47, 48]
(.leaf true [3, 4, 7, 7, 9, 10, 70]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 2, 5, 6, 9, 10]
(.force false [1, 2, 2, 5, 6, 9, 10]
(.force true [3, 3, 4, 7, 8, 34, 35]
(.force true [3, 4, 7, 8, 34, 35, 35]
(.leaf false [1, 2, 5, 6, 9, 9, 94])))))
(.fork 11
(.force false [1, 1, 2, 5, 6, 9, 11]
(.force false [1, 2, 2, 5, 6, 9, 11]
(.force true [3, 3, 4, 7, 8, 10, 35]
(.force true [3, 3, 4, 7, 10, 35, 36]
(.leaf false [1, 2, 5, 5, 6, 9, 70])))))
(.force true [3, 3, 4, 7, 8, 10, 11]
(.force true [3, 4, 4, 7, 8, 10, 11]
(.force false [1, 1, 2, 5, 6, 9, 46]
(.force false [1, 2, 2, 5, 6, 46, 47]
(.leaf true [3, 4, 7, 7, 8, 10, 70])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 2, 5, 6, 10, 11]
(.force false [1, 2, 2, 5, 6, 10, 11]
(.force true [3, 3, 4, 7, 8, 9, 36]
(.force true [3, 4, 4, 7, 8, 36, 37]
(.leaf false [1, 2, 5, 5, 6, 10, 70])))))
(.force true [3, 3, 4, 7, 8, 9, 11]
(.force true [3, 4, 7, 7, 8, 9, 11]
(.force false [1, 1, 2, 5, 6, 10, 45]
(.force false [1, 1, 2, 5, 6, 45, 49]
(.leaf true [3, 4, 7, 8, 8, 9, 70]))))))
(.force true [3, 3, 4, 7, 8, 9, 10]
(.force true [3, 4, 4, 7, 8, 9, 10]
(.force true [3, 4, 7, 7, 8, 9, 10]
(.force false [1, 1, 2, 5, 6, 44, 45]
(.force false [1, 1, 2, 5, 44, 45, 48]
(.leaf true [4, 4, 7, 8, 9, 10, 104]))))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 2, 5, 7, 8, 9]
(.force false [1, 2, 2, 5, 7, 8, 9]
(.force false [1, 2, 5, 5, 7, 8, 9]
(.force true [3, 3, 4, 6, 33, 34, 37]
(.force true [3, 4, 6, 33, 33, 34, 37]
(.leaf false [1, 2, 5, 7, 7, 8, 120]))))))
(.fork 10
(.force false [1, 1, 2, 5, 7, 8, 10]
(.force false [1, 2, 2, 5, 7, 8, 10]
(.force false [1, 2, 5, 5, 7, 8, 10]
(.force true [3, 3, 4, 6, 9, 34, 35]
(.force true [3, 4, 4, 6, 34, 35, 38]
(.leaf false [1, 2, 5, 7, 7, 8, 94]))))))
(.fork 11
(.force false [1, 1, 2, 5, 7, 8, 11]
(.force false [1, 2, 2, 5, 7, 8, 11]
(.force true [3, 3, 4, 6, 9, 10, 35]
(.force true [3, 4, 4, 6, 10, 35, 36]
(.leaf false [1, 2, 5, 5, 7, 8, 70])))))
(.force true [3, 3, 4, 6, 9, 10, 11]
(.force true [3, 4, 4, 6, 9, 10, 11]
(.force false [1, 1, 2, 5, 7, 8, 46]
(.force false [1, 2, 2, 5, 8, 46, 47]
(.leaf true [3, 4, 6, 9, 9, 10, 70]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 2, 5, 7, 9, 10]
(.force false [1, 2, 2, 5, 7, 9, 10]
(.force false [1, 2, 5, 5, 7, 9, 10]
(.force true [3, 3, 4, 6, 8, 35, 36]
(.force true [3, 3, 4, 6, 35, 36, 39]
(.leaf false [1, 2, 5, 7, 7, 9, 95]))))))
(.fork 11
(.force false [1, 1, 2, 5, 7, 9, 11]
(.force false [1, 2, 2, 5, 7, 9, 11]
(.force true [3, 3, 4, 6, 8, 10, 36]
(.force true [3, 3, 4, 6, 10, 36, 37]
(.leaf false [1, 2, 5, 5, 7, 9, 70])))))
(.force true [3, 3, 4, 6, 8, 10, 11]
(.force true [3, 4, 4, 6, 8, 10, 11]
(.force false [1, 1, 2, 5, 7, 9, 45]
(.force false [1, 1, 2, 5, 7, 45, 46]
(.leaf true [3, 4, 6, 6, 8, 10, 70])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 2, 5, 7, 10, 11]
(.force false [1, 2, 2, 5, 7, 10, 11]
(.force true [3, 3, 4, 6, 8, 9, 37]
(.force true [3, 4, 4, 6, 8, 37, 38]
(.leaf false [1, 2, 5, 5, 7, 10, 70])))))
(.force true [3, 3, 4, 6, 8, 9, 11]
(.force true [3, 4, 4, 6, 8, 9, 11]
(.force false [1, 1, 2, 5, 7, 10, 44]
(.force false [1, 2, 2, 5, 7, 44, 45]
(.leaf true [3, 4, 6, 6, 8, 9, 70]))))))
(.force true [3, 3, 4, 6, 8, 9, 10]
(.force true [3, 4, 4, 6, 8, 9, 10]
(.force true [3, 4, 6, 6, 8, 9, 10]
(.force false [1, 1, 2, 5, 7, 43, 44]
(.force false [1, 1, 2, 5, 43, 44, 46]
(.leaf true [3, 4, 6, 8, 9, 9, 103])))))))))
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 2, 5, 8, 9, 10]
(.force false [1, 2, 2, 5, 8, 9, 10]
(.force true [3, 3, 4, 6, 7, 36, 37]
(.force true [3, 4, 6, 7, 36, 36, 37]
(.leaf false [1, 2, 5, 8, 8, 9, 96])))))
(.fork 11
(.force false [1, 1, 2, 5, 8, 9, 11]
(.force false [1, 2, 2, 5, 8, 9, 11]
(.force true [3, 3, 4, 6, 7, 10, 37]
(.force true [3, 4, 4, 7, 10, 37, 38]
(.leaf false [1, 2, 5, 8, 8, 9, 70])))))
(.force true [3, 3, 4, 6, 7, 10, 11]
(.force true [3, 4, 4, 6, 7, 10, 11]
(.force false [1, 1, 2, 5, 8, 9, 44]
(.force false [1, 1, 2, 5, 8, 44, 45]
(.leaf true [3, 4, 6, 6, 7, 10, 70])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 2, 5, 8, 10, 11]
(.force false [1, 2, 2, 5, 8, 10, 11]
(.force true [3, 3, 4, 6, 7, 9, 38]
(.force true [3, 4, 4, 6, 7, 38, 39]
(.leaf false [1, 2, 5, 5, 8, 10, 70])))))
(.force true [3, 3, 4, 6, 7, 9, 11]
(.force true [3, 4, 4, 6, 7, 9, 11]
(.force false [1, 1, 2, 5, 8, 10, 43]
(.force false [1, 2, 2, 5, 8, 43, 44]
(.leaf true [3, 4, 6, 6, 7, 9, 70]))))))
(.force true [3, 3, 4, 6, 7, 9, 10]
(.force true [3, 4, 4, 6, 7, 9, 10]
(.force true [3, 4, 6, 6, 7, 9, 10]
(.force false [1, 1, 2, 5, 8, 42, 43]
(.force false [1, 2, 2, 5, 42, 43, 45]
(.leaf true [3, 4, 6, 7, 9, 9, 102]))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 2, 5, 9, 10, 11]
(.force false [1, 2, 2, 5, 9, 10, 11]
(.force true [3, 3, 4, 6, 7, 8, 39]
(.force true [3, 3, 4, 6, 7, 39, 40]
(.leaf false [1, 2, 5, 5, 9, 10, 70])))))
(.force true [3, 3, 4, 6, 7, 8, 11]
(.force true [3, 4, 4, 6, 7, 8, 11]
(.force false [1, 1, 2, 5, 9, 10, 42]
(.force false [1, 2, 2, 5, 9, 42, 43]
(.leaf true [3, 4, 6, 6, 7, 8, 70]))))))
(.force true [3, 3, 4, 6, 7, 8, 10]
(.force true [3, 4, 4, 6, 7, 8, 10]
(.force true [3, 4, 6, 6, 7, 8, 10]
(.force false [1, 1, 2, 5, 9, 41, 42]
(.force false [1, 1, 2, 5, 41, 42, 44]
(.leaf true [3, 4, 6, 7, 7, 8, 101])))))))
(.force true [3, 3, 4, 6, 7, 8, 9]
(.force true [3, 4, 4, 6, 7, 8, 9]
(.force true [3, 4, 6, 6, 7, 8, 9]
(.force false [1, 1, 2, 5, 40, 41, 43]
(.force false [1, 2, 5, 40, 40, 41, 43]
(.leaf true [3, 6, 6, 7, 8, 9, 133]))))))))))
(.fork 6
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 2, 6, 7, 8, 9]
(.force false [1, 2, 2, 6, 7, 8, 9]
(.force false [1, 2, 6, 6, 7, 8, 9]
(.force true [3, 3, 4, 5, 34, 35, 39]
(.force true [3, 4, 5, 34, 34, 35, 39]
(.leaf false [1, 2, 6, 7, 7, 8, 123]))))))
(.fork 10
(.force false [1, 1, 2, 6, 7, 8, 10]
(.force false [1, 2, 2, 6, 7, 8, 10]
(.force false [1, 2, 6, 6, 7, 8, 10]
(.force true [3, 3, 4, 5, 9, 35, 36]
(.force true [3, 3, 4, 5, 35, 36, 40]
(.leaf false [1, 2, 6, 7, 7, 8, 95]))))))
(.fork 11
(.force false [1, 1, 2, 6, 7, 8, 11]
(.force false [1, 2, 2, 6, 7, 8, 11]
(.force true [3, 3, 4, 5, 9, 10, 36]
(.force true [3, 4, 5, 5, 10, 36, 37]
(.leaf false [1, 2, 6, 6, 7, 8, 70])))))
(.force true [3, 3, 4, 5, 9, 10, 11]
(.force true [3, 4, 4, 5, 9, 10, 11]
(.force false [1, 1, 2, 6, 7, 8, 45]
(.force false [1, 2, 2, 6, 8, 45, 46]
(.leaf true [3, 4, 5, 9, 9, 10, 70]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 2, 6, 7, 9, 10]
(.force false [1, 2, 2, 6, 7, 9, 10]
(.force true [3, 3, 4, 5, 8, 36, 37]
(.force true [3, 4, 5, 8, 36, 37, 37]
(.leaf false [1, 2, 6, 7, 9, 9, 96])))))
(.fork 11
(.force false [1, 1, 2, 6, 7, 9, 11]
(.force false [1, 2, 2, 6, 7, 9, 11]
(.force true [3, 3, 4, 5, 8, 10, 37]
(.force true [3, 4, 4, 5, 10, 37, 38]
(.leaf false [1, 2, 6, 6, 7, 9, 70])))))
(.force true [3, 3, 4, 5, 8, 10, 11]
(.force true [3, 4, 4, 5, 8, 10, 11]
(.force false [1, 1, 2, 6, 7, 9, 44]
(.force false [1, 1, 2, 6, 9, 44, 45]
(.leaf true [3, 4, 5, 8, 8, 10, 70])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 2, 6, 7, 10, 11]
(.force false [1, 2, 2, 6, 7, 10, 11]
(.force true [3, 3, 4, 5, 8, 9, 38]
(.force true [3, 4, 5, 5, 8, 38, 39]
(.leaf false [1, 2, 6, 6, 7, 10, 70])))))
(.force true [3, 3, 4, 5, 8, 9, 11]
(.force true [3, 4, 4, 5, 8, 9, 11]
(.force false [1, 1, 2, 6, 7, 10, 43]
(.force false [1, 1, 2, 6, 7, 43, 44]
(.leaf true [3, 4, 5, 5, 8, 9, 70]))))))
(.force true [3, 3, 4, 5, 8, 9, 10]
(.force true [3, 4, 4, 5, 8, 9, 10]
(.force true [3, 4, 5, 5, 8, 9, 10]
(.force false [1, 1, 2, 6, 7, 42, 43]
(.force false [1, 1, 2, 6, 42, 43, 44]
(.leaf true [3, 4, 5, 8, 8, 9, 102])))))))))
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 2, 6, 8, 9, 10]
(.force false [1, 2, 2, 6, 8, 9, 10]
(.force true [3, 3, 4, 5, 7, 37, 38]
(.force true [3, 4, 5, 7, 37, 37, 38]
(.leaf false [1, 2, 6, 8, 8, 9, 97])))))
(.fork 11
(.force false [1, 1, 2, 6, 8, 9, 11]
(.force false [1, 2, 2, 6, 8, 9, 11]
(.force true [3, 3, 4, 5, 7, 10, 38]
(.force true [3, 3, 4, 5, 10, 38, 39]
(.leaf false [1, 2, 6, 6, 8, 9, 70])))))
(.force true [3, 3, 4, 5, 7, 10, 11]
(.force true [3, 4, 4, 5, 7, 10, 11]
(.force false [1, 1, 2, 6, 8, 9, 43]
(.force false [1, 2, 2, 6, 8, 43, 44]
(.leaf true [3, 4, 5, 7, 7, 10, 70])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 2, 6, 8, 10, 11]
(.force false [1, 2, 2, 6, 8, 10, 11]
(.force true [3, 3, 4, 5, 7, 9, 39]
(.force true [3, 4, 5, 5, 7, 39, 40]
(.leaf false [1, 2, 6, 6, 8, 10, 70])))))
(.force true [3, 3, 4, 5, 7, 9, 11]
(.force true [3, 4, 4, 5, 7, 9, 11]
(.force false [1, 1, 2, 6, 8, 10, 42]
(.force false [1, 1, 2, 6, 8, 42, 43]
(.leaf true [3, 4, 5, 5, 7, 9, 70]))))))
(.force true [3, 3, 4, 5, 7, 9, 10]
(.force true [3, 4, 4, 5, 7, 9, 10]
(.force true [3, 4, 5, 5, 7, 9, 10]
(.force false [1, 1, 2, 6, 8, 41, 42]
(.force false [1, 1, 2, 6, 41, 42, 43]
(.leaf true [3, 4, 5, 7, 7, 9, 101]))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 2, 6, 9, 10, 11]
(.force false [1, 2, 2, 6, 9, 10, 11]
(.force true [3, 3, 4, 5, 7, 8, 40]
(.force true [3, 4, 4, 5, 7, 40, 41]
(.leaf false [1, 2, 6, 6, 9, 10, 70])))))
(.force true [3, 3, 4, 5, 7, 8, 11]
(.force true [3, 4, 4, 5, 7, 8, 11]
(.force false [1, 1, 2, 6, 9, 10, 41]
(.force false [1, 1, 2, 6, 9, 41, 42]
(.leaf true [3, 4, 5, 5, 7, 8, 70]))))))
(.force true [3, 3, 4, 5, 7, 8, 10]
(.force true [3, 4, 4, 5, 7, 8, 10]
(.force true [3, 4, 5, 5, 7, 8, 10]
(.force false [1, 1, 2, 6, 9, 40, 41]
(.force false [1, 2, 2, 6, 40, 41, 42]
(.leaf true [3, 4, 5, 7, 7, 8, 100])))))))
(.force true [3, 3, 4, 5, 7, 8, 9]
(.force true [3, 4, 4, 5, 7, 8, 9]
(.force true [3, 4, 5, 5, 7, 8, 9]
(.force true [3, 4, 5, 7, 7, 8, 9]
(.force false [1, 1, 2, 6, 39, 40, 41]
(.force false [1, 1, 2, 39, 40, 41, 43]
(.leaf true [4, 4, 5, 7, 8, 9, 130]))))))))))
(.fork 7
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 2, 7, 8, 9, 10]
(.force false [1, 2, 2, 7, 8, 9, 10]
(.force true [3, 3, 4, 5, 6, 38, 39]
(.force true [3, 4, 5, 6, 38, 38, 39]
(.leaf false [1, 2, 7, 8, 8, 9, 98])))))
(.fork 11
(.force false [1, 1, 2, 7, 8, 9, 11]
(.force false [1, 2, 2, 7, 8, 9, 11]
(.force true [3, 3, 4, 5, 6, 10, 39]
(.force true [3, 3, 4, 5, 10, 39, 40]
(.leaf false [1, 2, 7, 7, 8, 9, 70])))))
(.force true [3, 3, 4, 5, 6, 10, 11]
(.force true [3, 4, 4, 5, 6, 10, 11]
(.force false [1, 1, 2, 7, 8, 9, 42]
(.force false [1, 1, 2, 7, 8, 42, 43]
(.leaf true [3, 4, 5, 6, 6, 10, 70])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 2, 7, 8, 10, 11]
(.force false [1, 2, 2, 7, 8, 10, 11]
(.force true [3, 3, 4, 5, 6, 9, 40]
(.force true [3, 4, 5, 6, 6, 40, 41]
(.leaf false [1, 2, 7, 7, 8, 10, 70])))))
(.force true [3, 3, 4, 5, 6, 9, 11]
(.force true [3, 4, 4, 5, 6, 9, 11]
(.force false [1, 1, 2, 7, 8, 10, 41]
(.force false [1, 1, 2, 7, 8, 41, 42]
(.leaf true [3, 4, 5, 5, 6, 9, 70]))))))
(.force true [3, 3, 4, 5, 6, 9, 10]
(.force true [3, 4, 4, 5, 6, 9, 10]
(.force true [3, 4, 5, 5, 6, 9, 10]
(.force false [1, 1, 2, 7, 8, 40, 41]
(.force false [1, 2, 2, 8, 40, 41, 42]
(.leaf true [3, 4, 5, 6, 9, 9, 100]))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 2, 7, 9, 10, 11]
(.force false [1, 2, 2, 7, 9, 10, 11]
(.force true [3, 3, 4, 5, 6, 8, 41]
(.force true [3, 4, 5, 5, 6, 41, 42]
(.leaf false [1, 2, 7, 7, 9, 10, 70])))))
(.force true [3, 3, 4, 5, 6, 8, 11]
(.force true [3, 4, 4, 5, 6, 8, 11]
(.force false [1, 1, 2, 7, 9, 10, 40]
(.force false [1, 1, 2, 7, 9, 40, 41]
(.leaf true [3, 4, 5, 5, 6, 8, 70]))))))
(.force true [3, 3, 4, 5, 6, 8, 10]
(.force true [3, 4, 4, 5, 6, 8, 10]
(.force true [3, 4, 5, 5, 6, 8, 10]
(.force false [1, 1, 2, 7, 9, 39, 40]
(.force false [1, 1, 2, 7, 39, 40, 41]
(.leaf true [3, 4, 5, 6, 6, 8, 99])))))))
(.force true [3, 3, 4, 5, 6, 8, 9]
(.force true [3, 4, 4, 5, 6, 8, 9]
(.force true [3, 4, 5, 5, 6, 8, 9]
(.force true [3, 4, 5, 6, 6, 8, 9]
(.force false [1, 1, 2, 7, 38, 39, 40]
(.force false [1, 1, 2, 38, 39, 40, 41]
(.leaf true [3, 4, 5, 6, 8, 8, 128])))))))))
(.fork 8
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 2, 8, 9, 10, 11]
(.force false [1, 2, 2, 8, 9, 10, 11]
(.force true [3, 3, 4, 5, 6, 7, 42]
(.force true [3, 4, 5, 5, 6, 42, 43]
(.leaf false [1, 2, 8, 8, 9, 10, 70])))))
(.force true [3, 3, 4, 5, 6, 7, 11]
(.force true [3, 4, 4, 5, 6, 7, 11]
(.force false [1, 1, 2, 8, 9, 10, 39]
(.force false [1, 1, 2, 8, 9, 39, 40]
(.leaf true [3, 4, 5, 5, 6, 7, 70]))))))
(.force true [3, 3, 4, 5, 6, 7, 10]
(.force true [3, 4, 4, 5, 6, 7, 10]
(.force true [3, 4, 5, 5, 6, 7, 10]
(.force false [1, 1, 2, 8, 9, 38, 39]
(.force false [1, 1, 2, 8, 38, 39, 40]
(.leaf true [3, 4, 5, 6, 6, 7, 98])))))))
(.force true [3, 3, 4, 5, 6, 7, 9]
(.force true [3, 4, 4, 5, 6, 7, 9]
(.force true [3, 4, 5, 5, 6, 7, 9]
(.force true [3, 4, 5, 6, 6, 7, 9]
(.force false [1, 1, 2, 8, 37, 38, 39]
(.force false [1, 1, 2, 37, 38, 39, 40]
(.leaf true [3, 4, 5, 6, 7, 7, 126]))))))))
(.force true [3, 3, 4, 5, 6, 7, 8]
(.force true [3, 4, 4, 5, 6, 7, 8]
(.force true [3, 4, 5, 5, 6, 7, 8]
(.force true [3, 4, 5, 6, 6, 7, 8]
(.force false [1, 1, 2, 36, 37, 38, 39]
(.force true [3, 3, 4, 5, 6, 7, 154]
(.fork 9
(.force false [1, 1, 2, 36, 37, 38, 9]
(.leaf true [3, 4, 5, 5, 6, 7, 124]))
(.force true [4, 4, 5, 6, 7, 8, 9]
(.force true [4, 5, 5, 6, 7, 8, 9]
(.force true [4, 5, 6, 6, 7, 8, 9]
(.force true [4, 5, 6, 7, 7, 8, 9]
(.leaf false [1, 1, 2, 43, 44, 45, 46]))))))))))))))))))
(.fork 3
(.fork 4
(.fork 5
(.fork 6
(.fork 7
(.force false [1, 1, 3, 4, 5, 6, 7]
(.force false [1, 3, 3, 4, 5, 6, 7]
(.force false [1, 3, 4, 4, 5, 6, 7]
(.force false [1, 3, 4, 5, 5, 6, 7]
(.force false [1, 3, 4, 5, 6, 6, 7]
(.force true [2, 2, 27, 29, 30, 31, 32]
(.force true [2, 27, 27, 29, 30, 31, 32]
(.leaf false [1, 3, 4, 5, 6, 6, 153]))))))))
(.fork 8
(.force false [1, 1, 3, 4, 5, 6, 8]
(.force false [1, 3, 3, 4, 5, 6, 8]
(.force false [1, 3, 4, 4, 5, 6, 8]
(.force false [1, 3, 4, 5, 5, 6, 8]
(.force true [2, 2, 7, 28, 30, 31, 32]
(.force true [2, 7, 28, 28, 30, 31, 32]
(.leaf false [1, 3, 4, 5, 5, 8, 132])))))))
(.fork 9
(.force false [1, 1, 3, 4, 5, 6, 9]
(.force false [1, 3, 3, 4, 5, 6, 9]
(.force false [1, 3, 4, 4, 5, 6, 9]
(.force false [1, 3, 4, 5, 5, 6, 9]
(.force true [2, 2, 7, 8, 29, 31, 32]
(.force true [2, 2, 7, 29, 31, 32, 33]
(.leaf false [1, 3, 4, 5, 6, 6, 111])))))))
(.fork 10
(.force false [1, 1, 3, 4, 5, 6, 10]
(.force false [1, 3, 3, 4, 5, 6, 10]
(.force false [1, 3, 4, 4, 5, 6, 10]
(.force true [2, 2, 7, 8, 9, 30, 32]
(.force true [2, 2, 7, 8, 30, 32, 33]
(.leaf false [1, 3, 4, 5, 5, 6, 90]))))))
(.fork 11
(.force false [1, 1, 3, 4, 5, 6, 11]
(.force false [1, 3, 3, 4, 5, 6, 11]
(.force true [2, 2, 7, 8, 9, 10, 31]
(.force true [2, 2, 7, 8, 9, 31, 33]
(.leaf false [1, 3, 4, 4, 5, 6, 69])))))
(.force true [2, 2, 7, 8, 9, 10, 11]
(.force true [2, 7, 7, 8, 9, 10, 11]
(.force false [1, 1, 3, 4, 5, 6, 49]
(.force false [1, 3, 4, 5, 5, 49, 54]
(.leaf true [7, 7, 8, 9, 10, 11, 69]))))))))))
(.fork 7
(.fork 8
(.force false [1, 1, 3, 4, 5, 7, 8]
(.force false [1, 3, 3, 4, 5, 7, 8]
(.force false [1, 3, 4, 4, 5, 7, 8]
(.force false [1, 3, 4, 5, 5, 7, 8]
(.force true [2, 2, 6, 29, 31, 32, 33]
(.force true [2, 6, 29, 29, 31, 32, 33]
(.leaf false [1, 3, 4, 5, 7, 7, 135])))))))
(.fork 9
(.force false [1, 1, 3, 4, 5, 7, 9]
(.force false [1, 3, 3, 4, 5, 7, 9]
(.force false [1, 3, 4, 4, 5, 7, 9]
(.force false [1, 3, 4, 5, 5, 7, 9]
(.force true [2, 2, 6, 8, 30, 32, 33]
(.force true [2, 2, 6, 30, 32, 33, 34]
(.leaf false [1, 3, 4, 4, 5, 9, 113])))))))
(.fork 10
(.force false [1, 1, 3, 4, 5, 7, 10]
(.force false [1, 3, 3, 4, 5, 7, 10]
(.force false [1, 3, 4, 4, 5, 7, 10]
(.force true [2, 2, 6, 8, 9, 31, 33]
(.force true [2, 2, 6, 8, 31, 33, 34]
(.leaf false [1, 3, 4, 5, 5, 7, 91]))))))
(.fork 11
(.force false [1, 1, 3, 4, 5, 7, 11]
(.force false [1, 3, 3, 4, 5, 7, 11]
(.force true [2, 2, 6, 8, 9, 10, 32]
(.force true [2, 2, 6, 8, 9, 32, 34]
(.leaf false [1, 3, 4, 4, 5, 7, 69])))))
(.force true [2, 2, 6, 8, 9, 10, 11]
(.force true [2, 6, 6, 8, 9, 10, 11]
(.force false [1, 1, 3, 4, 5, 7, 48]
(.force false [1, 1, 3, 4, 5, 48, 52]
(.leaf true [2, 6, 8, 9, 10, 10, 69])))))))))
(.fork 8
(.fork 9
(.force false [1, 1, 3, 4, 5, 8, 9]
(.force false [1, 3, 3, 4, 5, 8, 9]
(.force false [1, 3, 4, 4, 5, 8, 9]
(.force true [2, 2, 6, 7, 31, 33, 34]
(.force true [2, 6, 7, 31, 31, 33, 34]
(.leaf false [1, 3, 4, 5, 8, 8, 115]))))))
(.fork 10
(.force false [1, 1, 3, 4, 5, 8, 10]
(.force false [1, 3, 3, 4, 5, 8, 10]
(.force false [1, 3, 4, 4, 5, 8, 10]
(.force true [2, 2, 6, 7, 9, 32, 34]
(.force true [2, 2, 6, 7, 32, 34, 35]
(.leaf false [1, 3, 4, 5, 5, 8, 92]))))))
(.fork 11
(.force false [1, 1, 3, 4, 5, 8, 11]
(.force false [1, 3, 3, 4, 5, 8, 11]
(.force true [2, 2, 6, 7, 9, 10, 33]
(.force true [2, 2, 6, 7, 9, 33, 35]
(.leaf false [1, 3, 4, 4, 5, 8, 69])))))
(.force true [2, 2, 6, 7, 9, 10, 11]
(.force true [2, 6, 6, 7, 9, 10, 11]
(.force false [1, 1, 3, 4, 5, 8, 47]
(.force false [1, 1, 3, 4, 5, 47, 51]
(.leaf true [2, 6, 7, 9, 9, 10, 69]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 3, 4, 5, 9, 10]
(.force false [1, 3, 3, 4, 5, 9, 10]
(.force true [2, 2, 6, 7, 8, 33, 35]
(.force true [2, 6, 7, 8, 33, 33, 35]
(.leaf false [1, 3, 4, 5, 9, 9, 93])))))
(.fork 11
(.force false [1, 1, 3, 4, 5, 9, 11]
(.force false [1, 3, 3, 4, 5, 9, 11]
(.force true [2, 2, 6, 7, 8, 10, 34]
(.force true [2, 2, 6, 7, 8, 34, 36]
(.leaf false [1, 3, 4, 4, 5, 9, 69])))))
(.force true [2, 2, 6, 7, 8, 10, 11]
(.force true [2, 6, 6, 7, 8, 10, 11]
(.force false [1, 1, 3, 4, 5, 9, 46]
(.force false [1, 1, 3, 4, 5, 46, 50]
(.leaf true [2, 6, 7, 8, 8, 10, 69])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 3, 4, 5, 10, 11]
(.force false [1, 3, 3, 4, 5, 10, 11]
(.force true [2, 2, 6, 7, 8, 9, 35]
(.force true [2, 2, 6, 7, 8, 35, 37]
(.leaf false [1, 3, 4, 5, 5, 10, 69])))))
(.force true [2, 2, 6, 7, 8, 9, 11]
(.force true [2, 6, 6, 7, 8, 9, 11]
(.force false [1, 1, 3, 4, 5, 10, 45]
(.force false [1, 1, 3, 4, 5, 45, 49]
(.leaf true [2, 6, 7, 7, 8, 9, 69]))))))
(.force true [2, 2, 6, 7, 8, 9, 10]
(.force true [2, 6, 6, 7, 8, 9, 10]
(.force true [2, 6, 7, 7, 8, 9, 10]
(.force false [1, 1, 3, 4, 5, 44, 48]
(.force false [1, 3, 3, 4, 44, 48, 49]
(.leaf true [6, 6, 7, 8, 9, 10, 106])))))))))))
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 3, 4, 6, 7, 8]
(.force false [1, 3, 3, 4, 6, 7, 8]
(.force false [1, 3, 4, 4, 6, 7, 8]
(.force false [1, 3, 4, 6, 6, 7, 8]
(.force true [2, 2, 5, 30, 32, 33, 35]
(.force true [2, 5, 30, 30, 32, 33, 35]
(.leaf false [1, 3, 4, 6, 7, 7, 139])))))))
(.fork 9
(.force false [1, 1, 3, 4, 6, 7, 9]
(.force false [1, 3, 3, 4, 6, 7, 9]
(.force false [1, 3, 4, 4, 6, 7, 9]
(.force false [1, 3, 4, 6, 6, 7, 9]
(.force true [2, 2, 5, 8, 31, 33, 34]
(.force true [2, 2, 5, 31, 33, 34, 36]
(.leaf false [1, 3, 4, 6, 7, 7, 115])))))))
(.fork 10
(.force false [1, 1, 3, 4, 6, 7, 10]
(.force false [1, 3, 3, 4, 6, 7, 10]
(.force false [1, 3, 4, 4, 6, 7, 10]
(.force true [2, 2, 5, 8, 9, 32, 34]
(.force true [2, 2, 5, 9, 32, 34, 35]
(.leaf false [1, 3, 4, 6, 6, 7, 92]))))))
(.fork 11
(.force false [1, 1, 3, 4, 6, 7, 11]
(.force false [1, 3, 3, 4, 6, 7, 11]
(.force true [2, 2, 5, 8, 9, 10, 33]
(.force true [2, 2, 5, 8, 9, 33, 35]
(.leaf false [1, 3, 4, 4, 6, 7, 69])))))
(.force true [2, 2, 5, 8, 9, 10, 11]
(.force true [2, 5, 5, 8, 9, 10, 11]
(.force false [1, 1, 3, 4, 6, 7, 47]
(.force false [1, 1, 3, 4, 6, 47, 50]
(.leaf true [2, 5, 8, 9, 9, 10, 69])))))))))
(.fork 8
(.fork 9
(.force false [1, 1, 3, 4, 6, 8, 9]
(.force false [1, 3, 3, 4, 6, 8, 9]
(.force false [1, 3, 4, 4, 6, 8, 9]
(.force true [2, 2, 5, 7, 32, 34, 35]
(.force true [2, 5, 7, 32, 32, 34, 35]
(.leaf false [1, 3, 4, 6, 8, 8, 117]))))))
(.fork 10
(.force false [1, 1, 3, 4, 6, 8, 10]
(.force false [1, 3, 3, 4, 6, 8, 10]
(.force false [1, 3, 4, 4, 6, 8, 10]
(.force true [2, 2, 5, 7, 9, 33, 35]
(.force true [2, 5, 5, 7, 33, 35, 36]
(.leaf false [1, 3, 4, 6, 8, 8, 93]))))))
(.fork 11
(.force false [1, 1, 3, 4, 6, 8, 11]
(.force false [1, 3, 3, 4, 6, 8, 11]
(.force true [2, 2, 5, 7, 9, 10, 34]
(.force true [2, 2, 5, 7, 9, 34, 36]
(.leaf false [1, 3, 4, 4, 6, 8, 69])))))
(.force true [2, 2, 5, 7, 9, 10, 11]
(.force true [2, 5, 5, 7, 9, 10, 11]
(.force false [1, 1, 3, 4, 6, 8, 46]
(.force false [1, 3, 3, 4, 6, 46, 49]
(.leaf true [2, 5, 7, 9, 10, 10, 69]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 3, 4, 6, 9, 10]
(.force false [1, 3, 3, 4, 6, 9, 10]
(.force false [1, 3, 4, 4, 6, 9, 10]
(.force true [2, 2, 5, 7, 8, 34, 36]
(.force true [2, 2, 5, 7, 34, 36, 37]
(.leaf false [1, 3, 4, 6, 6, 9, 94]))))))
(.fork 11
(.force false [1, 1, 3, 4, 6, 9, 11]
(.force false [1, 3, 3, 4, 6, 9, 11]
(.force true [2, 2, 5, 7, 8, 10, 35]
(.force true [2, 2, 5, 7, 8, 35, 37]
(.leaf false [1, 3, 4, 4, 6, 9, 69])))))
(.force true [2, 2, 5, 7, 8, 10, 11]
(.force true [2, 5, 5, 7, 8, 10, 11]
(.force false [1, 1, 3, 4, 6, 9, 45]
(.force false [1, 1, 3, 4, 6, 45, 48]
(.leaf true [2, 5, 7, 7, 8, 10, 69])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 3, 4, 6, 10, 11]
(.force false [1, 3, 3, 4, 6, 10, 11]
(.force true [2, 2, 5, 7, 8, 9, 36]
(.force true [2, 2, 5, 7, 9, 36, 38]
(.leaf false [1, 3, 4, 6, 6, 10, 69])))))
(.force true [2, 2, 5, 7, 8, 9, 11]
(.force true [2, 5, 5, 7, 8, 9, 11]
(.force false [1, 1, 3, 4, 6, 10, 44]
(.force false [1, 3, 3, 4, 6, 44, 47]
(.leaf true [2, 5, 7, 8, 8, 9, 69]))))))
(.force true [2, 2, 5, 7, 8, 9, 10]
(.force true [2, 5, 5, 7, 8, 9, 10]
(.force true [2, 5, 7, 7, 8, 9, 10]
(.force false [1, 1, 3, 4, 6, 43, 46]
(.force false [1, 3, 4, 6, 43, 43, 48]
(.leaf true [5, 5, 7, 8, 9, 10, 104]))))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 3, 4, 7, 8, 9]
(.force false [1, 3, 3, 4, 7, 8, 9]
(.force false [1, 3, 4, 4, 7, 8, 9]
(.force true [2, 2, 5, 6, 33, 35, 36]
(.force true [2, 5, 6, 33, 33, 35, 36]
(.leaf false [1, 3, 4, 7, 8, 8, 119]))))))
(.fork 10
(.force false [1, 1, 3, 4, 7, 8, 10]
(.force false [1, 3, 3, 4, 7, 8, 10]
(.force false [1, 3, 4, 4, 7, 8, 10]
(.force true [2, 2, 5, 6, 9, 34, 36]
(.force true [2, 5, 5, 6, 34, 36, 37]
(.leaf false [1, 3, 4, 7, 8, 8, 94]))))))
(.fork 11
(.force false [1, 1, 3, 4, 7, 8, 11]
(.force false [1, 3, 3, 4, 7, 8, 11]
(.force true [2, 2, 5, 6, 9, 10, 35]
(.force true [2, 2, 5, 6, 9, 35, 37]
(.leaf false [1, 3, 4, 4, 7, 8, 69])))))
(.force true [2, 2, 5, 6, 9, 10, 11]
(.force true [2, 5, 5, 6, 9, 10, 11]
(.force false [1, 1, 3, 4, 7, 8, 45]
(.force false [1, 1, 3, 4, 8, 45, 48]
(.leaf true [2, 5, 6, 9, 9, 10, 69]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 3, 4, 7, 9, 10]
(.force false [1, 3, 3, 4, 7, 9, 10]
(.force true [2, 2, 5, 6, 8, 35, 37]
(.force true [2, 5, 6, 8, 35, 35, 37]
(.leaf false [1, 3, 4, 7, 9, 9, 95])))))
(.fork 11
(.force false [1, 1, 3, 4, 7, 9, 11]
(.force false [1, 3, 3, 4, 7, 9, 11]
(.force true [2, 2, 5, 6, 8, 10, 36]
(.force true [2, 2, 5, 6, 8, 36, 38]
(.leaf false [1, 3, 4, 4, 7, 9, 69])))))
(.force true [2, 2, 5, 6, 8, 10, 11]
(.force true [2, 5, 6, 6, 8, 10, 11]
(.force false [1, 1, 3, 4, 7, 9, 44]
(.force false [1, 1, 3, 4, 7, 44, 48]
(.leaf true [2, 5, 6, 8, 8, 10, 69])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 3, 4, 7, 10, 11]
(.force false [1, 3, 4, 4, 7, 10, 11]
(.force true [2, 2, 5, 6, 8, 9, 37]
(.force true [2, 2, 5, 6, 9, 37, 40]
(.leaf false [1, 3, 4, 7, 7, 10, 69])))))
(.force true [2, 2, 5, 6, 8, 9, 11]
(.force true [2, 5, 5, 6, 8, 9, 11]
(.force false [1, 1, 3, 4, 7, 10, 43]
(.force false [1, 1, 3, 4, 7, 43, 46]
(.leaf true [2, 5, 6, 6, 8, 9, 69]))))))
(.force true [2, 2, 5, 6, 8, 9, 10]
(.force true [2, 5, 5, 6, 8, 9, 10]
(.force true [2, 5, 6, 6, 8, 9, 10]
(.force false [1, 1, 3, 4, 7, 42, 45]
(.force false [1, 1, 3, 4, 42, 45, 46]
(.leaf true [2, 5, 6, 8, 9, 9, 103])))))))))
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 3, 4, 8, 9, 10]
(.force false [1, 3, 3, 4, 8, 9, 10]
(.force false [1, 3, 4, 4, 8, 9, 10]
(.force true [2, 2, 5, 6, 7, 36, 38]
(.force true [2, 2, 5, 7, 36, 38, 39]
(.leaf false [1, 3, 4, 8, 8, 9, 96]))))))
(.fork 11
(.force false [1, 1, 3, 4, 8, 9, 11]
(.force false [1, 3, 3, 4, 8, 9, 11]
(.force true [2, 2, 5, 6, 7, 10, 37]
(.force true [2, 2, 5, 6, 7, 37, 39]
(.leaf false [1, 3, 4, 4, 8, 9, 69])))))
(.force true [2, 2, 5, 6, 7, 10, 11]
(.force true [2, 5, 5, 6, 7, 10, 11]
(.force false [1, 1, 3, 4, 8, 9, 43]
(.force false [1, 1, 3, 4, 8, 43, 46]
(.leaf true [2, 5, 6, 7, 7, 10, 69])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 3, 4, 8, 10, 11]
(.force false [1, 3, 3, 4, 8, 10, 11]
(.force true [2, 2, 5, 6, 7, 9, 38]
(.force true [2, 5, 5, 6, 7, 38, 40]
(.leaf false [1, 3, 4, 8, 8, 10, 69])))))
(.force true [2, 2, 5, 6, 7, 9, 11]
(.force true [2, 5, 5, 6, 7, 9, 11]
(.force false [1, 1, 3, 4, 8, 10, 42]
(.force false [1, 1, 3, 4, 8, 42, 45]
(.leaf true [2, 5, 6, 6, 7, 9, 69]))))))
(.force true [2, 2, 5, 6, 7, 9, 10]
(.force true [2, 5, 5, 6, 7, 9, 10]
(.force true [2, 5, 6, 7, 7, 9, 10]
(.force false [1, 1, 3, 4, 8, 41, 44]
(.force false [1, 1, 3, 4, 41, 44, 46]
(.leaf true [2, 5, 6, 7, 9, 9, 102]))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 3, 4, 9, 10, 11]
(.force false [1, 3, 3, 4, 9, 10, 11]
(.force true [2, 2, 5, 6, 7, 8, 39]
(.force true [2, 5, 5, 6, 7, 39, 41]
(.leaf false [1, 3, 4, 9, 9, 10, 69])))))
(.force true [2, 2, 5, 6, 7, 8, 11]
(.force true [2, 5, 5, 6, 7, 8, 11]
(.force false [1, 1, 3, 4, 9, 10, 41]
(.force false [1, 1, 3, 4, 9, 41, 44]
(.leaf true [2, 5, 6, 6, 7, 8, 69]))))))
(.force true [2, 2, 5, 6, 7, 8, 10]
(.force true [2, 5, 5, 6, 7, 8, 10]
(.force true [2, 5, 6, 6, 7, 8, 10]
(.force false [1, 1, 3, 4, 9, 40, 43]
(.force false [1, 1, 3, 4, 40, 43, 44]
(.leaf true [2, 5, 6, 7, 7, 8, 101])))))))
(.force true [2, 2, 5, 6, 7, 8, 9]
(.force true [2, 5, 5, 6, 7, 8, 9]
(.force true [2, 5, 6, 6, 7, 8, 9]
(.force true [2, 5, 6, 7, 7, 8, 9]
(.force false [1, 1, 3, 4, 39, 42, 43]
(.force false [1, 3, 4, 39, 39, 43, 44]
(.leaf true [5, 5, 6, 7, 8, 9, 133]))))))))))))
(.fork 5
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 3, 5, 6, 7, 8]
(.force false [1, 3, 3, 5, 6, 7, 8]
(.force false [1, 3, 5, 5, 6, 7, 8]
(.force false [1, 3, 5, 6, 6, 7, 8]
(.force true [2, 2, 4, 31, 33, 35, 36]
(.force true [2, 4, 31, 31, 33, 35, 36]
(.leaf false [1, 3, 5, 6, 7, 7, 143])))))))
(.fork 9
(.force false [1, 1, 3, 5, 6, 7, 9]
(.force false [1, 3, 3, 5, 6, 7, 9]
(.force false [1, 3, 5, 5, 6, 7, 9]
(.force false [1, 3, 5, 6, 6, 7, 9]
(.force true [2, 2, 4, 8, 32, 34, 36]
(.force true [2, 2, 4, 32, 34, 36, 37]
(.leaf false [1, 3, 5, 6, 7, 7, 118])))))))
(.fork 10
(.force false [1, 1, 3, 5, 6, 7, 10]
(.force false [1, 3, 3, 5, 6, 7, 10]
(.force false [1, 3, 5, 5, 6, 7, 10]
(.force true [2, 2, 4, 8, 9, 33, 35]
(.force true [2, 2, 4, 8, 33, 35, 37]
(.leaf false [1, 3, 5, 6, 6, 7, 93]))))))
(.fork 11
(.force false [1, 1, 3, 5, 6, 7, 11]
(.force false [1, 3, 3, 5, 6, 7, 11]
(.force true [2, 2, 4, 8, 9, 10, 34]
(.force true [2, 2, 4, 8, 10, 34, 36]
(.leaf false [1, 3, 5, 5, 6, 7, 69])))))
(.force true [2, 2, 4, 8, 9, 10, 11]
(.force true [2, 4, 4, 8, 9, 10, 11]
(.force false [1, 1, 3, 5, 6, 7, 46]
(.force false [1, 1, 3, 5, 6, 46, 48]
(.leaf true [2, 4, 8, 8, 9, 10, 69])))))))))
(.fork 8
(.fork 9
(.force false [1, 1, 3, 5, 6, 8, 9]
(.force false [1, 3, 3, 5, 6, 8, 9]
(.force false [1, 3, 5, 5, 6, 8, 9]
(.force true [2, 2, 4, 7, 33, 35, 37]
(.force true [2, 4, 7, 33, 33, 35, 37]
(.leaf false [1, 3, 5, 6, 8, 8, 120]))))))
(.fork 10
(.force false [1, 1, 3, 5, 6, 8, 10]
(.force false [1, 3, 3, 5, 6, 8, 10]
(.force false [1, 3, 5, 5, 6, 8, 10]
(.force true [2, 2, 4, 7, 9, 34, 36]
(.force true [2, 2, 4, 7, 34, 36, 38]
(.leaf false [1, 3, 5, 6, 6, 8, 94]))))))
(.fork 11
(.force false [1, 1, 3, 5, 6, 8, 11]
(.force false [1, 3, 3, 5, 6, 8, 11]
(.force true [2, 2, 4, 7, 9, 10, 35]
(.force true [2, 2, 4, 7, 10, 35, 37]
(.leaf false [1, 3, 5, 5, 6, 8, 69])))))
(.force true [2, 2, 4, 7, 9, 10, 11]
(.force true [2, 4, 4, 7, 9, 10, 11]
(.force false [1, 1, 3, 5, 6, 8, 45]
(.force false [1, 1, 3, 5, 6, 45, 47]
(.leaf true [2, 4, 7, 7, 9, 10, 69]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 3, 5, 6, 9, 10]
(.force false [1, 3, 3, 5, 6, 9, 10]
(.force true [2, 2, 4, 7, 8, 35, 37]
(.force true [2, 4, 7, 8, 35, 35, 37]
(.leaf false [1, 3, 5, 6, 9, 9, 95])))))
(.fork 11
(.force false [1, 1, 3, 5, 6, 9, 11]
(.force false [1, 3, 3, 5, 6, 9, 11]
(.force true [2, 2, 4, 7, 8, 10, 36]
(.force true [2, 4, 4, 7, 8, 36, 38]
(.leaf false [1, 3, 5, 6, 6, 9, 69])))))
(.force true [2, 2, 4, 7, 8, 10, 11]
(.force true [2, 4, 4, 7, 8, 10, 11]
(.force false [1, 1, 3, 5, 6, 9, 44]
(.force false [1, 3, 3, 5, 6, 44, 46]
(.leaf true [2, 4, 7, 8, 8, 10, 69])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 3, 5, 6, 10, 11]
(.force false [1, 3, 3, 5, 6, 10, 11]
(.force true [2, 2, 4, 7, 8, 9, 37]
(.force true [2, 2, 4, 7, 8, 37, 39]
(.leaf false [1, 3, 5, 5, 6, 10, 69])))))
(.force true [2, 2, 4, 7, 8, 9, 11]
(.force true [2, 4, 4, 7, 8, 9, 11]
(.force false [1, 1, 3, 5, 6, 10, 43]
(.force false [1, 3, 3, 5, 6, 43, 45]
(.leaf true [2, 4, 7, 7, 8, 9, 69]))))))
(.force true [2, 2, 4, 7, 8, 9, 10]
(.force true [2, 4, 4, 7, 8, 9, 10]
(.force true [2, 4, 7, 7, 8, 9, 10]
(.force false [1, 1, 3, 5, 6, 42, 44]
(.force false [1, 1, 3, 6, 42, 44, 47]
(.leaf true [4, 4, 7, 8, 9, 10, 102]))))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 3, 5, 7, 8, 9]
(.force false [1, 3, 3, 5, 7, 8, 9]
(.force false [1, 3, 5, 5, 7, 8, 9]
(.force true [2, 2, 4, 6, 34, 36, 38]
(.force true [2, 4, 6, 34, 34, 36, 38]
(.leaf false [1, 3, 5, 7, 8, 8, 122]))))))
(.fork 10
(.force false [1, 1, 3, 5, 7, 8, 10]
(.force false [1, 3, 3, 5, 7, 8, 10]
(.force false [1, 3, 5, 5, 7, 8, 10]
(.force true [2, 2, 4, 6, 9, 35, 37]
(.force true [2, 4, 4, 6, 35, 37, 39]
(.leaf false [1, 3, 5, 7, 8, 8, 95]))))))
(.fork 11
(.force false [1, 1, 3, 5, 7, 8, 11]
(.force false [1, 3, 3, 5, 7, 8, 11]
(.force true [2, 2, 4, 6, 9, 10, 36]
(.force true [2, 2, 4, 6, 10, 36, 38]
(.leaf false [1, 3, 5, 5, 7, 8, 69])))))
(.force true [2, 2, 4, 6, 9, 10, 11]
(.force true [2, 4, 4, 6, 9, 10, 11]
(.force false [1, 1, 3, 5, 7, 8, 44]
(.force false [1, 3, 3, 5, 7, 44, 46]
(.leaf true [2, 4, 6, 9, 9, 10, 69]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 3, 5, 7, 9, 10]
(.force false [1, 3, 3, 5, 7, 9, 10]
(.force false [1, 3, 5, 5, 7, 9, 10]
(.force true [2, 2, 4, 6, 8, 36, 38]
(.force true [2, 2, 4, 6, 36, 38, 40]
(.leaf false [1, 3, 5, 7, 7, 9, 96]))))))
(.fork 11
(.force false [1, 1, 3, 5, 7, 9, 11]
(.force false [1, 3, 5, 5, 7, 9, 11]
(.force false [1, 3, 5, 7, 7, 9, 11]
(.force false [1, 3, 5, 7, 9, 9, 11]
(.force true [2, 2, 4, 6, 8, 10, 37]
(.force true [6, 8, 10, 10, 41, 43, 45]
(.leaf false [1, 3, 5, 7, 9, 69, 69])))))))
(.force true [2, 2, 4, 6, 8, 10, 11]
(.force true [2, 4, 4, 6, 8, 10, 11]
(.force false [1, 1, 3, 5, 7, 9, 43]
(.force false [1, 1, 3, 5, 7, 43, 45]
(.leaf true [2, 4, 6, 6, 8, 10, 69])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 3, 5, 7, 10, 11]
(.force false [1, 3, 3, 5, 7, 10, 11]
(.force true [2, 2, 4, 6, 8, 9, 38]
(.force true [2, 2, 4, 6, 8, 38, 40]
(.leaf false [1, 3, 5, 5, 7, 10, 69])))))
(.force true [2, 2, 4, 6, 8, 9, 11]
(.force true [2, 4, 4, 6, 8, 9, 11]
(.force false [1, 1, 3, 5, 7, 10, 42]
(.force false [1, 1, 3, 5, 10, 42, 44]
(.leaf true [2, 4, 6, 8, 8, 9, 69]))))))
(.force true [2, 2, 4, 6, 8, 9, 10]
(.force true [2, 4, 4, 6, 8, 9, 10]
(.force true [2, 4, 6, 6, 8, 9, 10]
(.force false [1, 1, 3, 5, 7, 41, 43]
(.force false [1, 1, 3, 5, 41, 43, 45]
(.leaf true [2, 4, 6, 8, 9, 9, 101])))))))))
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 3, 5, 8, 9, 10]
(.force false [1, 3, 3, 5, 8, 9, 10]
(.force false [1, 3, 5, 5, 8, 9, 10]
(.force true [2, 2, 4, 6, 7, 37, 39]
(.force true [2, 2, 4, 6, 37, 39, 41]
(.leaf false [1, 3, 5, 8, 8, 9, 97]))))))
(.fork 11
(.force false [1, 1, 3, 5, 8, 9, 11]
(.force false [1, 3, 3, 5, 8, 9, 11]
(.force true [2, 2, 4, 6, 7, 10, 38]
(.force true [2, 4, 6, 6, 7, 38, 40]
(.leaf false [1, 3, 5, 8, 8, 9, 69])))))
(.force true [2, 2, 4, 6, 7, 10, 11]
(.force true [2, 4, 4, 6, 7, 10, 11]
(.force false [1, 1, 3, 5, 8, 9, 42]
(.force false [1, 1, 3, 5, 8, 42, 44]
(.leaf true [2, 4, 6, 6, 7, 10, 69])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 3, 5, 8, 10, 11]
(.force false [1, 3, 3, 5, 8, 10, 11]
(.force true [2, 2, 4, 6, 7, 9, 39]
(.force true [2, 2, 4, 6, 7, 39, 41]
(.leaf false [1, 3, 5, 5, 8, 10, 69])))))
(.force true [2, 2, 4, 6, 7, 9, 11]
(.force true [2, 4, 4, 6, 7, 9, 11]
(.force false [1, 1, 3, 5, 8, 10, 41]
(.force false [1, 3, 3, 5, 8, 41, 43]
(.leaf true [2, 4, 6, 7, 7, 9, 69]))))))
(.force true [2, 2, 4, 6, 7, 9, 10]
(.force true [2, 4, 4, 6, 7, 9, 10]
(.force true [2, 4, 6, 7, 7, 9, 10]
(.force false [1, 1, 3, 5, 8, 40, 42]
(.force false [1, 1, 3, 5, 40, 42, 45]
(.leaf true [2, 4, 6, 7, 9, 9, 100]))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 3, 5, 9, 10, 11]
(.force false [1, 3, 3, 5, 9, 10, 11]
(.force true [2, 2, 4, 6, 7, 8, 40]
(.force true [2, 4, 4, 6, 8, 40, 42]
(.leaf false [1, 3, 5, 9, 9, 10, 69])))))
(.force true [2, 2, 4, 6, 7, 8, 11]
(.force true [2, 4, 4, 6, 7, 8, 11]
(.force false [1, 1, 3, 5, 9, 10, 40]
(.force false [1, 1, 3, 5, 10, 40, 42]
(.leaf true [2, 4, 6, 6, 7, 8, 69]))))))
(.force true [2, 2, 4, 6, 7, 8, 10]
(.force true [2, 4, 4, 6, 7, 8, 10]
(.force true [2, 4, 6, 6, 7, 8, 10]
(.force false [1, 1, 3, 5, 9, 39, 41]
(.force false [1, 1, 3, 5, 39, 41, 43]
(.leaf true [2, 4, 6, 7, 7, 8, 99])))))))
(.force true [2, 2, 4, 6, 7, 8, 9]
(.force true [2, 4, 4, 6, 7, 8, 9]
(.force true [2, 4, 6, 6, 7, 8, 9]
(.force true [2, 4, 6, 7, 7, 8, 9]
(.force false [1, 1, 3, 5, 38, 40, 42]
(.force false [1, 3, 5, 38, 38, 40, 43]
(.leaf true [4, 4, 6, 7, 8, 9, 130])))))))))))
(.fork 6
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 3, 6, 7, 8, 9]
(.force false [1, 3, 3, 6, 7, 8, 9]
(.force false [1, 3, 6, 6, 7, 8, 9]
(.force true [2, 2, 4, 5, 35, 37, 40]
(.force true [2, 4, 5, 35, 35, 37, 40]
(.leaf false [1, 3, 6, 7, 8, 8, 125]))))))
(.fork 10
(.force false [1, 1, 3, 6, 7, 8, 10]
(.force false [1, 3, 3, 6, 7, 8, 10]
(.force false [1, 3, 6, 6, 7, 8, 10]
(.force true [2, 2, 4, 5, 9, 36, 38]
(.force true [2, 2, 4, 5, 36, 38, 41]
(.leaf false [1, 3, 6, 7, 7, 8, 96]))))))
(.fork 11
(.force false [1, 1, 3, 6, 7, 8, 11]
(.force false [1, 3, 3, 6, 7, 8, 11]
(.force true [2, 2, 4, 5, 9, 10, 37]
(.force true [2, 4, 4, 5, 9, 37, 39]
(.leaf false [1, 3, 6, 6, 7, 8, 69])))))
(.force true [2, 2, 4, 5, 9, 10, 11]
(.force true [2, 4, 4, 5, 9, 10, 11]
(.force false [1, 1, 3, 6, 7, 8, 43]
(.force false [1, 3, 3, 6, 7, 43, 45]
(.leaf true [2, 4, 5, 9, 9, 10, 69]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 3, 6, 7, 9, 10]
(.force false [1, 3, 3, 6, 7, 9, 10]
(.force true [2, 2, 4, 5, 8, 37, 39]
(.force true [2, 4, 5, 8, 37, 37, 39]
(.leaf false [1, 3, 6, 7, 9, 9, 97])))))
(.fork 11
(.force false [1, 1, 3, 6, 7, 9, 11]
(.force false [1, 3, 3, 6, 7, 9, 11]
(.force true [2, 2, 4, 5, 8, 10, 38]
(.force true [2, 4, 4, 5, 8, 38, 40]
(.leaf false [1, 3, 6, 6, 7, 9, 69])))))
(.force true [2, 2, 4, 5, 8, 10, 11]
(.force true [2, 4, 4, 5, 8, 10, 11]
(.force false [1, 1, 3, 6, 7, 9, 42]
(.force false [1, 3, 3, 6, 7, 42, 44]
(.leaf true [2, 4, 5, 8, 8, 10, 69])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 3, 6, 7, 10, 11]
(.force false [1, 3, 3, 6, 7, 10, 11]
(.force true [2, 2, 4, 5, 8, 9, 39]
(.force true [2, 2, 4, 5, 9, 39, 41]
(.leaf false [1, 3, 6, 6, 7, 10, 69])))))
(.force true [2, 2, 4, 5, 8, 9, 11]
(.force true [2, 4, 4, 5, 8, 9, 11]
(.force false [1, 1, 3, 6, 7, 10, 41]
(.force false [1, 1, 3, 6, 7, 41, 43]
(.leaf true [2, 4, 5, 5, 8, 9, 69]))))))
(.force true [2, 2, 4, 5, 8, 9, 10]
(.force true [2, 4, 4, 5, 8, 9, 10]
(.force true [2, 4, 5, 5, 8, 9, 10]
(.force false [1, 1, 3, 6, 7, 40, 42]
(.force false [1, 1, 3, 6, 40, 42, 43]
(.leaf true [2, 4, 5, 8, 8, 9, 100])))))))))
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 3, 6, 8, 9, 10]
(.force false [1, 3, 3, 6, 8, 9, 10]
(.force true [2, 2, 4, 5, 7, 38, 40]
(.force true [2, 4, 5, 7, 38, 38, 40]
(.leaf false [1, 3, 6, 8, 9, 9, 98])))))
(.fork 11
(.force false [1, 1, 3, 6, 8, 9, 11]
(.force false [1, 3, 3, 6, 8, 9, 11]
(.force true [2, 2, 4, 5, 7, 10, 39]
(.force true [2, 4, 4, 5, 7, 39, 41]
(.leaf false [1, 3, 6, 6, 8, 9, 69])))))
(.force true [2, 2, 4, 5, 7, 10, 11]
(.force true [2, 4, 4, 5, 7, 10, 11]
(.force false [1, 1, 3, 6, 8, 9, 41]
(.force false [1, 1, 3, 6, 9, 41, 43]
(.leaf true [2, 4, 5, 7, 7, 10, 69])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 3, 6, 8, 10, 11]
(.force false [1, 3, 3, 6, 8, 10, 11]
(.force true [2, 2, 4, 5, 7, 9, 40]
(.force true [2, 4, 5, 5, 7, 40, 42]
(.leaf false [1, 3, 6, 8, 8, 10, 69])))))
(.force true [2, 2, 4, 5, 7, 9, 11]
(.force true [2, 4, 4, 5, 7, 9, 11]
(.force false [1, 1, 3, 6, 8, 10, 40]
(.force false [1, 1, 3, 6, 8, 40, 42]
(.leaf true [2, 4, 5, 5, 7, 9, 69]))))))
(.force true [2, 2, 4, 5, 7, 9, 10]
(.force true [2, 4, 4, 5, 7, 9, 10]
(.force true [2, 4, 5, 5, 7, 9, 10]
(.force false [1, 1, 3, 6, 8, 39, 41]
(.force false [1, 1, 3, 6, 39, 41, 42]
(.leaf true [2, 4, 5, 7, 7, 9, 99]))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 3, 6, 9, 10, 11]
(.force false [1, 3, 3, 6, 9, 10, 11]
(.force true [2, 2, 4, 5, 7, 8, 41]
(.force true [2, 2, 4, 5, 7, 41, 43]
(.leaf false [1, 3, 6, 6, 9, 10, 69])))))
(.force true [2, 2, 4, 5, 7, 8, 11]
(.force true [2, 4, 4, 5, 7, 8, 11]
(.force false [1, 1, 3, 6, 9, 10, 39]
(.force false [1, 1, 3, 6, 9, 39, 41]
(.leaf true [2, 4, 5, 5, 7, 8, 69]))))))
(.force true [2, 2, 4, 5, 7, 8, 10]
(.force true [2, 4, 4, 5, 7, 8, 10]
(.force true [2, 4, 5, 5, 7, 8, 10]
(.force false [1, 1, 3, 6, 9, 38, 40]
(.force false [1, 3, 3, 6, 38, 40, 41]
(.leaf true [2, 4, 5, 7, 8, 8, 98])))))))
(.force true [2, 2, 4, 5, 7, 8, 9]
(.force true [2, 4, 4, 5, 7, 8, 9]
(.force true [2, 4, 5, 5, 7, 8, 9]
(.force true [2, 4, 5, 7, 8, 8, 9]
(.force false [1, 1, 3, 6, 37, 39, 40]
(.force false [1, 1, 3, 37, 39, 40, 43]
(.leaf true [4, 4, 5, 7, 8, 9, 127]))))))))))
(.fork 7
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 3, 7, 8, 9, 10]
(.force false [1, 3, 3, 7, 8, 9, 10]
(.force true [2, 2, 4, 5, 6, 39, 41]
(.force true [2, 4, 5, 6, 39, 39, 41]
(.leaf false [1, 3, 7, 8, 9, 9, 99])))))
(.fork 11
(.force false [1, 1, 3, 7, 8, 9, 11]
(.force false [1, 3, 3, 7, 8, 9, 11]
(.force true [2, 2, 4, 5, 6, 10, 40]
(.force true [2, 4, 5, 5, 6, 40, 42]
(.leaf false [1, 3, 7, 7, 8, 9, 69])))))
(.force true [2, 2, 4, 5, 6, 10, 11]
(.force true [2, 4, 4, 5, 6, 10, 11]
(.force false [1, 1, 3, 7, 8, 9, 40]
(.force false [1, 1, 3, 7, 8, 40, 42]
(.leaf true [2, 4, 5, 6, 6, 10, 69])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 3, 7, 8, 10, 11]
(.force false [1, 3, 3, 7, 8, 10, 11]
(.force true [2, 2, 4, 5, 6, 9, 41]
(.force true [2, 4, 4, 5, 6, 41, 43]
(.leaf false [1, 3, 7, 7, 8, 10, 69])))))
(.force true [2, 2, 4, 5, 6, 9, 11]
(.force true [2, 4, 4, 5, 6, 9, 11]
(.force false [1, 1, 3, 7, 8, 10, 39]
(.force false [1, 1, 3, 7, 8, 39, 41]
(.leaf true [2, 4, 5, 5, 6, 9, 69]))))))
(.force true [2, 2, 4, 5, 6, 9, 10]
(.force true [2, 4, 4, 5, 6, 9, 10]
(.force true [2, 4, 5, 5, 6, 9, 10]
(.force false [1, 1, 3, 7, 8, 38, 40]
(.force false [1, 3, 3, 7, 38, 40, 41]
(.leaf true [2, 4, 5, 6, 9, 9, 98]))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 3, 7, 9, 10, 11]
(.force false [1, 3, 3, 7, 9, 10, 11]
(.force true [2, 2, 4, 5, 6, 8, 42]
(.force true [2, 4, 5, 5, 6, 42, 44]
(.leaf false [1, 3, 7, 9, 9, 10, 69])))))
(.force true [2, 2, 4, 5, 6, 8, 11]
(.force true [2, 4, 4, 5, 6, 8, 11]
(.force false [1, 1, 3, 7, 9, 10, 38]
(.force false [1, 1, 3, 7, 9, 38, 40]
(.leaf true [2, 4, 5, 5, 6, 8, 69]))))))
(.force true [2, 2, 4, 5, 6, 8, 10]
(.force true [2, 4, 4, 5, 6, 8, 10]
(.force true [2, 4, 5, 5, 6, 8, 10]
(.force false [1, 1, 3, 7, 9, 37, 39]
(.force false [1, 1, 3, 7, 37, 39, 40]
(.leaf true [2, 4, 5, 6, 6, 8, 97])))))))
(.force true [2, 2, 4, 5, 6, 8, 9]
(.force true [2, 4, 4, 5, 6, 8, 9]
(.force true [2, 4, 5, 5, 6, 8, 9]
(.force true [2, 4, 5, 6, 6, 8, 9]
(.force false [1, 1, 3, 7, 36, 38, 39]
(.force false [1, 1, 3, 36, 38, 39, 40]
(.leaf true [2, 4, 5, 6, 8, 8, 125])))))))))
(.fork 8
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 3, 8, 9, 10, 11]
(.force false [1, 3, 3, 8, 9, 10, 11]
(.force true [2, 2, 4, 5, 6, 7, 43]
(.force true [2, 2, 4, 5, 7, 43, 45]
(.leaf false [1, 3, 8, 8, 9, 10, 69])))))
(.force true [2, 2, 4, 5, 6, 7, 11]
(.force true [2, 4, 4, 5, 6, 7, 11]
(.force false [1, 1, 3, 8, 9, 10, 37]
(.force false [1, 1, 3, 8, 9, 37, 39]
(.leaf true [2, 4, 5, 5, 6, 7, 69]))))))
(.force true [2, 2, 4, 5, 6, 7, 10]
(.force true [2, 4, 4, 5, 6, 7, 10]
(.force true [2, 4, 5, 5, 6, 7, 10]
(.force false [1, 1, 3, 8, 9, 36, 38]
(.force false [1, 1, 3, 8, 36, 38, 39]
(.leaf true [2, 4, 5, 6, 6, 7, 96])))))))
(.force true [2, 2, 4, 5, 6, 7, 9]
(.force true [2, 4, 4, 5, 6, 7, 9]
(.force true [2, 4, 5, 5, 6, 7, 9]
(.force true [2, 4, 5, 6, 6, 7, 9]
(.force false [1, 1, 3, 8, 35, 37, 38]
(.force false [1, 1, 3, 35, 37, 38, 39]
(.leaf true [2, 4, 5, 6, 7, 7, 123]))))))))
(.force true [2, 2, 4, 5, 6, 7, 8]
(.force true [2, 4, 4, 5, 6, 7, 8]
(.force true [2, 4, 5, 5, 6, 7, 8]
(.force true [2, 4, 5, 6, 6, 7, 8]
(.force true [2, 4, 5, 6, 7, 7, 8]
(.force false [1, 1, 3, 34, 36, 37, 38]
(.force false [1, 3, 34, 34, 36, 37, 39]
(.leaf true [4, 4, 5, 6, 7, 8, 150])))))))))))))
(.fork 4
(.fork 5
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 4, 5, 6, 7, 8]
(.force false [1, 4, 4, 5, 6, 7, 8]
(.force false [1, 4, 5, 5, 6, 7, 8]
(.force false [1, 4, 5, 6, 6, 7, 8]
(.force true [2, 2, 3, 32, 35, 36, 37]
(.force true [2, 3, 32, 32, 35, 36, 37]
(.leaf false [1, 4, 5, 6, 7, 7, 147])))))))
(.fork 9
(.force false [1, 1, 4, 5, 6, 7, 9]
(.force false [1, 4, 4, 5, 6, 7, 9]
(.force false [1, 4, 5, 5, 6, 7, 9]
(.force false [1, 4, 5, 6, 6, 7, 9]
(.force true [2, 2, 3, 8, 33, 36, 37]
(.force true [2, 2, 3, 33, 36, 37, 38]
(.leaf false [1, 4, 5, 6, 7, 7, 121])))))))
(.fork 10
(.force false [1, 1, 4, 5, 6, 7, 10]
(.force false [1, 4, 4, 5, 6, 7, 10]
(.force false [1, 4, 5, 5, 6, 7, 10]
(.force true [2, 2, 3, 8, 9, 34, 37]
(.force true [2, 2, 3, 8, 34, 37, 38]
(.leaf false [1, 4, 5, 6, 6, 7, 95]))))))
(.fork 11
(.force false [1, 1, 4, 5, 6, 7, 11]
(.force false [1, 4, 4, 5, 6, 7, 11]
(.force true [2, 2, 3, 8, 9, 10, 35]
(.force true [2, 2, 3, 8, 9, 35, 38]
(.leaf false [1, 4, 5, 5, 6, 7, 69])))))
(.force true [2, 2, 3, 8, 9, 10, 11]
(.force true [2, 3, 3, 8, 9, 10, 11]
(.force false [1, 1, 4, 5, 6, 7, 45]
(.force false [1, 1, 4, 5, 7, 45, 46]
(.leaf true [2, 3, 8, 8, 9, 10, 69])))))))))
(.fork 8
(.fork 9
(.force false [1, 1, 4, 5, 6, 8, 9]
(.force false [1, 4, 4, 5, 6, 8, 9]
(.force false [1, 4, 5, 5, 6, 8, 9]
(.force true [2, 2, 3, 7, 34, 37, 38]
(.force true [2, 3, 7, 34, 34, 37, 38]
(.leaf false [1, 4, 5, 6, 8, 8, 123]))))))
(.fork 10
(.force false [1, 1, 4, 5, 6, 8, 10]
(.force false [1, 4, 4, 5, 6, 8, 10]
(.force false [1, 4, 5, 5, 6, 8, 10]
(.force true [2, 2, 3, 7, 9, 35, 38]
(.force true [2, 2, 3, 7, 35, 38, 39]
(.leaf false [1, 4, 5, 6, 6, 8, 96]))))))
(.fork 11
(.force false [1, 1, 4, 5, 6, 8, 11]
(.force false [1, 4, 4, 5, 6, 8, 11]
(.force true [2, 2, 3, 7, 9, 10, 36]
(.force true [2, 2, 3, 7, 9, 36, 39]
(.leaf false [1, 4, 5, 5, 6, 8, 69])))))
(.force true [2, 2, 3, 7, 9, 10, 11]
(.force true [2, 3, 3, 7, 9, 10, 11]
(.force false [1, 1, 4, 5, 6, 8, 44]
(.force false [1, 4, 4, 5, 6, 44, 45]
(.leaf true [2, 3, 7, 9, 9, 10, 69]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 4, 5, 6, 9, 10]
(.force false [1, 4, 4, 5, 6, 9, 10]
(.force true [2, 2, 3, 7, 8, 36, 39]
(.force true [2, 3, 7, 8, 36, 36, 39]
(.leaf false [1, 4, 5, 6, 9, 9, 97])))))
(.fork 11
(.force false [1, 1, 4, 5, 6, 9, 11]
(.force false [1, 4, 4, 5, 6, 9, 11]
(.force true [2, 2, 3, 7, 8, 10, 37]
(.force true [2, 2, 3, 7, 8, 37, 40]
(.leaf false [1, 4, 5, 5, 6, 9, 69])))))
(.force true [2, 2, 3, 7, 8, 10, 11]
(.force true [2, 3, 3, 7, 8, 10, 11]
(.force false [1, 1, 4, 5, 6, 9, 43]
(.force false [1, 4, 4, 5, 6, 43, 44]
(.leaf true [2, 3, 7, 8, 8, 10, 69])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 4, 5, 6, 10, 11]
(.force false [1, 4, 4, 5, 6, 10, 11]
(.force true [2, 2, 3, 7, 8, 9, 38]
(.force true [2, 2, 3, 7, 8, 38, 41]
(.leaf false [1, 4, 5, 6, 6, 10, 69])))))
(.force true [2, 2, 3, 7, 8, 9, 11]
(.force true [2, 3, 3, 7, 8, 9, 11]
(.force false [1, 1, 4, 5, 6, 10, 42]
(.force false [1, 4, 4, 5, 6, 42, 43]
(.leaf true [2, 3, 7, 7, 8, 9, 69]))))))
(.force true [2, 2, 3, 7, 8, 9, 10]
(.force true [2, 3, 3, 7, 8, 9, 10]
(.force false [1, 1, 4, 5, 6, 41, 42]
(.force false [1, 4, 5, 6, 41, 41, 42]
(.leaf true [3, 3, 7, 8, 9, 10, 100])))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 4, 5, 7, 8, 9]
(.force false [1, 4, 4, 5, 7, 8, 9]
(.force false [1, 4, 5, 5, 7, 8, 9]
(.force true [2, 2, 3, 6, 35, 38, 39]
(.force true [2, 3, 6, 35, 35, 38, 39]
(.leaf false [1, 4, 5, 7, 8, 8, 125]))))))
(.fork 10
(.force false [1, 1, 4, 5, 7, 8, 10]
(.force false [1, 4, 4, 5, 7, 8, 10]
(.force false [1, 4, 5, 5, 7, 8, 10]
(.force true [2, 2, 3, 6, 9, 36, 39]
(.force true [2, 3, 3, 6, 36, 39, 40]
(.leaf false [1, 4, 5, 7, 7, 8, 97]))))))
(.fork 11
(.force false [1, 1, 4, 5, 7, 8, 11]
(.force false [1, 4, 4, 5, 7, 8, 11]
(.force true [2, 2, 3, 6, 9, 10, 37]
(.force true [2, 2, 3, 6, 9, 37, 40]
(.leaf false [1, 4, 5, 5, 7, 8, 69])))))
(.force true [2, 2, 3, 6, 9, 10, 11]
(.force true [2, 3, 3, 6, 9, 10, 11]
(.force false [1, 1, 4, 5, 7, 8, 43]
(.force false [1, 1, 4, 5, 7, 43, 44]
(.leaf true [2, 3, 6, 6, 9, 10, 69]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 4, 5, 7, 9, 10]
(.force false [1, 4, 4, 5, 7, 9, 10]
(.force false [1, 4, 5, 5, 7, 9, 10]
(.force true [2, 2, 3, 6, 8, 37, 40]
(.force true [2, 2, 3, 6, 37, 40, 41]
(.leaf false [1, 4, 5, 7, 7, 9, 98]))))))
(.fork 11
(.force false [1, 1, 4, 5, 7, 9, 11]
(.force false [1, 4, 4, 5, 7, 9, 11]
(.force true [2, 2, 3, 6, 8, 10, 38]
(.force true [2, 2, 3, 6, 8, 38, 41]
(.leaf false [1, 4, 5, 5, 7, 9, 69])))))
(.force true [2, 2, 3, 6, 8, 10, 11]
(.force true [2, 3, 3, 6, 8, 10, 11]
(.force false [1, 1, 4, 5, 7, 9, 42]
(.force false [1, 4, 4, 5, 7, 42, 43]
(.leaf true [2, 3, 6, 8, 8, 10, 69])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 4, 5, 7, 10, 11]
(.force false [1, 4, 4, 5, 7, 10, 11]
(.force true [2, 2, 3, 6, 8, 9, 39]
(.force true [2, 3, 3, 6, 8, 39, 42]
(.leaf false [1, 4, 5, 7, 7, 10, 69])))))
(.force true [2, 2, 3, 6, 8, 9, 11]
(.force true [2, 3, 3, 6, 8, 9, 11]
(.force false [1, 1, 4, 5, 7, 10, 41]
(.force false [1, 4, 5, 5, 7, 41, 42]
(.leaf true [2, 3, 6, 8, 8, 9, 69]))))))
(.force true [2, 2, 3, 6, 8, 9, 10]
(.force true [2, 3, 3, 6, 8, 9, 10]
(.force true [2, 3, 6, 6, 8, 9, 10]
(.force false [1, 1, 4, 5, 7, 40, 41]
(.force false [1, 1, 4, 5, 40, 41, 44]
(.leaf true [2, 3, 6, 8, 9, 9, 99])))))))))
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 4, 5, 8, 9, 10]
(.force false [1, 4, 4, 5, 8, 9, 10]
(.force false [1, 4, 5, 5, 8, 9, 10]
(.force true [2, 2, 3, 6, 7, 38, 41]
(.force true [2, 2, 3, 6, 38, 41, 42]
(.leaf false [1, 4, 5, 8, 8, 9, 99]))))))
(.fork 11
(.force false [1, 1, 4, 5, 8, 9, 11]
(.force false [1, 4, 4, 5, 8, 9, 11]
(.force true [2, 2, 3, 6, 7, 10, 39]
(.force true [2, 2, 3, 6, 7, 39, 42]
(.leaf false [1, 4, 5, 5, 8, 9, 69])))))
(.force true [2, 2, 3, 6, 7, 10, 11]
(.force true [2, 3, 3, 6, 7, 10, 11]
(.force false [1, 1, 4, 5, 8, 9, 41]
(.force false [1, 1, 4, 5, 9, 41, 42]
(.leaf true [2, 3, 6, 6, 7, 10, 69])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 4, 5, 8, 10, 11]
(.force false [1, 4, 4, 5, 8, 10, 11]
(.force true [2, 2, 3, 6, 7, 9, 40]
(.force true [2, 2, 3, 6, 9, 40, 43]
(.leaf false [1, 4, 5, 8, 8, 10, 69])))))
(.force true [2, 2, 3, 6, 7, 9, 11]
(.force true [2, 3, 3, 6, 7, 9, 11]
(.force false [1, 1, 4, 5, 8, 10, 40]
(.force false [1, 1, 4, 5, 10, 40, 41]
(.leaf true [2, 3, 6, 6, 7, 9, 69]))))))
(.force true [2, 2, 3, 6, 7, 9, 10]
(.force true [2, 3, 3, 6, 7, 9, 10]
(.force true [2, 3, 6, 7, 7, 9, 10]
(.force false [1, 1, 4, 5, 8, 39, 40]
(.force false [1, 1, 4, 5, 39, 40, 44]
(.leaf true [2, 3, 6, 7, 9, 9, 98]))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 4, 5, 9, 10, 11]
(.force false [1, 4, 4, 5, 9, 10, 11]
(.force true [2, 2, 3, 6, 7, 8, 41]
(.force true [2, 3, 3, 6, 8, 41, 44]
(.leaf false [1, 4, 5, 9, 9, 10, 69])))))
(.force true [2, 2, 3, 6, 7, 8, 11]
(.force true [2, 3, 3, 6, 7, 8, 11]
(.force false [1, 1, 4, 5, 9, 10, 39]
(.force false [1, 4, 4, 5, 9, 39, 40]
(.leaf true [2, 3, 6, 7, 7, 8, 69]))))))
(.force true [2, 2, 3, 6, 7, 8, 10]
(.force true [2, 3, 3, 6, 7, 8, 10]
(.force true [2, 3, 6, 6, 7, 8, 10]
(.force false [1, 1, 4, 5, 9, 38, 39]
(.force false [1, 1, 4, 5, 38, 39, 42]
(.leaf true [2, 3, 6, 7, 7, 8, 97])))))))
(.force true [2, 2, 3, 6, 7, 8, 9]
(.force true [2, 3, 3, 6, 7, 8, 9]
(.force true [2, 3, 6, 6, 7, 8, 9]
(.force false [1, 1, 4, 5, 37, 38, 41]
(.force false [1, 4, 5, 37, 37, 38, 41]
(.leaf true [3, 3, 6, 7, 8, 9, 127]))))))))))
(.fork 6
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 4, 6, 7, 8, 9]
(.force false [1, 4, 4, 6, 7, 8, 9]
(.force false [1, 4, 6, 6, 7, 8, 9]
(.force true [2, 2, 3, 5, 36, 39, 41]
(.force true [2, 3, 5, 36, 36, 39, 41]
(.leaf false [1, 4, 6, 7, 8, 8, 128]))))))
(.fork 10
(.force false [1, 1, 4, 6, 7, 8, 10]
(.force false [1, 4, 4, 6, 7, 8, 10]
(.force false [1, 4, 6, 6, 7, 8, 10]
(.force true [2, 2, 3, 5, 9, 37, 40]
(.force true [2, 2, 3, 5, 37, 40, 42]
(.leaf false [1, 4, 6, 7, 7, 8, 98]))))))
(.fork 11
(.force false [1, 1, 4, 6, 7, 8, 11]
(.force false [1, 4, 4, 6, 7, 8, 11]
(.force true [2, 2, 3, 5, 9, 10, 38]
(.force true [2, 3, 3, 5, 9, 38, 41]
(.leaf false [1, 4, 6, 6, 7, 8, 69])))))
(.force true [2, 2, 3, 5, 9, 10, 11]
(.force true [2, 3, 3, 5, 9, 10, 11]
(.force false [1, 1, 4, 6, 7, 8, 42]
(.force false [1, 4, 4, 6, 7, 42, 43]
(.leaf true [2, 3, 5, 9, 9, 10, 69]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 4, 6, 7, 9, 10]
(.force false [1, 4, 4, 6, 7, 9, 10]
(.force true [2, 2, 3, 5, 8, 38, 41]
(.force true [2, 3, 5, 8, 38, 38, 41]
(.leaf false [1, 4, 6, 7, 9, 9, 99])))))
(.fork 11
(.force false [1, 1, 4, 6, 7, 9, 11]
(.force false [1, 4, 4, 6, 7, 9, 11]
(.force true [2, 2, 3, 5, 8, 10, 39]
(.force true [2, 3, 3, 5, 8, 39, 42]
(.leaf false [1, 4, 6, 6, 7, 9, 69])))))
(.force true [2, 2, 3, 5, 8, 10, 11]
(.force true [2, 3, 3, 5, 8, 10, 11]
(.force false [1, 1, 4, 6, 7, 9, 41]
(.force false [1, 1, 4, 6, 7, 41, 42]
(.leaf true [2, 3, 5, 5, 8, 10, 69])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 4, 6, 7, 10, 11]
(.force false [1, 4, 4, 6, 7, 10, 11]
(.force true [2, 2, 3, 5, 8, 9, 40]
(.force true [2, 2, 3, 5, 8, 40, 43]
(.leaf false [1, 4, 6, 6, 7, 10, 69])))))
(.force true [2, 2, 3, 5, 8, 9, 11]
(.force true [2, 3, 3, 5, 8, 9, 11]
(.force false [1, 1, 4, 6, 7, 10, 40]
(.force false [1, 1, 4, 7, 10, 40, 41]
(.leaf true [2, 3, 5, 8, 8, 9, 69]))))))
(.force true [2, 2, 3, 5, 8, 9, 10]
(.force true [2, 3, 3, 5, 8, 9, 10]
(.force true [2, 3, 5, 5, 8, 9, 10]
(.force false [1, 1, 4, 6, 7, 39, 40]
(.force false [1, 1, 4, 6, 39, 40, 42]
(.leaf true [2, 3, 5, 8, 8, 9, 98])))))))))
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 4, 6, 8, 9, 10]
(.force false [1, 4, 4, 6, 8, 9, 10]
(.force true [2, 2, 3, 5, 7, 39, 42]
(.force true [2, 3, 5, 7, 39, 39, 42]
(.leaf false [1, 4, 6, 8, 9, 9, 100])))))
(.fork 11
(.force false [1, 1, 4, 6, 8, 9, 11]
(.force false [1, 4, 4, 6, 8, 9, 11]
(.force true [2, 2, 3, 5, 7, 10, 40]
(.force true [2, 3, 3, 5, 7, 40, 43]
(.leaf false [1, 4, 6, 6, 8, 9, 69])))))
(.force true [2, 2, 3, 5, 7, 10, 11]
(.force true [2, 3, 3, 5, 7, 10, 11]
(.force false [1, 1, 4, 6, 8, 9, 40]
(.force false [1, 1, 4, 6, 8, 40, 41]
(.leaf true [2, 3, 5, 5, 7, 10, 69])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 4, 6, 8, 10, 11]
(.force false [1, 4, 4, 6, 8, 10, 11]
(.force true [2, 2, 3, 5, 7, 9, 41]
(.force true [2, 2, 3, 5, 7, 41, 44]
(.leaf false [1, 4, 6, 6, 8, 10, 69])))))
(.force true [2, 2, 3, 5, 7, 9, 11]
(.force true [2, 3, 3, 5, 7, 9, 11]
(.force false [1, 1, 4, 6, 8, 10, 39]
(.force false [1, 4, 4, 6, 8, 39, 40]
(.leaf true [2, 3, 5, 7, 7, 9, 69]))))))
(.force true [2, 2, 3, 5, 7, 9, 10]
(.force true [2, 3, 3, 5, 7, 9, 10]
(.force true [2, 3, 5, 5, 7, 9, 10]
(.force false [1, 1, 4, 6, 8, 38, 39]
(.force false [1, 1, 4, 6, 38, 39, 41]
(.leaf true [2, 3, 5, 7, 7, 9, 97]))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 4, 6, 9, 10, 11]
(.force false [1, 4, 4, 6, 9, 10, 11]
(.force true [2, 2, 3, 5, 7, 8, 42]
(.force true [2, 3, 3, 5, 8, 42, 45]
(.leaf false [1, 4, 6, 9, 9, 10, 69])))))
(.force true [2, 2, 3, 5, 7, 8, 11]
(.force true [2, 3, 3, 5, 7, 8, 11]
(.force false [1, 1, 4, 6, 9, 10, 38]
(.force false [1, 1, 4, 6, 10, 38, 39]
(.leaf true [2, 3, 5, 5, 7, 8, 69]))))))
(.force true [2, 2, 3, 5, 7, 8, 10]
(.force true [2, 3, 3, 5, 7, 8, 10]
(.force true [2, 3, 5, 7, 7, 8, 10]
(.force false [1, 1, 4, 6, 9, 37, 38]
(.force false [1, 1, 4, 6, 37, 38, 42]
(.leaf true [2, 3, 5, 7, 8, 8, 96])))))))
(.force true [2, 2, 3, 5, 7, 8, 9]
(.force true [2, 3, 3, 5, 7, 8, 9]
(.force true [2, 3, 5, 5, 7, 8, 9]
(.force false [1, 1, 4, 6, 36, 37, 39]
(.force false [1, 4, 6, 36, 36, 37, 39]
(.leaf true [3, 3, 5, 7, 8, 9, 124])))))))))
(.fork 7
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 4, 7, 8, 9, 10]
(.force false [1, 4, 4, 7, 8, 9, 10]
(.force true [2, 2, 3, 5, 6, 40, 43]
(.force true [2, 3, 5, 6, 40, 40, 43]
(.leaf false [1, 4, 7, 8, 9, 9, 101])))))
(.fork 11
(.force false [1, 1, 4, 7, 8, 9, 11]
(.force false [1, 4, 4, 7, 8, 9, 11]
(.force true [2, 2, 3, 5, 6, 10, 41]
(.force true [2, 3, 5, 5, 6, 41, 44]
(.leaf false [1, 4, 7, 8, 8, 9, 69])))))
(.force true [2, 2, 3, 5, 6, 10, 11]
(.force true [2, 3, 3, 5, 6, 10, 11]
(.force false [1, 1, 4, 7, 8, 9, 39]
(.force false [1, 1, 4, 7, 8, 39, 40]
(.leaf true [2, 3, 5, 5, 6, 10, 69])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 4, 7, 8, 10, 11]
(.force false [1, 4, 4, 7, 8, 10, 11]
(.force true [2, 2, 3, 5, 6, 9, 42]
(.force true [2, 3, 3, 5, 6, 42, 45]
(.leaf false [1, 4, 7, 7, 8, 10, 69])))))
(.force true [2, 2, 3, 5, 6, 9, 11]
(.force true [2, 3, 3, 5, 6, 9, 11]
(.force false [1, 1, 4, 7, 8, 10, 38]
(.force false [1, 1, 4, 7, 10, 38, 39]
(.leaf true [2, 3, 5, 6, 6, 9, 69]))))))
(.force true [2, 2, 3, 5, 6, 9, 10]
(.force true [2, 3, 3, 5, 6, 9, 10]
(.force true [2, 3, 5, 6, 6, 9, 10]
(.force false [1, 1, 4, 7, 8, 37, 38]
(.force false [1, 1, 4, 8, 37, 38, 41]
(.leaf true [2, 3, 5, 6, 9, 9, 96]))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 4, 7, 9, 10, 11]
(.force false [1, 4, 4, 7, 9, 10, 11]
(.force true [2, 2, 3, 5, 6, 8, 43]
(.force true [2, 2, 3, 5, 6, 43, 46]
(.leaf false [1, 4, 7, 7, 9, 10, 69])))))
(.force true [2, 2, 3, 5, 6, 8, 11]
(.force true [2, 3, 3, 5, 6, 8, 11]
(.force false [1, 1, 4, 7, 9, 10, 37]
(.force false [1, 1, 4, 7, 10, 37, 38]
(.leaf true [2, 3, 5, 5, 6, 8, 69]))))))
(.force true [2, 2, 3, 5, 6, 8, 10]
(.force true [2, 3, 3, 5, 6, 8, 10]
(.force true [2, 3, 5, 5, 6, 8, 10]
(.force false [1, 1, 4, 7, 9, 36, 37]
(.force false [1, 1, 4, 7, 36, 37, 39]
(.leaf true [2, 3, 5, 6, 6, 8, 95])))))))
(.force true [2, 2, 3, 5, 6, 8, 9]
(.force true [2, 3, 3, 5, 6, 8, 9]
(.force true [2, 3, 5, 5, 6, 8, 9]
(.force true [2, 3, 5, 6, 6, 8, 9]
(.force false [1, 1, 4, 7, 35, 36, 38]
(.force false [1, 1, 4, 35, 36, 38, 39]
(.leaf true [2, 3, 5, 6, 8, 8, 122])))))))))
(.fork 8
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 4, 8, 9, 10, 11]
(.force false [1, 4, 4, 8, 9, 10, 11]
(.force true [2, 2, 3, 5, 6, 7, 44]
(.force true [2, 2, 3, 5, 6, 44, 47]
(.leaf false [1, 4, 8, 8, 9, 10, 69])))))
(.force true [2, 2, 3, 5, 6, 7, 11]
(.force true [2, 3, 3, 5, 6, 7, 11]
(.force false [1, 1, 4, 8, 9, 10, 36]
(.force false [1, 1, 4, 8, 10, 36, 37]
(.leaf true [2, 3, 5, 5, 6, 7, 69]))))))
(.force true [2, 2, 3, 5, 6, 7, 10]
(.force true [2, 3, 3, 5, 6, 7, 10]
(.force true [2, 3, 5, 5, 6, 7, 10]
(.force false [1, 1, 4, 8, 9, 35, 36]
(.force false [1, 1, 4, 8, 35, 36, 38]
(.leaf true [2, 3, 5, 6, 6, 7, 94])))))))
(.force true [2, 2, 3, 5, 6, 7, 9]
(.force true [2, 3, 3, 5, 6, 7, 9]
(.force true [2, 3, 5, 5, 6, 7, 9]
(.force true [2, 3, 5, 6, 6, 7, 9]
(.force false [1, 1, 4, 8, 34, 35, 37]
(.force false [1, 1, 4, 34, 35, 37, 38]
(.leaf true [2, 3, 5, 6, 7, 7, 120]))))))))
(.force true [2, 2, 3, 5, 6, 7, 8]
(.force true [2, 3, 3, 5, 6, 7, 8]
(.force true [2, 3, 5, 5, 6, 7, 8]
(.force true [2, 3, 5, 6, 6, 7, 8]
(.force false [1, 1, 4, 33, 34, 36, 37]
(.force false [1, 4, 33, 33, 34, 36, 37]
(.leaf true [3, 3, 5, 6, 7, 8, 146])))))))))))
(.fork 5
(.fork 6
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 5, 6, 7, 8, 9]
(.force false [1, 5, 5, 6, 7, 8, 9]
(.force false [1, 5, 6, 6, 7, 8, 9]
(.force true [2, 2, 3, 4, 37, 41, 42]
(.force true [2, 3, 4, 37, 37, 41, 42]
(.leaf false [1, 5, 6, 7, 8, 8, 131]))))))
(.fork 10
(.force false [1, 1, 5, 6, 7, 8, 10]
(.force false [1, 5, 5, 6, 7, 8, 10]
(.force false [1, 5, 6, 6, 7, 8, 10]
(.force true [2, 2, 3, 4, 9, 38, 42]
(.force true [2, 2, 3, 4, 38, 42, 43]
(.leaf false [1, 5, 6, 7, 7, 8, 100]))))))
(.fork 11
(.force false [1, 1, 5, 6, 7, 8, 11]
(.force false [1, 5, 5, 6, 7, 8, 11]
(.force true [2, 2, 3, 4, 9, 10, 39]
(.force true [2, 2, 3, 4, 9, 39, 43]
(.leaf false [1, 5, 6, 6, 7, 8, 69])))))
(.force true [2, 2, 3, 4, 9, 10, 11]
(.force true [2, 3, 3, 4, 9, 10, 11]
(.force false [1, 1, 5, 6, 7, 8, 41]
(.force false [1, 1, 6, 7, 8, 41, 42]
(.leaf true [2, 3, 4, 9, 9, 10, 69]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 5, 6, 7, 9, 10]
(.force false [1, 5, 5, 6, 7, 9, 10]
(.force true [2, 2, 3, 4, 8, 39, 43]
(.force true [2, 3, 4, 8, 39, 39, 43]
(.leaf false [1, 5, 6, 7, 9, 9, 101])))))
(.fork 11
(.force false [1, 1, 5, 6, 7, 9, 11]
(.force false [1, 5, 5, 6, 7, 9, 11]
(.force true [2, 2, 3, 4, 8, 10, 40]
(.force true [2, 2, 3, 4, 8, 40, 44]
(.leaf false [1, 5, 6, 6, 7, 9, 69])))))
(.force true [2, 2, 3, 4, 8, 10, 11]
(.force true [2, 3, 3, 4, 8, 10, 11]
(.force false [1, 1, 5, 6, 7, 9, 40]
(.force false [1, 1, 5, 7, 9, 40, 41]
(.leaf true [2, 3, 4, 8, 8, 10, 69])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 5, 6, 7, 10, 11]
(.force false [1, 5, 5, 6, 7, 10, 11]
(.force true [2, 2, 3, 4, 8, 9, 41]
(.force true [2, 2, 3, 4, 8, 41, 45]
(.leaf false [1, 5, 6, 7, 7, 10, 69])))))
(.force true [2, 2, 3, 4, 8, 9, 11]
(.force true [2, 3, 3, 4, 8, 9, 11]
(.force false [1, 1, 5, 6, 7, 10, 39]
(.force false [1, 1, 5, 6, 7, 39, 40]
(.leaf true [2, 3, 4, 4, 8, 9, 69]))))))
(.force true [2, 2, 3, 4, 8, 9, 10]
(.force true [2, 3, 3, 4, 8, 9, 10]
(.force true [2, 3, 4, 4, 8, 9, 10]
(.force false [1, 1, 5, 6, 7, 38, 39]
(.force false [1, 1, 5, 7, 38, 39, 40]
(.leaf true [2, 3, 4, 8, 8, 9, 97])))))))))
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 5, 6, 8, 9, 10]
(.force false [1, 5, 5, 6, 8, 9, 10]
(.force true [2, 2, 3, 4, 7, 40, 44]
(.force true [2, 3, 4, 7, 40, 40, 44]
(.leaf false [1, 5, 6, 8, 9, 9, 102])))))
(.fork 11
(.force false [1, 1, 5, 6, 8, 9, 11]
(.force false [1, 5, 5, 6, 8, 9, 11]
(.force true [2, 2, 3, 4, 7, 10, 41]
(.force true [2, 2, 3, 4, 7, 41, 45]
(.leaf false [1, 5, 6, 6, 8, 9, 69])))))
(.force true [2, 2, 3, 4, 7, 10, 11]
(.force true [2, 3, 4, 4, 7, 10, 11]
(.force false [1, 1, 5, 6, 8, 9, 39]
(.force false [1, 1, 5, 6, 9, 39, 41]
(.leaf true [2, 3, 4, 7, 7, 10, 69])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 5, 6, 8, 10, 11]
(.force false [1, 5, 5, 6, 8, 10, 11]
(.force true [2, 2, 3, 4, 7, 9, 42]
(.force true [2, 3, 3, 4, 7, 42, 46]
(.leaf false [1, 5, 6, 8, 8, 10, 69])))))
(.force true [2, 2, 3, 4, 7, 9, 11]
(.force true [2, 3, 3, 4, 7, 9, 11]
(.force false [1, 1, 5, 6, 8, 10, 38]
(.force false [1, 1, 5, 6, 8, 38, 39]
(.leaf true [2, 3, 4, 4, 7, 9, 69]))))))
(.force true [2, 2, 3, 4, 7, 9, 10]
(.force true [2, 3, 3, 4, 7, 9, 10]
(.force true [2, 3, 4, 4, 7, 9, 10]
(.force false [1, 1, 5, 6, 8, 37, 38]
(.force false [1, 1, 6, 8, 37, 38, 39]
(.leaf true [2, 3, 4, 7, 9, 9, 96]))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 5, 6, 9, 10, 11]
(.force false [1, 5, 5, 6, 9, 10, 11]
(.force true [2, 2, 3, 4, 7, 8, 43]
(.force true [2, 3, 3, 4, 7, 43, 47]
(.leaf false [1, 5, 6, 9, 9, 10, 69])))))
(.force true [2, 2, 3, 4, 7, 8, 11]
(.force true [2, 3, 3, 4, 7, 8, 11]
(.force false [1, 1, 5, 6, 9, 10, 37]
(.force false [1, 1, 5, 6, 9, 37, 38]
(.leaf true [2, 3, 4, 4, 7, 8, 69]))))))
(.force true [2, 2, 3, 4, 7, 8, 10]
(.force true [2, 3, 3, 4, 7, 8, 10]
(.force true [2, 3, 4, 4, 7, 8, 10]
(.force false [1, 1, 5, 6, 9, 36, 37]
(.force false [1, 1, 5, 9, 36, 37, 38]
(.leaf true [2, 3, 4, 7, 8, 8, 95])))))))
(.force true [2, 2, 3, 4, 7, 8, 9]
(.force true [2, 3, 3, 4, 7, 8, 9]
(.force true [2, 3, 4, 4, 7, 8, 9]
(.force false [1, 1, 5, 6, 35, 36, 37]
(.force false [1, 5, 6, 35, 35, 36, 37]
(.leaf true [3, 3, 4, 7, 8, 9, 121])))))))))
(.fork 7
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 5, 7, 8, 9, 10]
(.force false [1, 5, 5, 7, 8, 9, 10]
(.force true [2, 2, 3, 4, 6, 41, 45]
(.force true [2, 3, 4, 6, 41, 41, 45]
(.leaf false [1, 5, 7, 8, 9, 9, 103])))))
(.fork 11
(.force false [1, 1, 5, 7, 8, 9, 11]
(.force false [1, 5, 5, 7, 8, 9, 11]
(.force true [2, 2, 3, 4, 6, 10, 42]
(.force true [2, 3, 3, 4, 6, 42, 46]
(.leaf false [1, 5, 7, 7, 8, 9, 69])))))
(.force true [2, 2, 3, 4, 6, 10, 11]
(.force true [2, 3, 3, 4, 6, 10, 11]
(.force false [1, 1, 5, 7, 8, 9, 38]
(.force false [1, 1, 5, 7, 9, 38, 39]
(.leaf true [2, 3, 4, 6, 6, 10, 69])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 5, 7, 8, 10, 11]
(.force false [1, 5, 5, 7, 8, 10, 11]
(.force true [2, 2, 3, 4, 6, 9, 43]
(.force true [2, 2, 3, 4, 6, 43, 47]
(.leaf false [1, 5, 7, 7, 8, 10, 69])))))
(.force true [2, 2, 3, 4, 6, 9, 11]
(.force true [2, 3, 3, 4, 6, 9, 11]
(.force false [1, 1, 5, 7, 8, 10, 37]
(.force false [1, 1, 5, 7, 8, 37, 38]
(.leaf true [2, 3, 4, 4, 6, 9, 69]))))))
(.force true [2, 2, 3, 4, 6, 9, 10]
(.force true [2, 3, 3, 4, 6, 9, 10]
(.force true [2, 3, 4, 4, 6, 9, 10]
(.force false [1, 1, 5, 7, 8, 36, 37]
(.force false [1, 1, 5, 7, 36, 37, 38]
(.leaf true [2, 3, 4, 6, 6, 9, 95]))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 5, 7, 9, 10, 11]
(.force false [1, 5, 5, 7, 9, 10, 11]
(.force true [2, 2, 3, 4, 6, 8, 44]
(.force true [2, 3, 3, 4, 6, 44, 48]
(.leaf false [1, 5, 7, 9, 9, 10, 69])))))
(.force true [2, 2, 3, 4, 6, 8, 11]
(.force true [2, 3, 3, 4, 6, 8, 11]
(.force false [1, 1, 5, 7, 9, 10, 36]
(.force false [1, 1, 5, 7, 9, 36, 37]
(.leaf true [2, 3, 4, 4, 6, 8, 69]))))))
(.force true [2, 2, 3, 4, 6, 8, 10]
(.force true [2, 3, 3, 4, 6, 8, 10]
(.force true [2, 3, 4, 4, 6, 8, 10]
(.force true [2, 3, 4, 6, 6, 8, 10]
(.force false [1, 1, 5, 7, 9, 35, 36]
(.force false [1, 1, 5, 7, 35, 37, 39]
(.leaf true [2, 3, 4, 6, 8, 8, 94]))))))))
(.force true [2, 2, 3, 4, 6, 8, 9]
(.force true [2, 3, 3, 4, 6, 8, 9]
(.force true [2, 3, 4, 4, 6, 8, 9]
(.force true [2, 3, 4, 6, 6, 8, 9]
(.force false [1, 1, 5, 7, 34, 35, 36]
(.force false [1, 1, 5, 34, 35, 36, 38]
(.leaf true [2, 3, 4, 6, 8, 8, 119])))))))))
(.fork 8
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 5, 8, 9, 10, 11]
(.force false [1, 5, 5, 8, 9, 10, 11]
(.force true [2, 2, 3, 4, 6, 7, 45]
(.force true [2, 2, 3, 4, 6, 45, 49]
(.leaf false [1, 5, 8, 9, 9, 10, 69])))))
(.force true [2, 2, 3, 4, 6, 7, 11]
(.force true [2, 3, 3, 4, 6, 7, 11]
(.force false [1, 1, 5, 8, 9, 10, 35]
(.force false [1, 1, 5, 8, 9, 35, 36]
(.leaf true [2, 3, 4, 4, 6, 7, 69]))))))
(.force true [2, 2, 3, 4, 6, 7, 10]
(.force true [2, 3, 3, 4, 6, 7, 10]
(.force true [2, 3, 4, 4, 6, 7, 10]
(.force false [1, 1, 5, 8, 9, 34, 35]
(.force false [1, 1, 5, 9, 34, 35, 36]
(.leaf true [2, 3, 4, 6, 6, 7, 93])))))))
(.force true [2, 2, 3, 4, 6, 7, 9]
(.force true [2, 3, 3, 4, 6, 7, 9]
(.force true [2, 3, 4, 4, 6, 7, 9]
(.force true [2, 3, 4, 6, 6, 7, 9]
(.force false [1, 1, 5, 8, 33, 34, 35]
(.force false [1, 1, 5, 33, 34, 35, 37]
(.leaf true [2, 3, 4, 6, 7, 7, 117]))))))))
(.force true [2, 2, 3, 4, 6, 7, 8]
(.force true [2, 3, 3, 4, 6, 7, 8]
(.force true [2, 3, 4, 4, 6, 7, 8]
(.force true [2, 3, 4, 6, 6, 7, 8]
(.force false [1, 1, 5, 32, 33, 34, 36]
(.force false [1, 5, 32, 32, 33, 34, 36]
(.leaf true [3, 3, 4, 6, 7, 8, 142]))))))))))
(.fork 6
(.fork 7
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 6, 7, 8, 9, 10]
(.force false [1, 6, 6, 7, 8, 9, 10]
(.force true [2, 2, 3, 4, 5, 42, 47]
(.force true [2, 3, 4, 5, 42, 42, 47]
(.leaf false [1, 6, 7, 8, 9, 9, 105])))))
(.fork 11
(.force false [1, 1, 6, 7, 8, 9, 11]
(.force false [1, 6, 6, 7, 8, 9, 11]
(.force true [2, 2, 3, 4, 5, 10, 43]
(.force true [2, 2, 3, 4, 5, 43, 48]
(.leaf false [1, 6, 7, 7, 8, 9, 69])))))
(.force true [2, 2, 3, 4, 5, 10, 11]
(.force true [2, 3, 3, 4, 5, 10, 11]
(.force false [1, 1, 6, 7, 8, 9, 37]
(.force false [1, 1, 6, 7, 8, 37, 38]
(.leaf true [2, 3, 4, 5, 5, 10, 69])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 6, 7, 8, 10, 11]
(.force false [1, 6, 6, 7, 8, 10, 11]
(.force true [2, 2, 3, 4, 5, 9, 44]
(.force true [2, 2, 3, 4, 5, 44, 49]
(.leaf false [1, 6, 7, 8, 8, 10, 69])))))
(.force true [2, 2, 3, 4, 5, 9, 11]
(.force true [2, 3, 3, 4, 5, 9, 11]
(.force false [1, 1, 6, 7, 8, 10, 36]
(.force false [1, 1, 6, 7, 8, 36, 37]
(.leaf true [2, 3, 4, 4, 5, 9, 69]))))))
(.force true [2, 2, 3, 4, 5, 9, 10]
(.force true [2, 3, 3, 4, 5, 9, 10]
(.force true [2, 3, 4, 5, 5, 9, 10]
(.force false [1, 1, 6, 7, 8, 35, 36]
(.force false [1, 1, 7, 8, 35, 36, 38]
(.leaf true [2, 3, 4, 5, 9, 9, 94]))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 6, 7, 9, 10, 11]
(.force false [1, 6, 6, 7, 9, 10, 11]
(.force true [2, 2, 3, 4, 5, 8, 45]
(.force true [2, 2, 3, 4, 5, 45, 50]
(.leaf false [1, 6, 7, 9, 9, 10, 69])))))
(.force true [2, 2, 3, 4, 5, 8, 11]
(.force true [2, 3, 3, 4, 5, 8, 11]
(.force false [1, 1, 6, 7, 9, 10, 35]
(.force false [1, 1, 6, 7, 9, 35, 36]
(.leaf true [2, 3, 4, 4, 5, 8, 69]))))))
(.force true [2, 2, 3, 4, 5, 8, 10]
(.force true [2, 3, 3, 4, 5, 8, 10]
(.force true [2, 3, 4, 4, 5, 8, 10]
(.force false [1, 1, 6, 7, 9, 34, 35]
(.force false [1, 1, 6, 7, 34, 35, 36]
(.leaf true [2, 3, 4, 5, 5, 8, 93])))))))
(.force true [2, 2, 3, 4, 5, 8, 9]
(.force true [2, 3, 3, 4, 5, 8, 9]
(.force true [2, 3, 4, 4, 5, 8, 9]
(.force true [2, 3, 4, 5, 5, 8, 9]
(.force false [1, 1, 6, 7, 33, 34, 35]
(.force false [1, 1, 7, 33, 34, 35, 36]
(.leaf true [2, 3, 4, 5, 8, 8, 117])))))))))
(.fork 8
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 6, 8, 9, 10, 11]
(.force true [2, 2, 3, 4, 5, 7, 46]
(.force true [2, 3, 4, 5, 7, 46, 46]
(.leaf false [1, 6, 8, 9, 10, 10, 69]))))
(.force true [2, 2, 3, 4, 5, 7, 11]
(.force true [2, 3, 3, 4, 5, 7, 11]
(.force false [1, 1, 6, 8, 9, 10, 34]
(.force false [1, 1, 6, 8, 9, 34, 35]
(.leaf true [2, 3, 4, 4, 5, 7, 69]))))))
(.force true [2, 2, 3, 4, 5, 7, 10]
(.force true [2, 3, 3, 4, 5, 7, 10]
(.force true [2, 3, 4, 4, 5, 7, 10]
(.force false [1, 1, 6, 8, 9, 33, 34]
(.force false [1, 1, 6, 8, 33, 34, 35]
(.leaf true [2, 3, 4, 5, 5, 7, 92])))))))
(.force true [2, 2, 3, 4, 5, 7, 9]
(.force true [2, 3, 3, 4, 5, 7, 9]
(.force true [2, 3, 4, 4, 5, 7, 9]
(.force true [2, 3, 4, 5, 5, 7, 9]
(.force false [1, 1, 6, 8, 32, 33, 34]
(.force false [1, 1, 6, 32, 33, 34, 35]
(.leaf true [2, 3, 4, 4, 5, 9, 115]))))))))
(.force true [2, 2, 3, 4, 5, 7, 8]
(.force true [2, 3, 3, 4, 5, 7, 8]
(.force true [2, 3, 4, 4, 5, 7, 8]
(.force true [2, 3, 4, 5, 5, 7, 8]
(.force false [1, 1, 6, 31, 32, 33, 34]
(.force false [1, 6, 31, 31, 32, 33, 34]
(.leaf true [3, 3, 4, 5, 7, 8, 138])))))))))
(.fork 7
(.fork 8
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 7, 8, 9, 10, 11]
(.force true [2, 2, 3, 4, 5, 6, 47]
(.force true [2, 3, 4, 5, 6, 47, 47]
(.leaf false [1, 7, 8, 9, 10, 10, 69]))))
(.force true [2, 2, 3, 4, 5, 6, 11]
(.force true [2, 3, 3, 4, 5, 6, 11]
(.force false [1, 1, 7, 8, 9, 10, 33]
(.force false [1, 1, 7, 8, 9, 33, 34]
(.leaf true [2, 3, 4, 4, 5, 6, 69]))))))
(.force true [2, 2, 3, 4, 5, 6, 10]
(.force true [2, 3, 3, 4, 5, 6, 10]
(.force true [2, 3, 4, 4, 5, 6, 10]
(.force false [1, 1, 7, 8, 9, 32, 33]
(.force false [1, 1, 7, 8, 32, 33, 34]
(.leaf true [2, 3, 4, 5, 5, 6, 91])))))))
(.force true [2, 2, 3, 4, 5, 6, 9]
(.force true [2, 3, 3, 4, 5, 6, 9]
(.force true [2, 3, 4, 4, 5, 6, 9]
(.force true [2, 3, 4, 5, 5, 6, 9]
(.force false [1, 1, 7, 8, 31, 32, 33]
(.force false [1, 1, 7, 31, 32, 33, 34]
(.leaf true [2, 3, 4, 5, 6, 6, 113]))))))))
(.force true [2, 2, 3, 4, 5, 6, 8]
(.force true [2, 3, 3, 4, 5, 6, 8]
(.force true [2, 3, 4, 4, 5, 6, 8]
(.force true [2, 3, 4, 5, 5, 6, 8]
(.force true [2, 3, 4, 5, 6, 6, 8]
(.force false [1, 1, 7, 30, 31, 32, 33]
(.force false [1, 1, 30, 31, 32, 33, 34]
(.leaf true [2, 3, 4, 5, 5, 8, 135])))))))))
(.force true [2, 2, 3, 4, 5, 6, 7]
(.force true [2, 3, 3, 4, 5, 6, 7]
(.force true [2, 3, 4, 4, 5, 6, 7]
(.force true [2, 3, 4, 5, 5, 6, 7]
(.force true [2, 3, 4, 5, 6, 6, 7]
(.force false [1, 1, 29, 30, 31, 32, 33]
(.force false [1, 29, 29, 30, 31, 32, 33]
(.leaf true [3, 3, 4, 5, 6, 7, 157]))))))))))))))

theorem case67 : Forces false 7 6 (N 7 6) :=
  certified witness (by decide +kernel)
#print axioms case67
end Schur
