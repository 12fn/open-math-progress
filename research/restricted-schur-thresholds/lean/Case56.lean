import Checker
namespace Schur
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
private def witness : Tree :=
(.fork 2
(.fork 3
(.fork 4
(.fork 5
(.force false [1, 1, 2, 3, 4, 5]
(.force false [1, 2, 2, 3, 4, 5]
(.force false [1, 2, 3, 3, 4, 5]
(.force false [1, 2, 3, 4, 4, 5]
(.force false [1, 2, 3, 4, 5, 5]
(.force true [16, 16, 17, 18, 19, 20]
(.force false [1, 1, 2, 3, 4, 106]
(.fork 6
(.force false [2, 2, 3, 4, 5, 6]
(.leaf true [16, 18, 19, 20, 22, 22]))
(.force true [16, 16, 17, 18, 19, 6]
(.leaf false [1, 2, 3, 4, 4, 92]))))))))))
(.fork 6
(.force false [1, 1, 2, 3, 4, 6]
(.force false [1, 2, 2, 3, 4, 6]
(.force false [1, 2, 3, 3, 4, 6]
(.force false [1, 2, 3, 4, 4, 6]
(.force true [5, 5, 17, 18, 19, 20]
(.force true [5, 17, 17, 18, 19, 20]
(.leaf false [1, 2, 2, 3, 4, 84])))))))
(.fork 7
(.force false [1, 1, 2, 3, 4, 7]
(.force false [1, 2, 2, 3, 4, 7]
(.force false [1, 2, 3, 3, 4, 7]
(.force true [5, 5, 6, 18, 19, 20]
(.force true [5, 6, 18, 18, 19, 20]
(.leaf false [1, 2, 3, 3, 4, 73]))))))
(.fork 8
(.force false [1, 1, 2, 3, 4, 8]
(.force false [1, 2, 2, 3, 4, 8]
(.force false [1, 2, 3, 4, 4, 8]
(.force false [1, 2, 3, 4, 8, 8]
(.force true [5, 5, 6, 7, 19, 20]
(.force true [5, 6, 7, 7, 22, 26]
(.leaf false [1, 1, 2, 3, 4, 62])))))))
(.fork 9
(.force false [1, 1, 2, 3, 4, 9]
(.force false [1, 2, 3, 4, 9, 9]
(.force true [5, 5, 6, 7, 8, 20]
(.force true [5, 6, 7, 8, 8, 28]
(.leaf false [1, 1, 2, 3, 4, 51])))))
(.force true [5, 5, 6, 7, 8, 9]
(.force true [5, 6, 6, 7, 8, 9]
(.force false [1, 1, 2, 3, 4, 40]
(.force false [1, 1, 2, 3, 40, 41]
(.leaf true [6, 7, 7, 8, 9, 51]))))))))))
(.fork 5
(.fork 6
(.force false [1, 1, 2, 3, 5, 6]
(.force false [1, 2, 2, 3, 5, 6]
(.force false [1, 2, 3, 3, 5, 6]
(.force false [1, 2, 3, 5, 5, 6]
(.force true [4, 4, 18, 19, 20, 22]
(.force true [4, 18, 18, 19, 20, 22]
(.leaf false [1, 2, 3, 3, 5, 87])))))))
(.fork 7
(.force false [1, 1, 2, 3, 5, 7]
(.force false [1, 2, 2, 3, 5, 7]
(.force false [1, 2, 3, 3, 5, 7]
(.force true [4, 4, 6, 19, 20, 21]
(.force true [4, 6, 19, 20, 20, 21]
(.leaf false [1, 2, 3, 5, 5, 74]))))))
(.fork 8
(.force false [1, 1, 2, 3, 5, 8]
(.force false [1, 2, 2, 3, 5, 8]
(.force false [1, 2, 3, 5, 5, 8]
(.force false [1, 2, 3, 5, 8, 8]
(.force true [4, 4, 6, 7, 20, 21]
(.force true [4, 6, 6, 7, 24, 27]
(.leaf false [1, 1, 2, 3, 5, 62])))))))
(.fork 9
(.force false [1, 1, 2, 3, 5, 9]
(.force false [1, 2, 3, 5, 9, 9]
(.force true [4, 4, 6, 7, 8, 21]
(.force true [4, 6, 7, 8, 8, 29]
(.leaf false [1, 1, 2, 3, 5, 50])))))
(.force true [4, 4, 6, 7, 8, 9]
(.force true [4, 6, 6, 7, 8, 9]
(.force false [1, 1, 2, 3, 5, 38]
(.force false [1, 2, 2, 3, 38, 40]
(.leaf true [6, 6, 7, 8, 9, 50])))))))))
(.fork 6
(.fork 7
(.force false [1, 1, 2, 3, 6, 7]
(.force false [1, 2, 2, 3, 6, 7]
(.force false [1, 2, 3, 3, 6, 7]
(.force true [4, 4, 5, 20, 21, 22]
(.force true [4, 5, 20, 21, 22, 22]
(.leaf false [1, 2, 3, 6, 6, 76]))))))
(.fork 8
(.force false [1, 1, 2, 3, 6, 8]
(.force false [1, 2, 2, 3, 6, 8]
(.force false [1, 2, 3, 6, 6, 8]
(.force false [1, 2, 3, 6, 8, 8]
(.force true [4, 4, 5, 7, 21, 22]
(.force true [4, 5, 7, 7, 26, 28]
(.leaf false [1, 2, 2, 3, 6, 63])))))))
(.fork 9
(.force false [1, 1, 2, 3, 6, 9]
(.force false [1, 2, 2, 3, 6, 9]
(.force true [4, 4, 5, 7, 8, 22]
(.force true [4, 4, 5, 7, 22, 23]
(.leaf false [1, 2, 3, 3, 6, 50])))))
(.force true [4, 4, 5, 7, 8, 9]
(.force true [4, 5, 5, 7, 8, 9]
(.force false [1, 1, 2, 3, 6, 37]
(.force false [1, 1, 2, 3, 37, 38]
(.leaf true [4, 5, 7, 8, 8, 50]))))))))
(.fork 7
(.fork 8
(.force false [1, 1, 2, 3, 7, 8]
(.force false [1, 2, 2, 3, 7, 8]
(.force false [1, 2, 3, 7, 7, 8]
(.force false [1, 2, 3, 7, 8, 8]
(.force true [4, 4, 5, 6, 22, 23]
(.force true [4, 5, 6, 6, 28, 29]
(.leaf false [1, 1, 2, 3, 7, 64])))))))
(.fork 9
(.force false [1, 1, 2, 3, 7, 9]
(.force false [1, 2, 2, 3, 7, 9]
(.force true [4, 4, 5, 6, 8, 23]
(.force true [4, 4, 5, 6, 23, 24]
(.leaf false [1, 2, 3, 3, 7, 50])))))
(.force true [4, 4, 5, 6, 8, 9]
(.force true [4, 5, 5, 6, 8, 9]
(.force false [1, 1, 2, 3, 7, 36]
(.force false [1, 2, 2, 3, 36, 37]
(.leaf true [4, 5, 6, 8, 8, 50])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 2, 3, 8, 9]
(.force false [1, 2, 2, 3, 8, 9]
(.force true [4, 4, 5, 6, 7, 24]
(.force true [5, 5, 6, 7, 24, 25]
(.leaf false [1, 2, 3, 8, 8, 50])))))
(.force true [4, 4, 5, 6, 7, 9]
(.force true [4, 5, 5, 6, 7, 9]
(.force false [1, 1, 2, 3, 8, 35]
(.force false [1, 1, 2, 3, 35, 36]
(.leaf true [4, 5, 6, 6, 7, 50]))))))
(.force true [4, 4, 5, 6, 7, 8]
(.force true [4, 5, 5, 6, 7, 8]
(.force false [1, 1, 2, 3, 34, 35]
(.force false [1, 2, 3, 34, 34, 35]
(.leaf true [5, 6, 7, 7, 8, 76]))))))))))
(.fork 4
(.fork 5
(.fork 6
(.force false [1, 1, 2, 4, 5, 6]
(.force false [1, 2, 2, 4, 5, 6]
(.force false [1, 2, 4, 4, 5, 6]
(.force false [1, 2, 4, 5, 5, 6]
(.force true [3, 3, 19, 20, 22, 23]
(.force true [3, 19, 19, 20, 22, 23]
(.leaf false [1, 2, 4, 4, 5, 90])))))))
(.fork 7
(.force false [1, 1, 2, 4, 5, 7]
(.force false [1, 2, 2, 4, 5, 7]
(.force false [1, 2, 4, 4, 5, 7]
(.force true [3, 3, 6, 20, 21, 23]
(.force true [3, 6, 20, 20, 21, 23]
(.leaf false [1, 2, 4, 5, 5, 76]))))))
(.fork 8
(.force false [1, 1, 2, 4, 5, 8]
(.force false [1, 2, 2, 4, 5, 8]
(.force false [1, 2, 4, 4, 5, 8]
(.force false [1, 2, 4, 5, 8, 8]
(.force true [3, 3, 6, 7, 21, 22]
(.force true [3, 6, 7, 7, 24, 28]
(.leaf false [1, 1, 2, 4, 5, 62])))))))
(.fork 9
(.force false [1, 1, 2, 4, 5, 9]
(.force false [1, 2, 4, 5, 9, 9]
(.force true [3, 3, 6, 7, 8, 22]
(.force true [3, 6, 7, 8, 8, 30]
(.leaf false [1, 1, 2, 4, 5, 49])))))
(.force true [3, 3, 6, 7, 8, 9]
(.force true [3, 6, 6, 7, 8, 9]
(.force false [1, 1, 2, 4, 5, 36]
(.force false [1, 2, 2, 5, 36, 39]
(.leaf true [6, 6, 7, 8, 9, 49])))))))))
(.fork 6
(.fork 7
(.force false [1, 1, 2, 4, 6, 7]
(.force false [1, 2, 2, 4, 6, 7]
(.force false [1, 2, 4, 4, 6, 7]
(.force true [3, 3, 5, 21, 22, 24]
(.force true [3, 5, 21, 22, 22, 24]
(.leaf false [1, 2, 4, 6, 6, 78]))))))
(.fork 8
(.force false [1, 1, 2, 4, 6, 8]
(.force false [1, 2, 2, 4, 6, 8]
(.force false [1, 2, 4, 6, 6, 8]
(.force false [1, 2, 4, 6, 8, 8]
(.force true [3, 3, 5, 7, 22, 23]
(.force true [3, 5, 7, 7, 27, 29]
(.leaf false [1, 2, 2, 4, 6, 63])))))))
(.fork 9
(.force false [1, 1, 2, 4, 6, 9]
(.force false [1, 2, 2, 4, 6, 9]
(.force true [3, 3, 5, 7, 8, 23]
(.force true [3, 3, 5, 8, 23, 24]
(.leaf false [1, 2, 4, 4, 6, 49])))))
(.force true [3, 3, 5, 7, 8, 9]
(.force true [3, 5, 5, 7, 8, 9]
(.force false [1, 1, 2, 4, 6, 35]
(.force false [1, 1, 2, 4, 35, 37]
(.leaf true [3, 5, 7, 8, 8, 49]))))))))
(.fork 7
(.fork 8
(.force false [1, 1, 2, 4, 7, 8]
(.force false [1, 2, 2, 4, 7, 8]
(.force false [1, 2, 4, 7, 7, 8]
(.force false [1, 2, 4, 7, 8, 8]
(.force true [3, 3, 5, 6, 23, 24]
(.force true [3, 5, 6, 6, 29, 30]
(.leaf false [1, 1, 2, 4, 7, 64])))))))
(.fork 9
(.force false [1, 1, 2, 4, 7, 9]
(.force true [3, 3, 5, 6, 8, 24]
(.force true [3, 5, 6, 8, 24, 24]
(.leaf false [1, 2, 4, 7, 7, 49]))))
(.force true [3, 3, 5, 6, 8, 9]
(.force true [3, 5, 5, 6, 8, 9]
(.force false [1, 1, 2, 4, 7, 34]
(.force false [1, 2, 2, 4, 34, 36]
(.leaf true [3, 5, 6, 8, 8, 49])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 2, 4, 8, 9]
(.force false [1, 2, 2, 4, 8, 9]
(.force true [3, 3, 5, 6, 7, 25]
(.force true [3, 3, 5, 6, 25, 26]
(.leaf false [1, 2, 4, 4, 8, 49])))))
(.force true [3, 3, 5, 6, 7, 9]
(.force true [3, 5, 5, 6, 7, 9]
(.force false [1, 1, 2, 4, 8, 33]
(.force false [1, 1, 2, 4, 33, 35]
(.leaf true [3, 5, 6, 6, 7, 49]))))))
(.force true [3, 3, 5, 6, 7, 8]
(.force true [3, 5, 5, 6, 7, 8]
(.force false [1, 1, 2, 4, 32, 34]
(.force false [1, 2, 4, 32, 32, 34]
(.leaf true [5, 5, 6, 7, 8, 74])))))))))
(.fork 5
(.fork 6
(.fork 7
(.force false [1, 1, 2, 5, 6, 7]
(.force false [1, 2, 2, 5, 6, 7]
(.force false [1, 2, 5, 5, 6, 7]
(.force true [3, 3, 4, 22, 23, 26]
(.force true [3, 4, 22, 22, 23, 26]
(.leaf false [1, 2, 5, 5, 6, 81]))))))
(.fork 8
(.force false [1, 1, 2, 5, 6, 8]
(.force false [1, 2, 2, 5, 6, 8]
(.force false [1, 2, 5, 6, 6, 8]
(.force false [1, 2, 5, 6, 8, 8]
(.force true [3, 3, 4, 7, 23, 24]
(.force true [3, 4, 7, 7, 28, 30]
(.leaf false [1, 1, 2, 5, 6, 64])))))))
(.fork 9
(.force false [1, 1, 2, 5, 6, 9]
(.force false [1, 2, 2, 5, 6, 9]
(.force true [3, 3, 4, 7, 8, 24]
(.force true [3, 4, 4, 8, 24, 25]
(.leaf false [1, 2, 5, 5, 6, 49])))))
(.force true [3, 3, 4, 7, 8, 9]
(.force true [3, 4, 4, 7, 8, 9]
(.force false [1, 1, 2, 5, 6, 34]
(.force false [1, 1, 2, 5, 34, 35]
(.leaf true [3, 4, 7, 7, 8, 49]))))))))
(.fork 7
(.fork 8
(.force false [1, 1, 2, 5, 7, 8]
(.force false [1, 2, 2, 5, 7, 8]
(.force true [3, 3, 4, 6, 24, 25]
(.force true [3, 4, 6, 24, 25, 25]
(.leaf false [1, 2, 5, 7, 7, 65])))))
(.fork 9
(.force false [1, 1, 2, 5, 7, 9]
(.force false [1, 2, 2, 5, 7, 9]
(.force true [3, 3, 4, 6, 8, 25]
(.force true [3, 3, 4, 8, 25, 26]
(.leaf false [1, 2, 5, 5, 7, 49])))))
(.force true [3, 3, 4, 6, 8, 9]
(.force true [3, 4, 4, 6, 8, 9]
(.force false [1, 1, 2, 5, 7, 33]
(.force false [1, 1, 2, 5, 33, 34]
(.leaf true [3, 4, 6, 6, 8, 49])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 2, 5, 8, 9]
(.force false [1, 2, 2, 5, 8, 9]
(.force true [3, 3, 4, 6, 7, 26]
(.force true [3, 4, 4, 6, 26, 27]
(.leaf false [1, 2, 5, 5, 8, 49])))))
(.force true [3, 3, 4, 6, 7, 9]
(.force true [3, 4, 4, 6, 7, 9]
(.force false [1, 1, 2, 5, 8, 32]
(.force false [1, 2, 2, 5, 32, 33]
(.leaf true [3, 4, 6, 6, 7, 49]))))))
(.force true [3, 3, 4, 6, 7, 8]
(.force true [3, 4, 4, 6, 7, 8]
(.force true [3, 4, 6, 6, 7, 8]
(.force false [1, 1, 2, 5, 31, 32]
(.force false [1, 1, 2, 31, 32, 34]
(.leaf true [4, 4, 6, 7, 8, 72])))))))))
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 2, 6, 7, 8]
(.force false [1, 2, 2, 6, 7, 8]
(.force true [3, 3, 4, 5, 25, 26]
(.force true [3, 4, 5, 25, 25, 26]
(.leaf false [1, 2, 6, 6, 7, 66])))))
(.fork 9
(.force false [1, 1, 2, 6, 7, 9]
(.force false [1, 2, 2, 6, 7, 9]
(.force true [3, 3, 4, 5, 8, 26]
(.force true [3, 3, 4, 8, 26, 27]
(.leaf false [1, 2, 6, 6, 7, 49])))))
(.force true [3, 3, 4, 5, 8, 9]
(.force true [3, 4, 4, 5, 8, 9]
(.force false [1, 1, 2, 6, 7, 32]
(.force false [1, 2, 2, 7, 32, 33]
(.leaf true [3, 4, 5, 8, 8, 49])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 2, 6, 8, 9]
(.force false [1, 2, 2, 6, 8, 9]
(.force true [3, 3, 4, 5, 7, 27]
(.force true [3, 4, 5, 5, 27, 28]
(.leaf false [1, 2, 6, 6, 8, 49])))))
(.force true [3, 3, 4, 5, 7, 9]
(.force true [3, 4, 4, 5, 7, 9]
(.force false [1, 1, 2, 6, 8, 31]
(.force false [1, 1, 2, 6, 31, 32]
(.leaf true [3, 4, 5, 5, 7, 49]))))))
(.force true [3, 3, 4, 5, 7, 8]
(.force true [3, 4, 4, 5, 7, 8]
(.force true [3, 4, 5, 5, 7, 8]
(.force false [1, 1, 2, 6, 30, 31]
(.force false [1, 1, 2, 30, 31, 32]
(.leaf true [3, 4, 5, 7, 7, 71]))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 2, 7, 8, 9]
(.force true [3, 3, 4, 5, 6, 28]
(.force true [3, 4, 5, 6, 28, 28]
(.leaf false [1, 2, 7, 7, 8, 49]))))
(.force true [3, 3, 4, 5, 6, 9]
(.force true [3, 4, 4, 5, 6, 9]
(.force false [1, 1, 2, 7, 8, 30]
(.force false [1, 1, 2, 7, 30, 31]
(.leaf true [3, 4, 5, 5, 6, 49]))))))
(.force true [3, 3, 4, 5, 6, 8]
(.force true [3, 4, 4, 5, 6, 8]
(.force true [3, 4, 5, 5, 6, 8]
(.force false [1, 1, 2, 7, 29, 30]
(.force false [1, 1, 2, 29, 30, 31]
(.leaf true [3, 4, 5, 6, 6, 70])))))))
(.force true [3, 3, 4, 5, 6, 7]
(.force true [3, 4, 4, 5, 6, 7]
(.force true [3, 4, 5, 5, 6, 7]
(.force false [1, 1, 2, 28, 29, 30]
(.force true [3, 3, 4, 5, 6, 91]
(.fork 8
(.force false [1, 1, 2, 28, 29, 8]
(.leaf true [3, 4, 4, 5, 6, 69]))
(.force true [4, 4, 5, 6, 7, 8]
(.force true [4, 5, 6, 6, 7, 8]
(.force true [4, 5, 6, 7, 7, 8]
(.leaf false [1, 2, 2, 34, 36, 37])))))))))))))))
(.fork 3
(.fork 4
(.fork 5
(.fork 6
(.force false [1, 1, 3, 4, 5, 6]
(.force false [1, 3, 3, 4, 5, 6]
(.force false [1, 3, 4, 4, 5, 6]
(.force false [1, 3, 4, 5, 5, 6]
(.force true [2, 2, 20, 22, 23, 24]
(.force true [2, 20, 20, 22, 23, 24]
(.leaf false [1, 3, 4, 5, 5, 93])))))))
(.fork 7
(.force false [1, 1, 3, 4, 5, 7]
(.force false [1, 3, 3, 4, 5, 7]
(.force false [1, 3, 4, 4, 5, 7]
(.force true [2, 2, 6, 21, 23, 24]
(.force true [2, 6, 21, 21, 23, 24]
(.leaf false [1, 3, 4, 4, 7, 78]))))))
(.fork 8
(.force false [1, 1, 3, 4, 5, 8]
(.force false [1, 3, 3, 4, 5, 8]
(.force false [1, 3, 4, 5, 5, 8]
(.force false [1, 3, 4, 5, 8, 8]
(.force true [2, 2, 6, 7, 22, 24]
(.force true [2, 6, 7, 7, 26, 29]
(.leaf false [1, 1, 3, 4, 5, 63])))))))
(.fork 9
(.force false [1, 1, 3, 4, 5, 9]
(.force false [1, 3, 4, 5, 9, 9]
(.force true [2, 2, 6, 7, 8, 23]
(.force true [2, 6, 7, 8, 8, 31]
(.leaf false [1, 1, 3, 4, 5, 48])))))
(.force true [2, 2, 6, 7, 8, 9]
(.force true [2, 6, 6, 7, 8, 9]
(.force false [1, 1, 3, 4, 5, 34]
(.force false [1, 3, 4, 4, 34, 38]
(.leaf true [6, 6, 7, 8, 9, 48])))))))))
(.fork 6
(.fork 7
(.force false [1, 1, 3, 4, 6, 7]
(.force false [1, 3, 3, 4, 6, 7]
(.force false [1, 3, 4, 4, 6, 7]
(.force true [2, 2, 5, 22, 24, 25]
(.force true [2, 5, 22, 22, 24, 25]
(.leaf false [1, 3, 4, 6, 6, 80]))))))
(.fork 8
(.force false [1, 1, 3, 4, 6, 8]
(.force false [1, 3, 3, 4, 6, 8]
(.force false [1, 3, 4, 6, 6, 8]
(.force false [1, 3, 4, 6, 8, 8]
(.force true [2, 2, 5, 7, 23, 25]
(.force true [2, 5, 7, 7, 28, 30]
(.leaf false [1, 1, 3, 4, 6, 64])))))))
(.fork 9
(.force false [1, 1, 3, 4, 6, 9]
(.force false [1, 3, 3, 4, 6, 9]
(.force true [2, 2, 5, 7, 8, 24]
(.force true [2, 2, 5, 7, 24, 26]
(.leaf false [1, 3, 4, 4, 6, 48])))))
(.force true [2, 2, 5, 7, 8, 9]
(.force true [2, 5, 5, 7, 8, 9]
(.force false [1, 1, 3, 4, 6, 33]
(.force false [1, 1, 3, 4, 33, 36]
(.leaf true [2, 5, 7, 8, 8, 48]))))))))
(.fork 7
(.fork 8
(.force false [1, 1, 3, 4, 7, 8]
(.force false [1, 3, 3, 4, 7, 8]
(.force true [2, 2, 5, 6, 24, 26]
(.force true [2, 5, 6, 24, 24, 26]
(.leaf false [1, 3, 4, 7, 7, 65])))))
(.fork 9
(.force false [1, 1, 3, 4, 7, 9]
(.force false [1, 3, 3, 4, 7, 9]
(.force true [2, 2, 5, 6, 8, 25]
(.force true [2, 2, 5, 6, 25, 27]
(.leaf false [1, 3, 4, 4, 7, 48])))))
(.force true [2, 2, 5, 6, 8, 9]
(.force true [2, 5, 6, 6, 8, 9]
(.force false [1, 1, 3, 4, 7, 32]
(.force false [1, 1, 3, 4, 32, 36]
(.leaf true [2, 5, 6, 8, 8, 48])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 3, 4, 8, 9]
(.force true [2, 2, 5, 6, 7, 26]
(.force true [2, 5, 6, 7, 26, 26]
(.leaf false [1, 3, 4, 8, 8, 48]))))
(.force true [2, 2, 5, 6, 7, 9]
(.force true [2, 5, 5, 6, 7, 9]
(.force false [1, 1, 3, 4, 8, 31]
(.force false [1, 1, 3, 4, 31, 34]
(.leaf true [2, 5, 6, 6, 7, 48]))))))
(.force true [2, 2, 5, 6, 7, 8]
(.force true [2, 5, 5, 6, 7, 8]
(.force true [2, 5, 6, 6, 7, 8]
(.force false [1, 1, 3, 4, 30, 33]
(.force false [1, 1, 4, 30, 33, 34]
(.leaf true [5, 5, 6, 7, 8, 72]))))))))))
(.fork 5
(.fork 6
(.fork 7
(.force false [1, 1, 3, 5, 6, 7]
(.force false [1, 3, 3, 5, 6, 7]
(.force false [1, 3, 5, 5, 6, 7]
(.force true [2, 2, 4, 23, 25, 27]
(.force true [2, 4, 23, 23, 25, 27]
(.leaf false [1, 3, 5, 6, 6, 83]))))))
(.fork 8
(.force false [1, 1, 3, 5, 6, 8]
(.force false [1, 3, 3, 5, 6, 8]
(.force false [1, 3, 5, 5, 6, 8]
(.force true [2, 2, 4, 7, 24, 26]
(.force true [2, 2, 4, 24, 26, 28]
(.leaf false [1, 3, 5, 6, 6, 65]))))))
(.fork 9
(.force false [1, 1, 3, 5, 6, 9]
(.force false [1, 3, 3, 5, 6, 9]
(.force true [2, 2, 4, 7, 8, 25]
(.force true [2, 2, 4, 8, 25, 27]
(.leaf false [1, 3, 5, 5, 6, 48])))))
(.force true [2, 2, 4, 7, 8, 9]
(.force true [2, 4, 4, 7, 8, 9]
(.force false [1, 1, 3, 5, 6, 32]
(.force false [1, 1, 3, 5, 32, 34]
(.leaf true [2, 4, 7, 7, 8, 48]))))))))
(.fork 7
(.fork 8
(.force false [1, 1, 3, 5, 7, 8]
(.force false [1, 3, 3, 5, 7, 8]
(.force true [2, 2, 4, 6, 25, 27]
(.force true [2, 4, 6, 25, 25, 27]
(.leaf false [1, 3, 5, 7, 7, 66])))))
(.fork 9
(.force false [1, 1, 3, 5, 7, 9]
(.force false [1, 3, 3, 5, 7, 9]
(.force false [1, 3, 5, 5, 7, 9]
(.force false [1, 3, 5, 7, 7, 9]
(.force true [2, 2, 4, 6, 8, 26]
(.force true [6, 8, 8, 28, 30, 32]
(.leaf false [1, 3, 5, 7, 48, 48])))))))
(.force true [2, 2, 4, 6, 8, 9]
(.force true [2, 4, 4, 6, 8, 9]
(.force false [1, 1, 3, 5, 7, 31]
(.force false [1, 1, 3, 5, 31, 33]
(.leaf true [2, 4, 6, 6, 8, 48])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 3, 5, 8, 9]
(.force false [1, 3, 3, 5, 8, 9]
(.force true [2, 2, 4, 6, 7, 27]
(.force true [2, 2, 4, 6, 27, 29]
(.leaf false [1, 3, 5, 5, 8, 48])))))
(.force true [2, 2, 4, 6, 7, 9]
(.force true [2, 4, 4, 6, 7, 9]
(.force false [1, 1, 3, 5, 8, 30]
(.force false [1, 3, 3, 5, 30, 32]
(.leaf true [2, 4, 6, 7, 7, 48]))))))
(.force true [2, 2, 4, 6, 7, 8]
(.force true [2, 4, 4, 6, 7, 8]
(.force true [2, 4, 6, 7, 7, 8]
(.force false [1, 1, 3, 5, 29, 31]
(.force false [1, 1, 3, 29, 31, 34]
(.leaf true [4, 4, 6, 7, 8, 70])))))))))
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 3, 6, 7, 8]
(.force false [1, 3, 3, 6, 7, 8]
(.force true [2, 2, 4, 5, 26, 28]
(.force true [2, 4, 5, 26, 26, 28]
(.leaf false [1, 3, 6, 7, 7, 67])))))
(.fork 9
(.force false [1, 1, 3, 6, 7, 9]
(.force false [1, 3, 3, 6, 7, 9]
(.force true [2, 2, 4, 5, 8, 27]
(.force true [2, 4, 4, 5, 27, 29]
(.leaf false [1, 3, 6, 6, 7, 48])))))
(.force true [2, 2, 4, 5, 8, 9]
(.force true [2, 4, 4, 5, 8, 9]
(.force false [1, 1, 3, 6, 7, 30]
(.force false [1, 3, 3, 6, 30, 32]
(.leaf true [2, 4, 5, 8, 8, 48])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 3, 6, 8, 9]
(.force true [2, 2, 4, 5, 7, 28]
(.force true [2, 4, 5, 7, 28, 28]
(.leaf false [1, 3, 6, 8, 8, 48]))))
(.force true [2, 2, 4, 5, 7, 9]
(.force true [2, 4, 4, 5, 7, 9]
(.force false [1, 1, 3, 6, 8, 29]
(.force false [1, 1, 3, 6, 29, 31]
(.leaf true [2, 4, 5, 5, 7, 48]))))))
(.force true [2, 2, 4, 5, 7, 8]
(.force true [2, 4, 4, 5, 7, 8]
(.force true [2, 4, 5, 5, 7, 8]
(.force false [1, 1, 3, 6, 28, 30]
(.force false [1, 1, 3, 28, 30, 31]
(.leaf true [2, 4, 5, 7, 7, 69]))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 3, 7, 8, 9]
(.force false [1, 3, 3, 7, 8, 9]
(.force true [2, 2, 4, 5, 6, 29]
(.force true [2, 2, 4, 6, 29, 31]
(.leaf false [1, 3, 7, 7, 8, 48])))))
(.force true [2, 2, 4, 5, 6, 9]
(.force true [2, 4, 4, 5, 6, 9]
(.force false [1, 1, 3, 7, 8, 28]
(.force false [1, 1, 3, 7, 28, 30]
(.leaf true [2, 4, 5, 5, 6, 48]))))))
(.force true [2, 2, 4, 5, 6, 8]
(.force true [2, 4, 4, 5, 6, 8]
(.force true [2, 4, 5, 5, 6, 8]
(.force false [1, 1, 3, 7, 27, 29]
(.force false [1, 1, 3, 27, 29, 30]
(.leaf true [2, 4, 5, 6, 6, 68])))))))
(.force true [2, 2, 4, 5, 6, 7]
(.force true [2, 4, 4, 5, 6, 7]
(.force true [2, 4, 5, 5, 6, 7]
(.force true [2, 4, 5, 6, 6, 7]
(.force false [1, 1, 3, 26, 28, 29]
(.force false [1, 3, 26, 26, 28, 30]
(.leaf true [4, 4, 5, 6, 7, 88])))))))))))
(.fork 4
(.fork 5
(.fork 6
(.fork 7
(.force false [1, 1, 4, 5, 6, 7]
(.force false [1, 4, 4, 5, 6, 7]
(.force false [1, 4, 5, 5, 6, 7]
(.force true [2, 2, 3, 24, 27, 28]
(.force true [2, 3, 24, 24, 27, 28]
(.leaf false [1, 4, 5, 6, 6, 86]))))))
(.fork 8
(.force false [1, 1, 4, 5, 6, 8]
(.force false [1, 4, 4, 5, 6, 8]
(.force false [1, 4, 5, 5, 6, 8]
(.force true [2, 2, 3, 7, 25, 28]
(.force true [2, 2, 3, 25, 28, 29]
(.leaf false [1, 4, 5, 6, 6, 67]))))))
(.fork 9
(.force false [1, 1, 4, 5, 6, 9]
(.force false [1, 4, 4, 5, 6, 9]
(.force true [2, 2, 3, 7, 8, 26]
(.force true [2, 2, 3, 7, 26, 29]
(.leaf false [1, 4, 5, 5, 6, 48])))))
(.force true [2, 2, 3, 7, 8, 9]
(.force true [2, 3, 3, 7, 8, 9]
(.force false [1, 1, 4, 5, 6, 31]
(.force false [1, 1, 4, 6, 31, 32]
(.leaf true [2, 3, 7, 7, 8, 48]))))))))
(.fork 7
(.fork 8
(.force false [1, 1, 4, 5, 7, 8]
(.force false [1, 4, 4, 5, 7, 8]
(.force true [2, 2, 3, 6, 26, 29]
(.force true [2, 3, 6, 26, 26, 29]
(.leaf false [1, 4, 5, 7, 7, 68])))))
(.fork 9
(.force false [1, 1, 4, 5, 7, 9]
(.force false [1, 4, 4, 5, 7, 9]
(.force true [2, 2, 3, 6, 8, 27]
(.force true [2, 2, 3, 6, 27, 30]
(.leaf false [1, 4, 5, 5, 7, 48])))))
(.force true [2, 2, 3, 6, 8, 9]
(.force true [2, 3, 3, 6, 8, 9]
(.force false [1, 1, 4, 5, 7, 30]
(.force false [1, 4, 4, 5, 30, 31]
(.leaf true [2, 3, 6, 8, 8, 48])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 4, 5, 8, 9]
(.force true [2, 2, 3, 6, 7, 28]
(.force true [2, 3, 6, 7, 28, 28]
(.leaf false [1, 4, 5, 8, 8, 48]))))
(.force true [2, 2, 3, 6, 7, 9]
(.force true [2, 3, 3, 6, 7, 9]
(.force false [1, 1, 4, 5, 8, 29]
(.force false [1, 4, 4, 5, 29, 30]
(.leaf true [2, 3, 6, 7, 7, 48]))))))
(.force true [2, 2, 3, 6, 7, 8]
(.force true [2, 3, 3, 6, 7, 8]
(.force false [1, 1, 4, 5, 28, 29]
(.force false [1, 4, 5, 28, 28, 29]
(.leaf true [3, 3, 6, 7, 8, 68]))))))))
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 4, 6, 7, 8]
(.force false [1, 4, 4, 6, 7, 8]
(.force true [2, 2, 3, 5, 27, 30]
(.force true [2, 3, 5, 27, 27, 30]
(.leaf false [1, 4, 6, 7, 7, 69])))))
(.fork 9
(.force false [1, 1, 4, 6, 7, 9]
(.force false [1, 4, 4, 6, 7, 9]
(.force true [2, 2, 3, 5, 8, 28]
(.force true [2, 3, 3, 5, 28, 31]
(.leaf false [1, 4, 6, 6, 7, 48])))))
(.force true [2, 2, 3, 5, 8, 9]
(.force true [2, 3, 3, 5, 8, 9]
(.force false [1, 1, 4, 6, 7, 29]
(.force false [1, 1, 4, 6, 29, 30]
(.leaf true [2, 3, 5, 5, 8, 48])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 4, 6, 8, 9]
(.force false [1, 4, 4, 6, 8, 9]
(.force true [2, 2, 3, 5, 7, 29]
(.force true [2, 2, 3, 5, 29, 32]
(.leaf false [1, 4, 6, 6, 8, 48])))))
(.force true [2, 2, 3, 5, 7, 9]
(.force true [2, 3, 3, 5, 7, 9]
(.force false [1, 1, 4, 6, 8, 28]
(.force false [1, 4, 4, 6, 28, 29]
(.leaf true [2, 3, 5, 7, 7, 48]))))))
(.force true [2, 2, 3, 5, 7, 8]
(.force true [2, 3, 3, 5, 7, 8]
(.force true [2, 3, 5, 5, 7, 8]
(.force false [1, 1, 4, 6, 27, 28]
(.force false [1, 1, 4, 27, 28, 30]
(.leaf true [2, 3, 5, 7, 7, 67]))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 4, 7, 8, 9]
(.force false [1, 4, 4, 7, 8, 9]
(.force true [2, 2, 3, 5, 6, 30]
(.force true [2, 2, 3, 5, 30, 33]
(.leaf false [1, 4, 7, 7, 8, 48])))))
(.force true [2, 2, 3, 5, 6, 9]
(.force true [2, 3, 3, 5, 6, 9]
(.force false [1, 1, 4, 7, 8, 27]
(.force false [1, 1, 4, 8, 27, 28]
(.leaf true [2, 3, 5, 5, 6, 48]))))))
(.force true [2, 2, 3, 5, 6, 8]
(.force true [2, 3, 3, 5, 6, 8]
(.force true [2, 3, 5, 5, 6, 8]
(.force false [1, 1, 4, 7, 26, 27]
(.force false [1, 1, 4, 26, 27, 29]
(.leaf true [2, 3, 5, 6, 6, 66])))))))
(.force true [2, 2, 3, 5, 6, 7]
(.force true [2, 3, 3, 5, 6, 7]
(.force true [2, 3, 5, 5, 6, 7]
(.force false [1, 1, 4, 25, 26, 28]
(.force false [1, 4, 25, 25, 26, 28]
(.leaf true [3, 3, 5, 6, 7, 85])))))))))
(.fork 5
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 5, 6, 7, 8]
(.force false [1, 5, 5, 6, 7, 8]
(.force true [2, 2, 3, 4, 28, 32]
(.force true [2, 3, 4, 28, 28, 32]
(.leaf false [1, 5, 6, 7, 7, 71])))))
(.fork 9
(.force false [1, 1, 5, 6, 7, 9]
(.force false [1, 5, 5, 6, 7, 9]
(.force true [2, 2, 3, 4, 8, 29]
(.force true [2, 2, 3, 4, 29, 33]
(.leaf false [1, 5, 6, 6, 7, 48])))))
(.force true [2, 2, 3, 4, 8, 9]
(.force true [2, 3, 4, 4, 8, 9]
(.force false [1, 1, 5, 6, 7, 28]
(.force false [1, 1, 6, 7, 28, 30]
(.leaf true [2, 3, 4, 8, 8, 48])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 5, 6, 8, 9]
(.force true [2, 2, 3, 4, 7, 30]
(.force true [2, 3, 4, 7, 30, 30]
(.leaf false [1, 5, 6, 8, 8, 48]))))
(.force true [2, 2, 3, 4, 7, 9]
(.force true [2, 3, 3, 4, 7, 9]
(.force false [1, 1, 5, 6, 8, 27]
(.force false [1, 1, 5, 6, 27, 28]
(.leaf true [2, 3, 4, 4, 7, 48]))))))
(.force true [2, 2, 3, 4, 7, 8]
(.force true [2, 3, 3, 4, 7, 8]
(.force true [2, 3, 4, 4, 7, 8]
(.force false [1, 1, 5, 6, 26, 27]
(.force false [1, 1, 6, 26, 27, 28]
(.leaf true [2, 3, 4, 7, 7, 66]))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 5, 7, 8, 9]
(.force true [2, 2, 3, 4, 6, 31]
(.force true [2, 3, 4, 6, 31, 31]
(.leaf false [1, 5, 7, 8, 8, 48]))))
(.force true [2, 2, 3, 4, 6, 9]
(.force true [2, 3, 3, 4, 6, 9]
(.force false [1, 1, 5, 7, 8, 26]
(.force false [1, 1, 5, 7, 26, 27]
(.leaf true [2, 3, 4, 4, 6, 48]))))))
(.force true [2, 2, 3, 4, 6, 8]
(.force true [2, 3, 3, 4, 6, 8]
(.force true [2, 3, 4, 4, 6, 8]
(.force false [1, 1, 5, 7, 25, 26]
(.force false [1, 1, 5, 25, 26, 27]
(.leaf true [2, 3, 3, 4, 8, 65])))))))
(.force true [2, 2, 3, 4, 6, 7]
(.force true [2, 3, 3, 4, 6, 7]
(.force true [2, 3, 4, 4, 6, 7]
(.force false [1, 1, 5, 24, 25, 26]
(.force false [1, 5, 24, 24, 25, 26]
(.leaf true [3, 3, 4, 6, 7, 82]))))))))
(.fork 6
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 6, 7, 8, 9]
(.force true [2, 2, 3, 4, 5, 32]
(.force true [2, 3, 4, 5, 32, 32]
(.leaf false [1, 6, 7, 8, 8, 48]))))
(.force true [2, 2, 3, 4, 5, 9]
(.force true [2, 3, 3, 4, 5, 9]
(.force false [1, 1, 6, 7, 8, 25]
(.force false [1, 1, 6, 7, 25, 26]
(.leaf true [2, 3, 4, 4, 5, 48]))))))
(.force true [2, 2, 3, 4, 5, 8]
(.force true [2, 3, 3, 4, 5, 8]
(.force true [2, 3, 4, 4, 5, 8]
(.force false [1, 1, 6, 7, 24, 25]
(.force false [1, 1, 6, 24, 25, 26]
(.leaf true [2, 3, 4, 5, 5, 64])))))))
(.force true [2, 2, 3, 4, 5, 7]
(.force true [2, 3, 3, 4, 5, 7]
(.force true [2, 3, 4, 4, 5, 7]
(.force true [2, 3, 4, 5, 5, 7]
(.force false [1, 1, 6, 23, 24, 25]
(.force false [1, 1, 23, 24, 25, 26]
(.leaf true [2, 3, 4, 4, 7, 80]))))))))
(.force true [2, 2, 3, 4, 5, 6]
(.force true [2, 3, 3, 4, 5, 6]
(.force true [2, 3, 4, 4, 5, 6]
(.force true [2, 3, 4, 5, 5, 6]
(.force false [1, 1, 22, 23, 24, 25]
(.force false [1, 22, 22, 23, 24, 25]
(.leaf true [3, 3, 4, 5, 6, 96]))))))))))))

theorem case56 : Forces false 6 5 (N 6 5) :=
  certified witness (by decide +kernel)
#print axioms case56
end Schur
