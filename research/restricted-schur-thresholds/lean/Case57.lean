import Checker
namespace Schur
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
private def witness : Tree :=
(.fork 2
(.fork 3
(.fork 4
(.fork 5
(.force false [1, 1, 1, 2, 3, 4, 5]
(.force false [1, 1, 2, 2, 3, 4, 5]
(.force false [1, 2, 2, 2, 3, 4, 5]
(.force false [1, 2, 2, 3, 3, 4, 5]
(.force false [1, 2, 3, 3, 3, 4, 5]
(.force false [1, 2, 3, 3, 4, 4, 5]
(.force true [17, 17, 17, 18, 19, 20, 21]
(.force true [18, 19, 20, 20, 21, 21, 22]
(.leaf false [1, 1, 1, 2, 3, 4, 129])))))))))
(.fork 6
(.force false [1, 1, 1, 2, 3, 4, 6]
(.force false [1, 1, 2, 2, 3, 4, 6]
(.force false [1, 2, 2, 2, 3, 4, 6]
(.force false [1, 2, 2, 3, 3, 4, 6]
(.force false [1, 2, 3, 3, 3, 4, 6]
(.force false [1, 2, 3, 3, 4, 4, 6]
(.force false [1, 2, 3, 4, 4, 4, 6]
(.force true [5, 5, 5, 18, 19, 20, 21]
(.force true [5, 5, 5, 21, 22, 23, 24]
(.leaf false [1, 1, 1, 2, 3, 4, 93]))))))))))
(.fork 7
(.force false [1, 1, 1, 2, 3, 4, 7]
(.force false [1, 1, 2, 2, 3, 4, 7]
(.force false [1, 2, 2, 2, 3, 4, 7]
(.force false [1, 2, 2, 3, 3, 4, 7]
(.force false [1, 2, 3, 3, 3, 4, 7]
(.force false [1, 2, 3, 4, 4, 4, 7]
(.force true [5, 5, 5, 6, 19, 20, 21]
(.force true [5, 6, 6, 6, 22, 23, 25]
(.leaf false [1, 1, 1, 2, 3, 4, 81])))))))))
(.fork 8
(.force false [1, 1, 1, 2, 3, 4, 8]
(.force false [1, 1, 2, 2, 3, 4, 8]
(.force false [1, 2, 3, 3, 3, 4, 8]
(.force false [1, 2, 3, 3, 4, 4, 8]
(.force true [5, 5, 5, 6, 7, 20, 21]
(.force true [5, 6, 7, 7, 7, 24, 25]
(.leaf false [1, 1, 1, 2, 3, 4, 69])))))))
(.fork 9
(.force false [1, 1, 1, 2, 3, 4, 9]
(.force false [1, 2, 3, 4, 4, 4, 9]
(.force true [5, 5, 5, 6, 7, 8, 21]
(.force true [5, 6, 7, 8, 8, 8, 27]
(.leaf false [1, 1, 1, 2, 3, 4, 57])))))
(.force true [5, 5, 5, 6, 7, 8, 9]
(.force true [5, 5, 6, 6, 7, 8, 9]
(.force false [1, 1, 1, 2, 3, 4, 45]
(.force false [1, 1, 1, 2, 3, 45, 46]
(.leaf true [5, 6, 7, 8, 8, 8, 57]))))))))))
(.fork 5
(.fork 6
(.force false [1, 1, 1, 2, 3, 5, 6]
(.force false [1, 1, 2, 2, 3, 5, 6]
(.force false [1, 2, 2, 2, 3, 5, 6]
(.force false [1, 2, 2, 3, 3, 5, 6]
(.force false [1, 2, 3, 3, 3, 5, 6]
(.force false [1, 2, 2, 3, 5, 5, 6]
(.force false [1, 2, 3, 5, 5, 5, 6]
(.force true [4, 4, 4, 19, 20, 21, 22]
(.force true [4, 4, 4, 21, 23, 24, 27]
(.leaf false [1, 1, 1, 2, 3, 5, 94]))))))))))
(.fork 7
(.force false [1, 1, 1, 2, 3, 5, 7]
(.force false [1, 1, 2, 2, 3, 5, 7]
(.force false [1, 2, 2, 2, 3, 5, 7]
(.force false [1, 2, 2, 3, 3, 5, 7]
(.force false [1, 2, 3, 3, 3, 5, 7]
(.force false [1, 2, 2, 3, 5, 5, 7]
(.force true [4, 4, 4, 6, 20, 21, 22]
(.force true [4, 6, 6, 6, 23, 24, 25]
(.leaf false [1, 1, 1, 2, 3, 5, 81])))))))))
(.fork 8
(.force false [1, 1, 1, 2, 3, 5, 8]
(.force false [1, 1, 2, 2, 3, 5, 8]
(.force false [1, 2, 2, 3, 3, 5, 8]
(.force false [1, 2, 2, 3, 5, 5, 8]
(.force true [4, 4, 4, 6, 7, 21, 22]
(.force true [4, 6, 7, 7, 7, 24, 26]
(.leaf false [1, 1, 1, 2, 3, 5, 68])))))))
(.fork 9
(.force false [1, 1, 1, 2, 3, 5, 9]
(.force false [1, 2, 2, 3, 5, 5, 9]
(.force true [4, 4, 4, 6, 7, 8, 22]
(.force true [4, 6, 7, 8, 8, 8, 27]
(.leaf false [1, 1, 1, 2, 3, 5, 55])))))
(.force true [4, 4, 4, 6, 7, 8, 9]
(.force true [4, 4, 6, 6, 7, 8, 9]
(.force false [1, 1, 1, 2, 3, 5, 42]
(.force false [1, 1, 1, 2, 3, 42, 44]
(.leaf true [4, 6, 7, 7, 7, 8, 55])))))))))
(.fork 6
(.fork 7
(.force false [1, 1, 1, 2, 3, 6, 7]
(.force false [1, 1, 2, 2, 3, 6, 7]
(.force false [1, 2, 2, 2, 3, 6, 7]
(.force false [1, 2, 3, 3, 3, 6, 7]
(.force false [1, 1, 2, 3, 6, 6, 7]
(.force false [1, 2, 2, 3, 6, 6, 7]
(.force true [4, 4, 4, 5, 21, 22, 23]
(.force true [4, 5, 5, 5, 25, 26, 27]
(.leaf false [1, 1, 1, 2, 3, 6, 83])))))))))
(.fork 8
(.force false [1, 1, 1, 2, 3, 6, 8]
(.force false [1, 1, 2, 2, 3, 6, 8]
(.force false [1, 2, 3, 3, 3, 6, 8]
(.force false [1, 1, 2, 3, 6, 6, 8]
(.force true [4, 4, 4, 5, 7, 22, 23]
(.force true [4, 5, 7, 7, 7, 26, 27]
(.leaf false [1, 1, 1, 2, 3, 6, 69])))))))
(.fork 9
(.force false [1, 1, 1, 2, 3, 6, 9]
(.force false [1, 2, 2, 3, 6, 6, 9]
(.force true [4, 4, 4, 5, 7, 8, 23]
(.force true [4, 5, 7, 8, 8, 8, 29]
(.leaf false [1, 1, 1, 2, 3, 6, 55])))))
(.force true [4, 4, 4, 5, 7, 8, 9]
(.force true [4, 4, 5, 5, 7, 8, 9]
(.force false [1, 1, 1, 2, 3, 6, 41]
(.force false [1, 1, 1, 2, 3, 41, 42]
(.leaf true [4, 5, 5, 7, 7, 8, 55]))))))))
(.fork 7
(.fork 8
(.force false [1, 1, 1, 2, 3, 7, 8]
(.force false [1, 1, 2, 2, 3, 7, 8]
(.force false [1, 1, 2, 3, 7, 7, 8]
(.force false [1, 2, 2, 3, 7, 7, 8]
(.force true [4, 4, 4, 5, 6, 23, 24]
(.force true [4, 5, 5, 6, 6, 29, 30]
(.leaf false [1, 1, 1, 2, 3, 7, 70])))))))
(.fork 9
(.force false [1, 1, 1, 2, 3, 7, 9]
(.force false [1, 2, 2, 3, 7, 7, 9]
(.force true [4, 4, 4, 5, 6, 8, 24]
(.force true [4, 5, 6, 8, 8, 8, 31]
(.leaf false [1, 1, 1, 2, 3, 7, 55])))))
(.force true [4, 4, 4, 5, 6, 8, 9]
(.force true [4, 4, 5, 5, 6, 8, 9]
(.force false [1, 1, 1, 2, 3, 7, 40]
(.force false [1, 1, 1, 2, 3, 40, 41]
(.leaf true [4, 5, 5, 6, 6, 8, 55])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 2, 3, 8, 9]
(.force false [1, 2, 3, 8, 8, 8, 9]
(.force true [4, 4, 4, 5, 6, 7, 25]
(.force true [4, 5, 5, 5, 6, 7, 39]
(.leaf false [1, 1, 1, 2, 3, 8, 55])))))
(.force true [4, 4, 4, 5, 6, 7, 9]
(.force true [4, 4, 5, 5, 6, 7, 9]
(.force false [1, 1, 1, 2, 3, 8, 39]
(.force false [1, 1, 1, 2, 3, 39, 40]
(.leaf true [4, 5, 5, 5, 6, 7, 55]))))))
(.force true [4, 4, 4, 5, 6, 7, 8]
(.force true [4, 4, 5, 5, 6, 7, 8]
(.force false [1, 1, 1, 2, 3, 38, 39]
(.force false [1, 1, 2, 3, 38, 38, 39]
(.leaf true [5, 5, 6, 6, 7, 8, 85]))))))))))
(.fork 4
(.fork 5
(.fork 6
(.force false [1, 1, 1, 2, 4, 5, 6]
(.force false [1, 1, 2, 2, 4, 5, 6]
(.force false [1, 2, 2, 2, 4, 5, 6]
(.force false [1, 1, 2, 4, 4, 5, 6]
(.force false [1, 2, 2, 4, 4, 5, 6]
(.force false [1, 2, 4, 4, 4, 5, 6]
(.force false [1, 2, 4, 4, 5, 5, 6]
(.force true [3, 3, 3, 20, 21, 22, 23]
(.force true [3, 3, 3, 23, 24, 26, 27]
(.leaf false [1, 1, 1, 2, 4, 5, 95]))))))))))
(.fork 7
(.force false [1, 1, 1, 2, 4, 5, 7]
(.force false [1, 1, 2, 2, 4, 5, 7]
(.force false [1, 2, 2, 2, 4, 5, 7]
(.force false [1, 1, 2, 4, 4, 5, 7]
(.force false [1, 2, 4, 4, 4, 5, 7]
(.force true [3, 3, 3, 6, 21, 22, 23]
(.force true [3, 6, 6, 6, 23, 24, 27]
(.leaf false [1, 1, 1, 2, 4, 5, 81]))))))))
(.fork 8
(.force false [1, 1, 1, 2, 4, 5, 8]
(.force false [1, 1, 2, 2, 4, 5, 8]
(.force false [1, 1, 2, 4, 4, 5, 8]
(.force false [1, 2, 2, 4, 4, 5, 8]
(.force true [3, 3, 3, 6, 7, 22, 23]
(.force true [3, 6, 7, 7, 7, 25, 26]
(.leaf false [1, 1, 1, 2, 4, 5, 67])))))))
(.fork 9
(.force false [1, 1, 1, 2, 4, 5, 9]
(.force false [1, 2, 2, 4, 4, 5, 9]
(.force true [3, 3, 3, 6, 7, 8, 23]
(.force true [3, 6, 7, 8, 8, 8, 27]
(.leaf false [1, 1, 1, 2, 4, 5, 53])))))
(.force true [3, 3, 3, 6, 7, 8, 9]
(.force true [3, 3, 6, 6, 7, 8, 9]
(.force false [1, 1, 1, 2, 4, 5, 39]
(.force false [1, 1, 1, 2, 4, 39, 42]
(.leaf true [3, 6, 6, 7, 7, 8, 53])))))))))
(.fork 6
(.fork 7
(.force false [1, 1, 1, 2, 4, 6, 7]
(.force false [1, 1, 2, 2, 4, 6, 7]
(.force false [1, 2, 2, 2, 4, 6, 7]
(.force false [1, 1, 2, 4, 4, 6, 7]
(.force false [1, 2, 4, 4, 4, 6, 7]
(.force false [1, 1, 2, 4, 6, 6, 7]
(.force true [3, 3, 3, 5, 22, 23, 24]
(.force true [3, 5, 5, 5, 25, 28, 27]
(.leaf false [1, 1, 1, 2, 4, 6, 83])))))))))
(.fork 8
(.force false [1, 1, 1, 2, 4, 6, 8]
(.force false [1, 1, 2, 2, 4, 6, 8]
(.force false [1, 2, 2, 2, 4, 6, 8]
(.force false [1, 2, 4, 4, 4, 6, 8]
(.force true [3, 3, 3, 5, 7, 23, 24]
(.force true [3, 5, 7, 7, 7, 25, 29]
(.leaf false [1, 1, 1, 2, 4, 6, 68])))))))
(.fork 9
(.force false [1, 1, 1, 2, 4, 6, 9]
(.force false [1, 2, 4, 4, 4, 6, 9]
(.force true [3, 3, 3, 5, 7, 8, 24]
(.force true [3, 5, 7, 7, 8, 8, 30]
(.leaf false [1, 1, 1, 2, 4, 6, 53])))))
(.force true [3, 3, 3, 5, 7, 8, 9]
(.force true [3, 3, 5, 5, 7, 8, 9]
(.force false [1, 1, 1, 2, 4, 6, 38]
(.force false [1, 1, 2, 2, 4, 38, 40]
(.leaf true [3, 5, 5, 7, 7, 8, 53]))))))))
(.fork 7
(.fork 8
(.force false [1, 1, 1, 2, 4, 7, 8]
(.force false [1, 1, 2, 2, 4, 7, 8]
(.force false [1, 2, 2, 4, 4, 7, 8]
(.force false [1, 2, 2, 4, 7, 7, 8]
(.force true [3, 3, 3, 5, 6, 24, 25]
(.force true [3, 5, 6, 6, 6, 28, 31]
(.leaf false [1, 1, 1, 2, 4, 7, 69])))))))
(.fork 9
(.force false [1, 1, 1, 2, 4, 7, 9]
(.force false [1, 2, 4, 4, 4, 7, 9]
(.force true [3, 3, 3, 5, 6, 8, 25]
(.force true [3, 5, 6, 8, 8, 8, 31]
(.leaf false [1, 1, 1, 2, 4, 7, 53])))))
(.force true [3, 3, 3, 5, 6, 8, 9]
(.force true [3, 3, 5, 5, 6, 8, 9]
(.force false [1, 1, 1, 2, 4, 7, 37]
(.force false [1, 1, 1, 2, 4, 37, 39]
(.leaf true [3, 5, 5, 5, 6, 8, 53])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 2, 4, 8, 9]
(.force false [1, 2, 4, 4, 8, 8, 9]
(.force true [3, 3, 3, 5, 6, 7, 26]
(.force true [3, 5, 6, 6, 7, 7, 36]
(.leaf false [1, 1, 1, 2, 4, 8, 53])))))
(.force true [3, 3, 3, 5, 6, 7, 9]
(.force true [3, 3, 5, 5, 6, 7, 9]
(.force false [1, 1, 1, 2, 4, 8, 36]
(.force false [1, 1, 2, 2, 4, 36, 38]
(.leaf true [3, 5, 5, 5, 6, 7, 53]))))))
(.force true [3, 3, 3, 5, 6, 7, 8]
(.force true [3, 3, 5, 5, 6, 7, 8]
(.force false [1, 1, 1, 2, 4, 35, 37]
(.force false [1, 1, 2, 4, 35, 35, 37]
(.leaf true [3, 5, 6, 6, 7, 7, 81])))))))))
(.fork 5
(.fork 6
(.fork 7
(.force false [1, 1, 1, 2, 5, 6, 7]
(.force false [1, 1, 2, 2, 5, 6, 7]
(.force false [1, 2, 2, 2, 5, 6, 7]
(.force false [1, 1, 2, 5, 5, 6, 7]
(.force false [1, 2, 2, 5, 5, 6, 7]
(.force false [1, 2, 5, 5, 5, 6, 7]
(.force true [3, 3, 3, 4, 23, 24, 25]
(.force true [3, 4, 4, 4, 27, 28, 31]
(.leaf false [1, 1, 1, 2, 5, 6, 85])))))))))
(.fork 8
(.force false [1, 1, 1, 2, 5, 6, 8]
(.force false [1, 1, 2, 2, 5, 6, 8]
(.force false [1, 1, 2, 5, 5, 6, 8]
(.force false [1, 2, 2, 5, 5, 6, 8]
(.force true [3, 3, 3, 4, 7, 24, 25]
(.force true [3, 4, 7, 7, 7, 28, 29]
(.leaf false [1, 1, 1, 2, 5, 6, 69])))))))
(.fork 9
(.force false [1, 1, 1, 2, 5, 6, 9]
(.force false [1, 2, 5, 5, 5, 6, 9]
(.force true [3, 3, 3, 4, 7, 8, 25]
(.force true [3, 4, 7, 7, 7, 8, 33]
(.leaf false [1, 1, 1, 2, 5, 6, 53])))))
(.force true [3, 3, 3, 4, 7, 8, 9]
(.force true [3, 3, 4, 4, 7, 8, 9]
(.force false [1, 1, 1, 2, 5, 6, 37]
(.force false [1, 1, 1, 2, 5, 37, 38]
(.leaf true [3, 3, 4, 7, 7, 8, 53]))))))))
(.fork 7
(.fork 8
(.force false [1, 1, 1, 2, 5, 7, 8]
(.force false [1, 1, 2, 2, 5, 7, 8]
(.force false [1, 1, 2, 5, 5, 7, 8]
(.force false [1, 2, 5, 5, 5, 7, 8]
(.force true [3, 3, 3, 4, 6, 25, 26]
(.force true [3, 4, 6, 6, 6, 29, 33]
(.leaf false [1, 1, 1, 2, 5, 7, 70])))))))
(.fork 9
(.force false [1, 1, 1, 2, 5, 7, 9]
(.force false [1, 2, 2, 5, 7, 7, 9]
(.force true [3, 3, 3, 4, 6, 8, 26]
(.force true [3, 4, 6, 8, 8, 8, 33]
(.leaf false [1, 1, 1, 2, 5, 7, 53])))))
(.force true [3, 3, 3, 4, 6, 8, 9]
(.force true [3, 3, 4, 4, 6, 8, 9]
(.force false [1, 1, 1, 2, 5, 7, 36]
(.force false [1, 1, 1, 2, 5, 36, 37]
(.leaf true [3, 3, 4, 6, 6, 8, 53])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 2, 5, 8, 9]
(.force false [1, 2, 5, 5, 8, 8, 9]
(.force true [3, 3, 3, 4, 6, 7, 27]
(.force true [3, 4, 6, 6, 7, 7, 38]
(.leaf false [1, 1, 1, 2, 5, 8, 53])))))
(.force true [3, 3, 3, 4, 6, 7, 9]
(.force true [3, 4, 6, 7, 9, 9, 9]
(.force false [1, 1, 1, 2, 5, 8, 35]
(.force false [1, 2, 5, 8, 8, 8, 47]
(.leaf true [3, 3, 3, 4, 6, 7, 53]))))))
(.force true [3, 3, 3, 4, 6, 7, 8]
(.force true [3, 3, 4, 4, 6, 7, 8]
(.force true [3, 4, 6, 7, 7, 8, 8]
(.force true [3, 4, 6, 7, 8, 8, 8]
(.force false [1, 1, 1, 2, 5, 34, 35]
(.force false [1, 2, 5, 5, 5, 43, 44]
(.leaf true [3, 3, 3, 4, 6, 7, 79]))))))))))
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 1, 2, 6, 7, 8]
(.force false [1, 1, 2, 2, 6, 7, 8]
(.force false [1, 1, 2, 6, 6, 7, 8]
(.force false [1, 2, 6, 6, 6, 7, 8]
(.force true [3, 3, 3, 4, 5, 26, 27]
(.force true [3, 4, 5, 5, 5, 31, 36]
(.leaf false [1, 1, 1, 2, 6, 7, 71])))))))
(.fork 9
(.force false [1, 1, 1, 2, 6, 7, 9]
(.force false [1, 2, 6, 6, 7, 7, 9]
(.force true [3, 3, 3, 4, 5, 8, 27]
(.force true [3, 4, 5, 5, 8, 8, 38]
(.leaf false [1, 1, 1, 2, 6, 7, 53])))))
(.force true [3, 3, 3, 4, 5, 8, 9]
(.force true [3, 3, 4, 4, 5, 8, 9]
(.force false [1, 1, 1, 2, 6, 7, 35]
(.force false [1, 1, 1, 2, 6, 35, 36]
(.leaf true [3, 4, 4, 5, 5, 8, 53])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 2, 6, 8, 9]
(.force false [1, 2, 6, 8, 8, 8, 9]
(.force true [3, 3, 3, 4, 5, 7, 28]
(.force true [3, 4, 4, 5, 7, 7, 42]
(.leaf false [1, 1, 1, 2, 6, 8, 53])))))
(.force true [3, 3, 3, 4, 5, 7, 9]
(.force true [3, 4, 5, 7, 9, 9, 9]
(.force false [1, 1, 1, 2, 6, 8, 34]
(.force false [1, 2, 6, 8, 8, 8, 46]
(.leaf true [3, 3, 4, 4, 5, 7, 53]))))))
(.force true [3, 3, 3, 4, 5, 7, 8]
(.force true [3, 3, 4, 4, 5, 7, 8]
(.force true [3, 4, 5, 5, 7, 8, 8]
(.force true [3, 4, 5, 7, 7, 8, 8]
(.force false [1, 1, 1, 2, 6, 33, 34]
(.force false [1, 2, 6, 6, 6, 40, 42]
(.leaf true [3, 3, 3, 4, 5, 7, 78])))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 1, 2, 7, 8, 9]
(.force false [1, 2, 7, 8, 8, 8, 9]
(.force true [3, 3, 3, 4, 5, 6, 29]
(.force true [3, 4, 5, 6, 6, 6, 43]
(.leaf false [1, 1, 1, 2, 7, 8, 53])))))
(.force true [3, 3, 3, 4, 5, 6, 9]
(.force true [3, 4, 5, 6, 9, 9, 9]
(.force false [1, 1, 1, 2, 7, 8, 33]
(.force false [1, 2, 7, 7, 7, 8, 45]
(.leaf true [3, 3, 3, 4, 5, 6, 53]))))))
(.force true [3, 3, 3, 4, 5, 6, 8]
(.force true [3, 3, 4, 4, 5, 6, 8]
(.force true [3, 4, 5, 6, 6, 6, 8]
(.force true [3, 4, 5, 5, 6, 8, 8]
(.force false [1, 1, 1, 2, 7, 32, 33]
(.force false [1, 2, 7, 7, 7, 38, 39]
(.leaf true [3, 3, 3, 4, 5, 6, 77]))))))))
(.force true [3, 3, 3, 4, 5, 6, 7]
(.force true [3, 3, 4, 4, 5, 6, 7]
(.force true [3, 4, 4, 4, 5, 6, 7]
(.force false [1, 1, 1, 2, 31, 32, 33]
(.force false [1, 1, 2, 31, 31, 32, 33]
(.leaf true [3, 4, 5, 6, 6, 6, 101])))))))))))
(.fork 3
(.fork 4
(.fork 5
(.fork 6
(.force false [1, 1, 1, 3, 4, 5, 6]
(.force false [1, 1, 3, 3, 4, 5, 6]
(.force false [1, 3, 3, 3, 4, 5, 6]
(.force false [1, 1, 3, 4, 4, 5, 6]
(.force false [1, 3, 3, 4, 4, 5, 6]
(.force false [1, 3, 4, 4, 5, 5, 6]
(.force false [1, 3, 4, 5, 5, 5, 6]
(.force true [2, 2, 2, 21, 23, 25, 24]
(.force true [2, 2, 2, 25, 26, 28, 29]
(.leaf false [1, 1, 1, 3, 4, 5, 99]))))))))))
(.fork 7
(.force false [1, 1, 1, 3, 4, 5, 7]
(.force false [1, 1, 3, 3, 4, 5, 7]
(.force false [1, 3, 3, 3, 4, 5, 7]
(.force false [1, 1, 3, 4, 4, 5, 7]
(.force false [1, 3, 4, 4, 4, 5, 7]
(.force true [2, 2, 2, 6, 22, 24, 26]
(.force true [2, 6, 6, 6, 26, 25, 28]
(.leaf false [1, 1, 1, 3, 4, 5, 84]))))))))
(.fork 8
(.force false [1, 1, 1, 3, 4, 5, 8]
(.force false [1, 1, 3, 3, 4, 5, 8]
(.force false [1, 3, 3, 3, 4, 5, 8]
(.force false [1, 1, 3, 4, 4, 5, 8]
(.force true [2, 2, 2, 6, 7, 23, 25]
(.force true [2, 6, 7, 7, 7, 27, 26]
(.leaf false [1, 1, 1, 3, 4, 5, 67])))))))
(.fork 9
(.force false [1, 1, 1, 3, 4, 5, 9]
(.force false [1, 3, 3, 3, 4, 5, 9]
(.force true [2, 2, 2, 6, 7, 8, 24]
(.force true [2, 6, 7, 7, 8, 8, 28]
(.leaf false [1, 1, 1, 3, 4, 5, 51])))))
(.force true [2, 2, 2, 6, 7, 8, 9]
(.force false [1, 1, 1, 3, 4, 5, 36]
(.force false [1, 1, 3, 4, 5, 36, 36]
(.leaf true [2, 6, 6, 6, 7, 8, 51]))))))))
(.fork 6
(.fork 7
(.force false [1, 1, 1, 3, 4, 6, 7]
(.force false [1, 1, 3, 3, 4, 6, 7]
(.force false [1, 3, 3, 3, 4, 6, 7]
(.force false [1, 3, 3, 4, 4, 6, 7]
(.force false [1, 3, 3, 4, 6, 6, 7]
(.force true [2, 2, 2, 5, 23, 25, 27]
(.force true [2, 5, 5, 5, 27, 28, 30]
(.leaf false [1, 1, 1, 3, 4, 6, 86]))))))))
(.fork 8
(.force false [1, 1, 1, 3, 4, 6, 8]
(.force false [1, 1, 3, 3, 4, 6, 8]
(.force false [1, 1, 3, 4, 4, 6, 8]
(.force false [1, 3, 3, 4, 4, 6, 8]
(.force true [2, 2, 2, 5, 7, 24, 26]
(.force true [2, 5, 7, 7, 7, 27, 29]
(.leaf false [1, 1, 1, 3, 4, 6, 68])))))))
(.fork 9
(.force false [1, 1, 1, 3, 4, 6, 9]
(.force false [1, 3, 3, 3, 4, 6, 9]
(.force true [2, 2, 2, 5, 7, 8, 25]
(.force true [2, 5, 7, 8, 8, 8, 29]
(.leaf false [1, 1, 1, 3, 4, 6, 51])))))
(.force true [2, 2, 2, 5, 7, 8, 9]
(.force true [2, 2, 5, 5, 7, 8, 9]
(.force false [1, 1, 1, 3, 4, 6, 35]
(.force false [1, 1, 1, 3, 4, 35, 38]
(.leaf true [2, 5, 5, 5, 7, 8, 51]))))))))
(.fork 7
(.fork 8
(.force false [1, 1, 1, 3, 4, 7, 8]
(.force false [1, 1, 3, 3, 4, 7, 8]
(.force false [1, 3, 3, 4, 4, 7, 8]
(.force false [1, 3, 4, 4, 4, 7, 8]
(.force true [2, 2, 2, 5, 6, 25, 27]
(.force true [2, 5, 6, 6, 6, 30, 31]
(.leaf false [1, 1, 1, 3, 4, 7, 69])))))))
(.fork 9
(.force false [1, 1, 1, 3, 4, 7, 9]
(.force false [1, 3, 3, 4, 4, 7, 9]
(.force true [2, 2, 2, 5, 6, 8, 26]
(.force true [2, 5, 6, 8, 8, 8, 31]
(.leaf false [1, 1, 1, 3, 4, 7, 51])))))
(.force true [2, 2, 2, 5, 6, 8, 9]
(.force true [2, 5, 6, 8, 8, 9, 9]
(.force false [1, 1, 1, 3, 4, 7, 34]
(.force false [1, 3, 4, 7, 7, 7, 47]
(.leaf true [2, 2, 2, 5, 6, 8, 51])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 3, 4, 8, 9]
(.force false [1, 3, 3, 4, 8, 8, 9]
(.force true [2, 2, 2, 5, 6, 7, 27]
(.force true [2, 5, 6, 6, 7, 7, 36]
(.leaf false [1, 1, 1, 3, 4, 8, 51])))))
(.force true [2, 2, 2, 5, 6, 7, 9]
(.force true [2, 5, 6, 7, 7, 7, 9]
(.force false [1, 1, 1, 3, 4, 8, 33]
(.force false [1, 3, 4, 8, 8, 8, 43]
(.leaf true [2, 2, 2, 5, 6, 7, 51]))))))
(.force true [2, 2, 2, 5, 6, 7, 8]
(.force true [2, 2, 5, 5, 6, 7, 8]
(.force true [2, 5, 6, 7, 7, 7, 8]
(.force true [2, 5, 6, 7, 7, 8, 8]
(.force false [1, 1, 1, 3, 4, 32, 35]
(.force false [1, 3, 4, 4, 4, 42, 43]
(.leaf true [2, 2, 2, 5, 6, 7, 77])))))))))))
(.fork 5
(.fork 6
(.fork 7
(.force false [1, 1, 1, 3, 5, 6, 7]
(.force false [1, 1, 3, 3, 5, 6, 7]
(.force false [1, 3, 3, 3, 5, 6, 7]
(.force false [1, 3, 3, 5, 5, 6, 7]
(.force false [1, 3, 5, 5, 5, 6, 7]
(.force false [1, 1, 3, 5, 6, 6, 7]
(.force true [2, 2, 2, 4, 24, 26, 28]
(.force true [2, 4, 4, 4, 30, 32, 29]
(.leaf false [1, 1, 1, 3, 5, 6, 88])))))))))
(.fork 8
(.force false [1, 1, 1, 3, 5, 6, 8]
(.force false [1, 1, 3, 3, 5, 6, 8]
(.force false [1, 3, 3, 3, 5, 6, 8]
(.force false [1, 3, 5, 5, 5, 6, 8]
(.force true [2, 2, 2, 4, 7, 25, 27]
(.force true [2, 4, 4, 7, 7, 29, 33]
(.leaf false [1, 1, 1, 3, 5, 6, 69])))))))
(.fork 9
(.force false [1, 1, 1, 3, 5, 6, 9]
(.force false [1, 3, 3, 5, 5, 6, 9]
(.force true [2, 2, 2, 4, 7, 8, 26]
(.force true [2, 4, 7, 7, 8, 8, 32]
(.leaf false [1, 1, 1, 3, 5, 6, 51])))))
(.force true [2, 2, 2, 4, 7, 8, 9]
(.force true [2, 2, 4, 4, 7, 8, 9]
(.force false [1, 1, 1, 3, 5, 6, 34]
(.force false [1, 1, 1, 3, 5, 34, 36]
(.leaf true [2, 2, 4, 7, 7, 8, 51]))))))))
(.fork 7
(.fork 8
(.force false [1, 1, 1, 3, 5, 7, 8]
(.force false [1, 1, 3, 3, 5, 7, 8]
(.force false [1, 3, 3, 3, 5, 7, 8]
(.force false [1, 3, 5, 5, 5, 7, 8]
(.force true [2, 2, 2, 4, 6, 26, 28]
(.force true [2, 4, 6, 6, 6, 30, 34]
(.leaf false [1, 1, 1, 3, 5, 7, 70])))))))
(.fork 9
(.force false [1, 1, 1, 3, 5, 7, 9]
(.force false [1, 3, 3, 5, 5, 7, 9]
(.force true [2, 2, 2, 4, 6, 8, 27]
(.force true [2, 4, 6, 8, 8, 8, 33]
(.leaf false [1, 1, 1, 3, 5, 7, 51])))))
(.force true [2, 2, 2, 4, 6, 8, 9]
(.force true [2, 4, 6, 8, 8, 8, 9]
(.force false [1, 1, 1, 3, 5, 7, 33]
(.force false [1, 3, 5, 7, 7, 7, 45]
(.leaf true [2, 2, 2, 4, 6, 8, 51])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 3, 5, 8, 9]
(.force false [1, 3, 3, 5, 8, 8, 9]
(.force true [2, 2, 2, 4, 6, 7, 28]
(.force true [2, 4, 6, 7, 7, 7, 37]
(.leaf false [1, 1, 1, 3, 5, 8, 51])))))
(.force true [2, 2, 2, 4, 6, 7, 9]
(.force true [2, 4, 6, 6, 7, 7, 9]
(.force false [1, 1, 1, 3, 5, 8, 32]
(.force false [1, 3, 5, 8, 8, 8, 41]
(.leaf true [2, 2, 2, 4, 6, 7, 51]))))))
(.force true [2, 2, 2, 4, 6, 7, 8]
(.force true [2, 2, 4, 4, 6, 7, 8]
(.force true [2, 4, 6, 6, 6, 7, 8]
(.force true [2, 4, 6, 6, 7, 7, 8]
(.force false [1, 1, 1, 3, 5, 31, 33]
(.force false [1, 3, 5, 5, 5, 39, 40]
(.leaf true [2, 2, 2, 4, 6, 7, 75]))))))))))
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 1, 3, 6, 7, 8]
(.force false [1, 1, 3, 3, 6, 7, 8]
(.force false [1, 1, 3, 6, 6, 7, 8]
(.force false [1, 3, 6, 6, 6, 7, 8]
(.force true [2, 2, 2, 4, 5, 27, 29]
(.force true [2, 4, 5, 5, 5, 32, 37]
(.leaf false [1, 1, 1, 3, 6, 7, 71])))))))
(.fork 9
(.force false [1, 1, 1, 3, 6, 7, 9]
(.force false [1, 3, 3, 6, 6, 7, 9]
(.force true [2, 2, 2, 4, 5, 8, 28]
(.force true [2, 4, 5, 8, 8, 8, 35]
(.leaf false [1, 1, 1, 3, 6, 7, 51])))))
(.force true [2, 2, 2, 4, 5, 8, 9]
(.force true [2, 4, 5, 8, 8, 8, 9]
(.force false [1, 1, 1, 3, 6, 7, 32]
(.force false [1, 3, 6, 6, 7, 7, 44]
(.leaf true [2, 2, 2, 4, 5, 8, 51])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 3, 6, 8, 9]
(.force false [1, 3, 6, 6, 6, 8, 9]
(.force true [2, 2, 2, 4, 5, 7, 29]
(.force true [2, 4, 5, 7, 7, 7, 39]
(.leaf false [1, 1, 1, 3, 6, 8, 51])))))
(.force true [2, 2, 2, 4, 5, 7, 9]
(.force true [2, 4, 5, 5, 7, 7, 9]
(.force false [1, 1, 1, 3, 6, 8, 31]
(.force false [1, 3, 6, 8, 8, 8, 39]
(.leaf true [2, 2, 2, 4, 5, 7, 51]))))))
(.force true [2, 2, 2, 4, 5, 7, 8]
(.force true [2, 2, 4, 4, 5, 7, 8]
(.force true [2, 4, 5, 5, 5, 7, 8]
(.force true [2, 4, 5, 5, 7, 7, 8]
(.force false [1, 1, 1, 3, 6, 30, 32]
(.force false [1, 3, 6, 6, 6, 36, 38]
(.leaf true [2, 2, 2, 4, 5, 7, 74])))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 1, 3, 7, 8, 9]
(.force false [1, 3, 7, 7, 8, 8, 9]
(.force true [2, 2, 2, 4, 5, 6, 30]
(.force true [2, 4, 5, 6, 6, 6, 43]
(.leaf false [1, 1, 1, 3, 7, 8, 51])))))
(.force true [2, 2, 2, 4, 5, 6, 9]
(.force true [2, 4, 5, 5, 6, 6, 9]
(.force false [1, 1, 1, 3, 7, 8, 30]
(.force false [1, 3, 7, 8, 8, 8, 37]
(.leaf true [2, 2, 2, 4, 5, 6, 51]))))))
(.force true [2, 2, 2, 4, 5, 6, 8]
(.force true [2, 2, 4, 4, 5, 6, 8]
(.force true [2, 4, 4, 5, 5, 6, 8]
(.force true [2, 4, 5, 5, 5, 6, 8]
(.force false [1, 1, 1, 3, 7, 29, 31]
(.force false [1, 3, 7, 7, 7, 34, 35]
(.leaf true [2, 2, 2, 4, 5, 6, 73]))))))))
(.force true [2, 2, 2, 4, 5, 6, 7]
(.force true [2, 2, 4, 4, 5, 6, 7]
(.force true [2, 4, 4, 4, 5, 6, 7]
(.force true [2, 4, 5, 5, 5, 6, 7]
(.force true [2, 4, 5, 6, 6, 6, 7]
(.force true [2, 4, 5, 6, 6, 7, 7]
(.force false [1, 1, 1, 3, 28, 30, 32]
(.force false [1, 3, 3, 3, 34, 36, 37]
(.leaf true [2, 2, 2, 4, 5, 6, 96])))))))))))))
(.fork 4
(.fork 5
(.fork 6
(.fork 7
(.force false [1, 1, 1, 4, 5, 6, 7]
(.force false [1, 1, 4, 4, 5, 6, 7]
(.force false [1, 4, 4, 4, 5, 6, 7]
(.force false [1, 4, 4, 5, 5, 6, 7]
(.force false [1, 4, 5, 5, 5, 6, 7]
(.force false [1, 4, 5, 6, 6, 6, 7]
(.force true [2, 2, 2, 3, 25, 28, 31]
(.force true [2, 3, 3, 3, 32, 33, 35]
(.leaf false [1, 1, 1, 4, 5, 6, 93])))))))))
(.fork 8
(.force false [1, 1, 1, 4, 5, 6, 8]
(.force false [1, 1, 4, 4, 5, 6, 8]
(.force false [1, 1, 4, 5, 5, 6, 8]
(.force false [1, 4, 4, 5, 5, 6, 8]
(.force true [2, 2, 2, 3, 7, 26, 29]
(.force true [2, 3, 7, 7, 7, 30, 33]
(.leaf false [1, 1, 1, 4, 5, 6, 71])))))))
(.fork 9
(.force false [1, 1, 1, 4, 5, 6, 9]
(.force false [1, 4, 4, 4, 5, 6, 9]
(.force true [2, 2, 2, 3, 7, 8, 27]
(.force true [2, 3, 7, 8, 8, 8, 33]
(.leaf false [1, 1, 1, 4, 5, 6, 51])))))
(.force true [2, 2, 2, 3, 7, 8, 9]
(.force true [2, 3, 7, 8, 9, 9, 9]
(.force false [1, 1, 1, 4, 5, 6, 33]
(.force false [1, 4, 5, 6, 6, 6, 47]
(.leaf true [2, 2, 2, 3, 7, 8, 51]))))))))
(.fork 7
(.fork 8
(.force false [1, 1, 1, 4, 5, 7, 8]
(.force false [1, 1, 4, 4, 5, 7, 8]
(.force false [1, 4, 4, 4, 5, 7, 8]
(.force false [1, 4, 5, 5, 5, 7, 8]
(.force true [2, 2, 2, 3, 6, 27, 30]
(.force true [2, 3, 6, 6, 6, 33, 35]
(.leaf false [1, 1, 1, 4, 5, 7, 72])))))))
(.fork 9
(.force false [1, 1, 1, 4, 5, 7, 9]
(.force false [1, 4, 4, 5, 5, 7, 9]
(.force true [2, 2, 2, 3, 6, 8, 28]
(.force true [2, 3, 6, 8, 8, 8, 35]
(.leaf false [1, 1, 1, 4, 5, 7, 51])))))
(.force true [2, 2, 2, 3, 6, 8, 9]
(.force true [2, 3, 6, 6, 8, 9, 9]
(.force false [1, 1, 1, 4, 5, 7, 32]
(.force false [1, 4, 5, 7, 7, 7, 43]
(.leaf true [2, 2, 2, 3, 6, 8, 51])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 4, 5, 8, 9]
(.force false [1, 4, 4, 5, 8, 8, 9]
(.force true [2, 2, 2, 3, 6, 7, 29]
(.force true [2, 3, 6, 7, 7, 7, 39]
(.leaf false [1, 1, 1, 4, 5, 8, 51])))))
(.force true [2, 2, 2, 3, 6, 7, 9]
(.force true [2, 3, 6, 6, 6, 7, 9]
(.force false [1, 1, 1, 4, 5, 8, 31]
(.force false [1, 4, 5, 8, 8, 8, 39]
(.leaf true [2, 2, 2, 3, 6, 7, 51]))))))
(.force true [2, 2, 2, 3, 6, 7, 8]
(.force true [2, 2, 3, 3, 6, 7, 8]
(.force true [2, 3, 6, 6, 6, 7, 8]
(.force true [2, 3, 6, 6, 7, 7, 8]
(.force false [1, 1, 1, 4, 5, 30, 31]
(.force false [1, 4, 4, 4, 5, 38, 39]
(.leaf true [2, 2, 2, 3, 6, 7, 73]))))))))))
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 1, 4, 6, 7, 8]
(.force false [1, 1, 4, 4, 6, 7, 8]
(.force false [1, 4, 4, 6, 6, 7, 8]
(.force false [1, 4, 4, 6, 7, 7, 8]
(.force true [2, 2, 2, 3, 5, 28, 31]
(.force true [2, 3, 5, 5, 5, 36, 37]
(.leaf false [1, 1, 1, 4, 6, 7, 73])))))))
(.fork 9
(.force false [1, 1, 1, 4, 6, 7, 9]
(.force false [1, 4, 4, 6, 6, 7, 9]
(.force true [2, 2, 2, 3, 5, 8, 29]
(.force true [2, 3, 5, 8, 8, 8, 37]
(.leaf false [1, 1, 1, 4, 6, 7, 51])))))
(.force true [2, 2, 2, 3, 5, 8, 9]
(.force true [2, 3, 5, 8, 8, 8, 9]
(.force false [1, 1, 1, 4, 6, 7, 31]
(.force false [1, 4, 6, 6, 6, 7, 43]
(.leaf true [2, 2, 2, 3, 5, 8, 51])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 4, 6, 8, 9]
(.force false [1, 4, 4, 6, 8, 9, 9]
(.force true [2, 2, 2, 3, 5, 7, 30]
(.force true [2, 3, 5, 7, 7, 7, 41]
(.leaf false [1, 1, 1, 4, 6, 8, 51])))))
(.force true [2, 2, 2, 3, 5, 7, 9]
(.force true [2, 2, 3, 5, 7, 9, 9]
(.force false [1, 1, 1, 4, 6, 8, 30]
(.force false [1, 4, 6, 8, 8, 8, 37]
(.leaf true [2, 2, 2, 3, 5, 7, 51]))))))
(.force true [2, 2, 2, 3, 5, 7, 8]
(.force true [2, 2, 3, 3, 5, 7, 8]
(.force true [2, 3, 3, 5, 5, 7, 8]
(.force true [2, 3, 5, 5, 7, 7, 8]
(.force false [1, 1, 1, 4, 6, 29, 30]
(.force false [1, 4, 6, 6, 6, 33, 37]
(.leaf true [2, 2, 2, 3, 5, 7, 72])))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 1, 4, 7, 8, 9]
(.force false [1, 4, 7, 8, 8, 8, 9]
(.force true [2, 2, 2, 3, 5, 6, 31]
(.force true [2, 3, 5, 6, 6, 6, 45]
(.leaf false [1, 1, 1, 4, 7, 8, 51])))))
(.force true [2, 2, 2, 3, 5, 6, 9]
(.force true [2, 3, 5, 5, 5, 6, 9]
(.force false [1, 1, 1, 4, 7, 8, 29]
(.force false [1, 4, 7, 8, 8, 8, 35]
(.leaf true [2, 2, 2, 3, 5, 6, 51]))))))
(.force true [2, 2, 2, 3, 5, 6, 8]
(.force true [2, 2, 3, 3, 5, 6, 8]
(.force true [2, 2, 3, 5, 5, 6, 8]
(.force true [2, 3, 5, 5, 5, 6, 8]
(.force false [1, 1, 1, 4, 7, 28, 29]
(.force false [1, 4, 7, 7, 7, 31, 34]
(.leaf true [2, 2, 2, 3, 5, 6, 71]))))))))
(.force true [2, 2, 2, 3, 5, 6, 7]
(.force true [2, 2, 3, 3, 5, 6, 7]
(.force true [2, 3, 3, 3, 5, 6, 7]
(.force true [2, 3, 3, 5, 5, 6, 7]
(.force true [2, 3, 5, 5, 5, 6, 7]
(.force true [2, 3, 5, 5, 6, 6, 7]
(.force false [1, 1, 1, 4, 27, 28, 29]
(.force false [1, 4, 4, 4, 31, 33, 34]
(.leaf true [2, 2, 2, 3, 5, 6, 91]))))))))))))
(.fork 5
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 1, 5, 6, 7, 8]
(.force false [1, 1, 5, 5, 6, 7, 8]
(.force false [1, 5, 6, 6, 6, 7, 8]
(.force false [1, 5, 6, 6, 7, 7, 8]
(.force true [2, 2, 2, 3, 4, 29, 33]
(.force true [2, 3, 4, 4, 4, 39, 40]
(.leaf false [1, 1, 1, 5, 6, 7, 75])))))))
(.fork 9
(.force false [1, 1, 1, 5, 6, 7, 9]
(.force false [1, 5, 5, 6, 6, 7, 9]
(.force true [2, 2, 2, 3, 4, 8, 30]
(.force true [2, 3, 4, 8, 8, 8, 39]
(.leaf false [1, 1, 1, 5, 6, 7, 51])))))
(.force true [2, 2, 2, 3, 4, 8, 9]
(.force true [2, 3, 4, 8, 8, 8, 9]
(.force false [1, 1, 1, 5, 6, 7, 30]
(.force false [1, 5, 5, 6, 6, 7, 42]
(.leaf true [2, 2, 2, 3, 4, 8, 51])))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 5, 6, 8, 9]
(.force false [1, 5, 6, 6, 8, 8, 9]
(.force true [2, 2, 2, 3, 4, 7, 31]
(.force true [2, 3, 4, 7, 7, 7, 43]
(.leaf false [1, 1, 1, 5, 6, 8, 51])))))
(.force true [2, 2, 2, 3, 4, 7, 9]
(.force true [2, 3, 3, 4, 7, 7, 9]
(.force false [1, 1, 1, 5, 6, 8, 29]
(.force false [1, 5, 6, 8, 8, 8, 35]
(.leaf true [2, 2, 2, 3, 4, 7, 51]))))))
(.force true [2, 2, 2, 3, 4, 7, 8]
(.force true [2, 2, 3, 3, 4, 7, 8]
(.force true [2, 2, 3, 4, 7, 7, 8]
(.force true [2, 3, 3, 4, 7, 7, 8]
(.force false [1, 1, 1, 5, 6, 28, 29]
(.force false [1, 5, 6, 6, 6, 33, 34]
(.leaf true [2, 2, 2, 3, 4, 7, 71])))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 1, 5, 7, 8, 9]
(.force false [1, 5, 7, 8, 8, 9, 9]
(.force true [2, 2, 2, 3, 4, 6, 32]
(.force true [2, 3, 4, 6, 6, 6, 47]
(.leaf false [1, 1, 1, 5, 7, 8, 51])))))
(.force true [2, 2, 2, 3, 4, 6, 9]
(.force true [2, 3, 3, 4, 6, 6, 9]
(.force false [1, 1, 1, 5, 7, 8, 28]
(.force false [1, 5, 7, 8, 8, 8, 33]
(.leaf true [2, 2, 2, 3, 4, 6, 51]))))))
(.force true [2, 2, 2, 3, 4, 6, 8]
(.force true [2, 2, 3, 3, 4, 6, 8]
(.force true [2, 3, 3, 4, 4, 6, 8]
(.force true [2, 3, 3, 4, 6, 6, 8]
(.force false [1, 1, 1, 5, 7, 27, 28]
(.force false [1, 5, 7, 7, 7, 30, 32]
(.leaf true [2, 2, 2, 3, 4, 6, 70]))))))))
(.force true [2, 2, 2, 3, 4, 6, 7]
(.force true [2, 2, 3, 3, 4, 6, 7]
(.force true [2, 3, 3, 3, 4, 6, 7]
(.force true [2, 3, 3, 4, 4, 6, 7]
(.force true [2, 3, 3, 4, 6, 6, 7]
(.force true [2, 3, 4, 4, 6, 6, 7]
(.force false [1, 1, 1, 5, 26, 27, 28]
(.force false [1, 5, 5, 5, 29, 31, 32]
(.leaf true [2, 2, 2, 3, 4, 6, 89])))))))))))
(.fork 6
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 1, 6, 7, 8, 9]
(.force true [2, 2, 2, 3, 4, 5, 33]
(.force true [2, 3, 4, 5, 5, 33, 33]
(.leaf false [1, 6, 6, 6, 7, 8, 51]))))
(.force true [2, 2, 2, 3, 4, 5, 9]
(.force true [2, 3, 4, 4, 4, 5, 9]
(.force false [1, 1, 1, 6, 7, 8, 27]
(.force false [1, 6, 7, 8, 8, 8, 31]
(.leaf true [2, 2, 2, 3, 4, 5, 51]))))))
(.force true [2, 2, 2, 3, 4, 5, 8]
(.force true [2, 2, 3, 3, 4, 5, 8]
(.force true [2, 3, 3, 4, 4, 5, 8]
(.force true [2, 3, 4, 4, 4, 5, 8]
(.force false [1, 1, 1, 6, 7, 26, 27]
(.force false [1, 6, 7, 7, 7, 29, 30]
(.leaf true [2, 2, 2, 3, 4, 5, 69]))))))))
(.force true [2, 2, 2, 3, 4, 5, 7]
(.force true [2, 2, 3, 3, 4, 5, 7]
(.force true [2, 3, 3, 3, 4, 5, 7]
(.force true [2, 3, 4, 4, 4, 5, 7]
(.force true [2, 3, 4, 4, 5, 5, 7]
(.force false [1, 1, 1, 6, 25, 26, 27]
(.force false [1, 6, 6, 6, 27, 29, 30]
(.leaf true [2, 2, 2, 3, 4, 5, 87])))))))))
(.force true [2, 2, 2, 3, 4, 5, 6]
(.force true [2, 2, 3, 3, 4, 5, 6]
(.force true [2, 3, 3, 3, 4, 5, 6]
(.force true [2, 3, 3, 4, 4, 5, 6]
(.force true [2, 3, 4, 4, 4, 5, 6]
(.force true [2, 3, 4, 4, 5, 5, 6]
(.force true [2, 3, 4, 5, 5, 6, 6]
(.force true [2, 3, 4, 5, 6, 6, 6]
(.force false [1, 1, 1, 24, 25, 26, 27]
(.force false [1, 1, 1, 28, 29, 31, 32]
(.leaf true [2, 2, 2, 3, 4, 5, 105]))))))))))))))))

theorem case57 : Forces false 7 5 (N 7 5) :=
  certified witness (by decide +kernel)
#print axioms case57
end Schur
