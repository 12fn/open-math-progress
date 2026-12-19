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
(.force false [1, 1, 1, 2, 3, 4, 5, 6]
(.force false [1, 1, 2, 2, 3, 4, 5, 6]
(.force false [1, 2, 2, 2, 3, 4, 5, 6]
(.force false [1, 2, 2, 3, 3, 4, 5, 6]
(.force false [1, 2, 3, 3, 3, 4, 5, 6]
(.force false [1, 2, 3, 3, 4, 4, 5, 6]
(.force false [1, 2, 3, 4, 4, 4, 5, 6]
(.force true [23, 23, 23, 24, 25, 26, 27, 28]
(.force true [24, 25, 26, 27, 28, 28, 29, 29]
(.leaf false [1, 1, 1, 2, 3, 4, 5, 199]))))))))))
(.fork 7
(.force false [1, 1, 1, 2, 3, 4, 5, 7]
(.force false [1, 1, 2, 2, 3, 4, 5, 7]
(.force false [1, 2, 2, 2, 3, 4, 5, 7]
(.force false [1, 2, 2, 3, 3, 4, 5, 7]
(.force false [1, 2, 3, 3, 3, 4, 5, 7]
(.force false [1, 2, 3, 3, 4, 4, 5, 7]
(.force false [1, 2, 3, 4, 4, 5, 5, 7]
(.force false [1, 2, 3, 4, 5, 5, 5, 7]
(.force true [6, 6, 6, 24, 25, 26, 27, 28]
(.force true [6, 6, 6, 27, 28, 29, 31, 32]
(.leaf false [1, 1, 1, 2, 3, 4, 5, 148])))))))))))
(.fork 8
(.force false [1, 1, 1, 2, 3, 4, 5, 8]
(.force false [1, 1, 2, 2, 3, 4, 5, 8]
(.force false [1, 2, 2, 2, 3, 4, 5, 8]
(.force false [1, 2, 2, 3, 3, 4, 5, 8]
(.force false [1, 2, 3, 3, 4, 4, 5, 8]
(.force false [1, 2, 3, 4, 4, 4, 5, 8]
(.force false [1, 2, 3, 4, 4, 5, 5, 8]
(.force true [6, 6, 6, 7, 25, 26, 27, 28]
(.force true [6, 7, 7, 7, 28, 30, 31, 32]
(.leaf false [1, 1, 1, 2, 3, 4, 5, 131]))))))))))
(.fork 9
(.force false [1, 1, 1, 2, 3, 4, 5, 9]
(.force false [1, 1, 2, 2, 3, 4, 5, 9]
(.force false [1, 2, 2, 2, 3, 4, 5, 9]
(.force false [1, 2, 3, 3, 3, 4, 5, 9]
(.force false [1, 2, 3, 3, 4, 4, 5, 9]
(.force false [1, 2, 3, 4, 4, 5, 5, 9]
(.force true [6, 6, 6, 7, 8, 26, 27, 28]
(.force true [6, 7, 8, 8, 8, 30, 31, 33]
(.leaf false [1, 1, 1, 2, 3, 4, 5, 114])))))))))
(.fork 10
(.force false [1, 1, 1, 2, 3, 4, 5, 10]
(.force false [1, 1, 2, 2, 3, 4, 5, 10]
(.force false [1, 2, 3, 3, 4, 4, 5, 10]
(.force false [1, 2, 3, 4, 4, 5, 5, 10]
(.force true [6, 6, 6, 7, 8, 9, 27, 28]
(.force true [6, 7, 8, 9, 9, 9, 32, 34]
(.leaf false [1, 1, 1, 2, 3, 4, 5, 97])))))))
(.fork 11
(.force false [1, 1, 1, 2, 3, 4, 5, 11]
(.force false [1, 1, 2, 3, 4, 5, 11, 11]
(.force true [6, 6, 6, 7, 8, 9, 10, 28]
(.force true [6, 7, 8, 9, 9, 10, 10, 38]
(.leaf false [1, 1, 1, 2, 3, 4, 5, 80])))))
(.force true [6, 6, 6, 7, 8, 9, 10, 11]
(.force true [6, 6, 7, 7, 8, 9, 10, 11]
(.force false [1, 1, 1, 2, 3, 4, 5, 63]
(.force false [1, 1, 1, 2, 3, 4, 63, 64]
(.leaf true [6, 7, 8, 9, 9, 10, 10, 80])))))))))))
(.fork 6
(.fork 7
(.force false [1, 1, 1, 2, 3, 4, 6, 7]
(.force false [1, 1, 2, 2, 3, 4, 6, 7]
(.force false [1, 2, 2, 2, 3, 4, 6, 7]
(.force false [1, 2, 2, 3, 3, 4, 6, 7]
(.force false [1, 2, 3, 3, 3, 4, 6, 7]
(.force false [1, 2, 3, 4, 4, 4, 6, 7]
(.force false [1, 2, 3, 3, 4, 6, 6, 7]
(.force false [1, 2, 3, 4, 4, 6, 6, 7]
(.force true [5, 5, 5, 25, 26, 27, 28, 29]
(.force true [5, 5, 5, 28, 29, 31, 32, 33]
(.leaf false [1, 1, 1, 2, 3, 4, 6, 150])))))))))))
(.fork 8
(.force false [1, 1, 1, 2, 3, 4, 6, 8]
(.force false [1, 1, 2, 2, 3, 4, 6, 8]
(.force false [1, 2, 2, 2, 3, 4, 6, 8]
(.force false [1, 2, 2, 3, 3, 4, 6, 8]
(.force false [1, 2, 3, 3, 3, 4, 6, 8]
(.force false [1, 2, 3, 4, 4, 4, 6, 8]
(.force false [1, 2, 3, 3, 4, 6, 6, 8]
(.force true [5, 5, 5, 7, 26, 27, 28, 29]
(.force true [5, 7, 7, 7, 29, 30, 32, 33]
(.leaf false [1, 1, 1, 2, 3, 4, 6, 132]))))))))))
(.fork 9
(.force false [1, 1, 1, 2, 3, 4, 6, 9]
(.force false [1, 1, 2, 2, 3, 4, 6, 9]
(.force false [1, 2, 2, 2, 3, 4, 6, 9]
(.force false [1, 2, 3, 3, 3, 4, 6, 9]
(.force false [1, 2, 3, 3, 4, 4, 6, 9]
(.force false [1, 2, 3, 4, 4, 4, 6, 9]
(.force true [5, 5, 5, 7, 8, 27, 28, 29]
(.force true [5, 7, 8, 8, 8, 31, 32, 33]
(.leaf false [1, 1, 1, 2, 3, 4, 6, 114])))))))))
(.fork 10
(.force false [1, 1, 1, 2, 3, 4, 6, 10]
(.force false [1, 1, 2, 2, 3, 4, 6, 10]
(.force false [1, 2, 3, 3, 4, 4, 6, 10]
(.force false [1, 2, 3, 4, 4, 4, 6, 10]
(.force true [5, 5, 5, 7, 8, 9, 28, 29]
(.force true [5, 7, 8, 9, 9, 9, 33, 34]
(.leaf false [1, 1, 1, 2, 3, 4, 6, 96])))))))
(.fork 11
(.force false [1, 1, 1, 2, 3, 4, 6, 11]
(.force false [1, 2, 3, 4, 4, 6, 6, 11]
(.force true [5, 5, 5, 7, 8, 9, 10, 29]
(.force true [5, 7, 8, 9, 10, 10, 10, 37]
(.leaf false [1, 1, 1, 2, 3, 4, 6, 78])))))
(.force true [5, 5, 5, 7, 8, 9, 10, 11]
(.force true [5, 5, 7, 7, 8, 9, 10, 11]
(.force false [1, 1, 1, 2, 3, 4, 6, 60]
(.force false [1, 1, 1, 2, 3, 4, 60, 62]
(.leaf true [5, 7, 8, 8, 9, 9, 10, 78]))))))))))
(.fork 7
(.fork 8
(.force false [1, 1, 1, 2, 3, 4, 7, 8]
(.force false [1, 1, 2, 2, 3, 4, 7, 8]
(.force false [1, 2, 2, 2, 3, 4, 7, 8]
(.force false [1, 2, 2, 3, 3, 4, 7, 8]
(.force false [1, 2, 3, 3, 3, 4, 7, 8]
(.force false [1, 2, 3, 3, 4, 4, 7, 8]
(.force false [1, 2, 3, 4, 4, 4, 7, 8]
(.force false [1, 2, 3, 3, 4, 7, 7, 8]
(.force true [5, 5, 5, 6, 27, 28, 29, 30]
(.force true [5, 6, 6, 6, 31, 32, 33, 35]
(.leaf false [1, 1, 1, 2, 3, 4, 7, 135])))))))))))
(.fork 9
(.force false [1, 1, 1, 2, 3, 4, 7, 9]
(.force false [1, 1, 2, 2, 3, 4, 7, 9]
(.force false [1, 2, 2, 2, 3, 4, 7, 9]
(.force false [1, 2, 3, 3, 3, 4, 7, 9]
(.force false [1, 2, 3, 3, 4, 4, 7, 9]
(.force false [1, 2, 2, 3, 4, 7, 7, 9]
(.force true [5, 5, 5, 6, 8, 28, 29, 30]
(.force true [5, 6, 8, 8, 8, 32, 33, 35]
(.leaf false [1, 1, 1, 2, 3, 4, 7, 116])))))))))
(.fork 10
(.force false [1, 1, 1, 2, 3, 4, 7, 10]
(.force false [1, 1, 2, 2, 3, 4, 7, 10]
(.force false [1, 2, 3, 3, 4, 4, 7, 10]
(.force false [1, 2, 2, 3, 4, 7, 7, 10]
(.force true [5, 5, 5, 6, 8, 9, 29, 30]
(.force true [5, 6, 8, 9, 9, 9, 34, 36]
(.leaf false [1, 1, 1, 2, 3, 4, 7, 97])))))))
(.fork 11
(.force false [1, 1, 1, 2, 3, 4, 7, 11]
(.force false [1, 2, 3, 4, 4, 7, 7, 11]
(.force true [5, 5, 5, 6, 8, 9, 10, 30]
(.force true [5, 6, 8, 9, 10, 10, 10, 39]
(.leaf false [1, 1, 1, 2, 3, 4, 7, 78])))))
(.force true [5, 5, 5, 6, 8, 9, 10, 11]
(.force true [5, 5, 6, 6, 8, 9, 10, 11]
(.force false [1, 1, 1, 2, 3, 4, 7, 59]
(.force false [1, 1, 2, 2, 3, 4, 59, 60]
(.leaf true [5, 6, 8, 8, 8, 9, 10, 78])))))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 2, 3, 4, 8, 9]
(.force false [1, 1, 2, 2, 3, 4, 8, 9]
(.force false [1, 2, 2, 2, 3, 4, 8, 9]
(.force false [1, 2, 3, 3, 4, 4, 8, 9]
(.force false [1, 2, 3, 4, 4, 4, 8, 9]
(.force false [1, 2, 2, 3, 4, 8, 8, 9]
(.force true [5, 5, 5, 6, 7, 29, 30, 31]
(.force true [5, 6, 7, 7, 7, 34, 35, 37]
(.leaf false [1, 1, 1, 2, 3, 4, 8, 118])))))))))
(.fork 10
(.force false [1, 1, 1, 2, 3, 4, 8, 10]
(.force false [1, 1, 2, 2, 3, 4, 8, 10]
(.force false [1, 2, 3, 4, 4, 4, 8, 10]
(.force false [1, 1, 2, 3, 4, 8, 8, 10]
(.force true [5, 5, 5, 6, 7, 9, 30, 31]
(.force true [5, 6, 7, 9, 9, 9, 36, 37]
(.leaf false [1, 1, 1, 2, 3, 4, 8, 98])))))))
(.fork 11
(.force false [1, 1, 1, 2, 3, 4, 8, 11]
(.force false [1, 2, 3, 4, 4, 8, 8, 11]
(.force true [5, 5, 5, 6, 7, 9, 10, 31]
(.force true [5, 6, 7, 9, 10, 10, 10, 41]
(.leaf false [1, 1, 1, 2, 3, 4, 8, 78])))))
(.force true [5, 5, 5, 6, 7, 9, 10, 11]
(.force true [5, 5, 6, 6, 7, 9, 10, 11]
(.force false [1, 1, 1, 2, 3, 4, 8, 58]
(.force false [1, 1, 1, 2, 3, 4, 58, 59]
(.leaf true [5, 6, 7, 7, 7, 9, 10, 78]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 1, 2, 3, 4, 9, 10]
(.force false [1, 1, 2, 2, 3, 4, 9, 10]
(.force false [1, 1, 2, 3, 4, 9, 9, 10]
(.force false [1, 2, 2, 3, 4, 9, 9, 10]
(.force true [5, 5, 5, 6, 7, 8, 31, 32]
(.force true [5, 6, 7, 7, 8, 8, 39, 40]
(.leaf false [1, 1, 1, 2, 3, 4, 9, 99])))))))
(.fork 11
(.force false [1, 1, 1, 2, 3, 4, 9, 11]
(.force false [1, 2, 3, 4, 4, 9, 9, 11]
(.force true [5, 5, 5, 6, 7, 8, 10, 32]
(.force true [5, 6, 7, 8, 10, 10, 10, 43]
(.leaf false [1, 1, 1, 2, 3, 4, 9, 78])))))
(.force true [5, 5, 5, 6, 7, 8, 10, 11]
(.force true [5, 5, 6, 6, 7, 8, 10, 11]
(.force false [1, 1, 1, 2, 3, 4, 9, 57]
(.force false [1, 1, 1, 2, 3, 4, 57, 58]
(.leaf true [5, 6, 6, 7, 7, 8, 10, 78])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 3, 4, 10, 11]
(.force false [1, 2, 3, 4, 10, 10, 10, 11]
(.force true [5, 5, 5, 6, 7, 8, 9, 33]
(.force true [5, 6, 7, 7, 7, 8, 9, 51]
(.leaf false [1, 1, 1, 2, 3, 4, 10, 78])))))
(.force true [5, 5, 5, 6, 7, 8, 9, 11]
(.force true [5, 5, 6, 6, 7, 8, 9, 11]
(.force false [1, 1, 1, 2, 3, 4, 10, 56]
(.force false [1, 1, 1, 2, 3, 4, 56, 57]
(.leaf true [5, 6, 6, 6, 7, 8, 9, 78]))))))
(.force true [5, 5, 5, 6, 7, 8, 9, 10]
(.force true [5, 5, 6, 6, 7, 8, 9, 10]
(.force true [5, 6, 6, 6, 7, 8, 9, 10]
(.force false [1, 1, 1, 2, 3, 4, 55, 56]
(.force false [1, 1, 1, 2, 3, 55, 56, 57]
(.leaf true [5, 6, 7, 8, 9, 9, 9, 123]))))))))))))
(.fork 5
(.fork 6
(.fork 7
(.force false [1, 1, 1, 2, 3, 5, 6, 7]
(.force false [1, 1, 2, 2, 3, 5, 6, 7]
(.force false [1, 2, 2, 2, 3, 5, 6, 7]
(.force false [1, 2, 2, 3, 3, 5, 6, 7]
(.force false [1, 2, 3, 3, 3, 5, 6, 7]
(.force false [1, 2, 2, 3, 5, 5, 6, 7]
(.force false [1, 2, 3, 3, 5, 5, 6, 7]
(.force false [1, 2, 3, 5, 5, 5, 6, 7]
(.force false [1, 2, 3, 3, 5, 6, 6, 7]
(.force true [4, 4, 4, 26, 27, 28, 29, 30]
(.force true [4, 4, 4, 29, 31, 32, 34, 33]
(.leaf false [1, 1, 1, 2, 3, 5, 6, 152]))))))))))))
(.fork 8
(.force false [1, 1, 1, 2, 3, 5, 6, 8]
(.force false [1, 1, 2, 2, 3, 5, 6, 8]
(.force false [1, 2, 2, 2, 3, 5, 6, 8]
(.force false [1, 2, 2, 3, 3, 5, 6, 8]
(.force false [1, 2, 3, 3, 3, 5, 6, 8]
(.force false [1, 2, 2, 3, 5, 5, 6, 8]
(.force false [1, 2, 3, 5, 5, 5, 6, 8]
(.force true [4, 4, 4, 7, 27, 28, 29, 30]
(.force true [4, 7, 7, 7, 29, 31, 32, 35]
(.leaf false [1, 1, 1, 2, 3, 5, 6, 133]))))))))))
(.fork 9
(.force false [1, 1, 1, 2, 3, 5, 6, 9]
(.force false [1, 1, 2, 2, 3, 5, 6, 9]
(.force false [1, 2, 2, 2, 3, 5, 6, 9]
(.force false [1, 2, 2, 3, 3, 5, 6, 9]
(.force false [1, 2, 2, 3, 5, 5, 6, 9]
(.force false [1, 2, 3, 3, 5, 5, 6, 9]
(.force true [4, 4, 4, 7, 8, 28, 29, 30]
(.force true [4, 7, 8, 8, 8, 31, 33, 34]
(.leaf false [1, 1, 1, 2, 3, 5, 6, 114])))))))))
(.fork 10
(.force false [1, 1, 1, 2, 3, 5, 6, 10]
(.force false [1, 1, 2, 2, 3, 5, 6, 10]
(.force false [1, 2, 3, 3, 3, 5, 6, 10]
(.force false [1, 2, 3, 3, 5, 5, 6, 10]
(.force true [4, 4, 4, 7, 8, 9, 29, 30]
(.force true [4, 7, 8, 9, 9, 9, 33, 35]
(.leaf false [1, 1, 1, 2, 3, 5, 6, 95])))))))
(.fork 11
(.force false [1, 1, 1, 2, 3, 5, 6, 11]
(.force false [1, 2, 3, 5, 5, 5, 6, 11]
(.force true [4, 4, 4, 7, 8, 9, 10, 30]
(.force true [4, 7, 8, 9, 9, 10, 10, 38]
(.leaf false [1, 1, 1, 2, 3, 5, 6, 76])))))
(.force true [4, 4, 4, 7, 8, 9, 10, 11]
(.force true [4, 4, 7, 7, 8, 9, 10, 11]
(.force false [1, 1, 1, 2, 3, 5, 6, 57]
(.force false [1, 1, 1, 2, 3, 5, 57, 60]
(.leaf true [4, 7, 8, 8, 8, 9, 10, 76]))))))))))
(.fork 7
(.fork 8
(.force false [1, 1, 1, 2, 3, 5, 7, 8]
(.force false [1, 1, 2, 2, 3, 5, 7, 8]
(.force false [1, 2, 2, 2, 3, 5, 7, 8]
(.force false [1, 2, 2, 3, 3, 5, 7, 8]
(.force false [1, 2, 2, 3, 5, 5, 7, 8]
(.force false [1, 2, 3, 3, 5, 5, 7, 8]
(.force false [1, 2, 3, 5, 5, 5, 7, 8]
(.force true [4, 4, 4, 6, 28, 29, 30, 31]
(.force true [4, 6, 6, 6, 31, 33, 34, 36]
(.leaf false [1, 1, 1, 2, 3, 5, 7, 136]))))))))))
(.fork 9
(.force false [1, 1, 1, 2, 3, 5, 7, 9]
(.force false [1, 1, 2, 2, 3, 5, 7, 9]
(.force false [1, 2, 2, 2, 3, 5, 7, 9]
(.force false [1, 2, 3, 3, 3, 5, 7, 9]
(.force false [1, 2, 2, 3, 5, 5, 7, 9]
(.force false [1, 2, 3, 3, 5, 5, 7, 9]
(.force true [4, 4, 4, 6, 8, 29, 30, 31]
(.force true [4, 6, 8, 8, 8, 33, 34, 35]
(.leaf false [1, 1, 1, 2, 3, 5, 7, 116])))))))))
(.fork 10
(.force false [1, 1, 1, 2, 3, 5, 7, 10]
(.force false [1, 1, 2, 2, 3, 5, 7, 10]
(.force false [1, 2, 2, 3, 5, 5, 7, 10]
(.force false [1, 2, 3, 3, 5, 5, 7, 10]
(.force true [4, 4, 4, 6, 8, 9, 30, 31]
(.force true [4, 6, 8, 9, 9, 9, 35, 36]
(.leaf false [1, 1, 1, 2, 3, 5, 7, 96])))))))
(.fork 11
(.force false [1, 1, 1, 2, 3, 5, 7, 11]
(.force false [1, 2, 3, 5, 5, 5, 7, 11]
(.force true [4, 4, 4, 6, 8, 9, 10, 31]
(.force true [4, 6, 8, 9, 10, 10, 10, 39]
(.leaf false [1, 1, 1, 2, 3, 5, 7, 76])))))
(.force true [4, 4, 4, 6, 8, 9, 10, 11]
(.force true [4, 4, 6, 6, 8, 9, 10, 11]
(.force false [1, 1, 1, 2, 3, 5, 7, 56]
(.force false [1, 1, 1, 2, 3, 5, 56, 58]
(.leaf true [4, 6, 6, 8, 8, 9, 10, 76])))))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 2, 3, 5, 8, 9]
(.force false [1, 1, 2, 2, 3, 5, 8, 9]
(.force false [1, 2, 2, 2, 3, 5, 8, 9]
(.force false [1, 2, 3, 3, 3, 5, 8, 9]
(.force false [1, 2, 3, 3, 5, 5, 8, 9]
(.force false [1, 2, 3, 5, 5, 5, 8, 9]
(.force true [4, 4, 4, 6, 7, 30, 31, 32]
(.force true [4, 6, 7, 7, 7, 34, 36, 38]
(.leaf false [1, 1, 1, 2, 3, 5, 8, 118])))))))))
(.fork 10
(.force false [1, 1, 1, 2, 3, 5, 8, 10]
(.force false [1, 1, 2, 2, 3, 5, 8, 10]
(.force false [1, 2, 3, 3, 3, 5, 8, 10]
(.force false [1, 2, 3, 5, 5, 5, 8, 10]
(.force true [4, 4, 4, 6, 7, 9, 31, 32]
(.force true [4, 6, 7, 9, 9, 9, 35, 39]
(.leaf false [1, 1, 1, 2, 3, 5, 8, 97])))))))
(.fork 11
(.force false [1, 1, 1, 2, 3, 5, 8, 11]
(.force false [1, 2, 3, 3, 5, 8, 8, 11]
(.force true [4, 4, 4, 6, 7, 9, 10, 32]
(.force true [4, 6, 7, 9, 10, 10, 10, 41]
(.leaf false [1, 1, 1, 2, 3, 5, 8, 76])))))
(.force true [4, 4, 4, 6, 7, 9, 10, 11]
(.force true [4, 4, 6, 6, 7, 9, 10, 11]
(.force false [1, 1, 1, 2, 3, 5, 8, 55]
(.force false [1, 1, 1, 2, 3, 5, 55, 57]
(.leaf true [4, 6, 6, 7, 7, 9, 10, 76]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 1, 2, 3, 5, 9, 10]
(.force false [1, 1, 2, 2, 3, 5, 9, 10]
(.force false [1, 2, 3, 3, 5, 5, 9, 10]
(.force false [1, 2, 2, 3, 5, 9, 9, 10]
(.force true [4, 4, 4, 6, 7, 8, 32, 33]
(.force true [4, 6, 7, 8, 8, 8, 38, 41]
(.leaf false [1, 1, 1, 2, 3, 5, 9, 98])))))))
(.fork 11
(.force false [1, 1, 1, 2, 3, 5, 9, 11]
(.force false [1, 2, 3, 3, 5, 9, 9, 11]
(.force true [4, 4, 4, 6, 7, 8, 10, 33]
(.force true [4, 6, 7, 8, 10, 10, 10, 43]
(.leaf false [1, 1, 1, 2, 3, 5, 9, 76])))))
(.force true [4, 4, 4, 6, 7, 8, 10, 11]
(.force true [4, 4, 6, 6, 7, 8, 10, 11]
(.force false [1, 1, 1, 2, 3, 5, 9, 54]
(.force false [1, 1, 1, 2, 3, 5, 54, 56]
(.leaf true [4, 6, 6, 6, 7, 8, 10, 76])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 3, 5, 10, 11]
(.force false [1, 2, 3, 5, 5, 10, 10, 11]
(.force true [4, 4, 4, 6, 7, 8, 9, 34]
(.force true [4, 6, 7, 8, 9, 9, 9, 47]
(.leaf false [1, 1, 1, 2, 3, 5, 10, 76])))))
(.force true [4, 4, 4, 6, 7, 8, 9, 11]
(.force true [4, 4, 6, 6, 7, 8, 9, 11]
(.force false [1, 1, 1, 2, 3, 5, 10, 53]
(.force false [1, 1, 2, 2, 3, 5, 53, 55]
(.leaf true [4, 6, 6, 6, 7, 8, 9, 76]))))))
(.force true [4, 4, 4, 6, 7, 8, 9, 10]
(.force true [4, 4, 6, 6, 7, 8, 9, 10]
(.force true [4, 4, 6, 7, 7, 8, 9, 10]
(.force false [1, 1, 1, 2, 3, 5, 52, 54]
(.force false [1, 1, 1, 2, 3, 52, 54, 55]
(.leaf true [4, 6, 7, 8, 8, 8, 9, 119])))))))))))
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 1, 2, 3, 6, 7, 8]
(.force false [1, 1, 2, 2, 3, 6, 7, 8]
(.force false [1, 2, 2, 2, 3, 6, 7, 8]
(.force false [1, 2, 2, 3, 3, 6, 7, 8]
(.force false [1, 2, 3, 3, 3, 6, 7, 8]
(.force false [1, 1, 2, 3, 6, 6, 7, 8]
(.force false [1, 2, 2, 3, 6, 6, 7, 8]
(.force false [1, 2, 3, 6, 6, 6, 7, 8]
(.force true [4, 4, 4, 5, 29, 30, 31, 32]
(.force true [4, 5, 5, 5, 33, 34, 35, 39]
(.leaf false [1, 1, 1, 2, 3, 6, 7, 139])))))))))))
(.fork 9
(.force false [1, 1, 1, 2, 3, 6, 7, 9]
(.force false [1, 1, 2, 2, 3, 6, 7, 9]
(.force false [1, 2, 2, 2, 3, 6, 7, 9]
(.force false [1, 2, 3, 3, 3, 6, 7, 9]
(.force false [1, 1, 2, 3, 6, 6, 7, 9]
(.force false [1, 2, 3, 3, 6, 6, 7, 9]
(.force true [4, 4, 4, 5, 8, 30, 31, 32]
(.force true [4, 5, 8, 8, 8, 34, 35, 37]
(.leaf false [1, 1, 1, 2, 3, 6, 7, 118])))))))))
(.fork 10
(.force false [1, 1, 1, 2, 3, 6, 7, 10]
(.force false [1, 1, 2, 2, 3, 6, 7, 10]
(.force false [1, 1, 2, 3, 6, 6, 7, 10]
(.force false [1, 2, 3, 3, 6, 6, 7, 10]
(.force true [4, 4, 4, 5, 8, 9, 31, 32]
(.force true [4, 5, 8, 9, 9, 9, 36, 38]
(.leaf false [1, 1, 1, 2, 3, 6, 7, 97])))))))
(.fork 11
(.force false [1, 1, 1, 2, 3, 6, 7, 11]
(.force false [1, 2, 3, 6, 6, 6, 7, 11]
(.force true [4, 4, 4, 5, 8, 9, 10, 32]
(.force true [4, 5, 8, 9, 9, 10, 10, 42]
(.leaf false [1, 1, 1, 2, 3, 6, 7, 76])))))
(.force true [4, 4, 4, 5, 8, 9, 10, 11]
(.force true [4, 4, 5, 5, 8, 9, 10, 11]
(.force false [1, 1, 1, 2, 3, 6, 7, 55]
(.force false [1, 1, 1, 2, 3, 6, 55, 56]
(.leaf true [4, 5, 5, 8, 8, 9, 10, 76])))))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 2, 3, 6, 8, 9]
(.force false [1, 1, 2, 2, 3, 6, 8, 9]
(.force false [1, 2, 2, 2, 3, 6, 8, 9]
(.force false [1, 2, 3, 3, 3, 6, 8, 9]
(.force false [1, 1, 2, 3, 6, 6, 8, 9]
(.force false [1, 2, 3, 6, 6, 6, 8, 9]
(.force true [4, 4, 4, 5, 7, 31, 32, 33]
(.force true [4, 5, 7, 7, 7, 35, 36, 41]
(.leaf false [1, 1, 1, 2, 3, 6, 8, 120])))))))))
(.fork 10
(.force false [1, 1, 1, 2, 3, 6, 8, 10]
(.force false [1, 1, 2, 2, 3, 6, 8, 10]
(.force false [1, 2, 2, 3, 6, 6, 8, 10]
(.force false [1, 2, 3, 3, 6, 6, 8, 10]
(.force true [4, 4, 4, 5, 7, 9, 32, 33]
(.force true [4, 5, 7, 9, 9, 9, 38, 39]
(.leaf false [1, 1, 1, 2, 3, 6, 8, 98])))))))
(.fork 11
(.force false [1, 1, 1, 2, 3, 6, 8, 11]
(.force false [1, 2, 3, 6, 6, 6, 8, 11]
(.force true [4, 4, 4, 5, 7, 9, 10, 33]
(.force true [4, 5, 7, 9, 10, 10, 10, 43]
(.leaf false [1, 1, 1, 2, 3, 6, 8, 76])))))
(.force true [4, 4, 4, 5, 7, 9, 10, 11]
(.force true [4, 4, 5, 5, 7, 9, 10, 11]
(.force false [1, 1, 1, 2, 3, 6, 8, 54]
(.force false [1, 1, 1, 2, 3, 6, 54, 55]
(.leaf true [4, 5, 5, 7, 7, 9, 10, 76]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 1, 2, 3, 6, 9, 10]
(.force false [1, 1, 2, 2, 3, 6, 9, 10]
(.force false [1, 2, 2, 3, 6, 6, 9, 10]
(.force false [1, 2, 3, 6, 6, 6, 9, 10]
(.force true [4, 4, 4, 5, 7, 8, 33, 34]
(.force true [4, 5, 7, 8, 8, 8, 39, 43]
(.leaf false [1, 1, 1, 2, 3, 6, 9, 99])))))))
(.fork 11
(.force false [1, 1, 1, 2, 3, 6, 9, 11]
(.force false [1, 2, 3, 6, 6, 9, 9, 11]
(.force true [4, 4, 4, 5, 7, 8, 10, 34]
(.force true [4, 5, 7, 8, 8, 10, 10, 47]
(.leaf false [1, 1, 1, 2, 3, 6, 9, 76])))))
(.force true [4, 4, 4, 5, 7, 8, 10, 11]
(.force true [4, 4, 5, 5, 7, 8, 10, 11]
(.force false [1, 1, 1, 2, 3, 6, 9, 53]
(.force false [1, 1, 1, 2, 3, 6, 53, 54]
(.leaf true [4, 4, 5, 7, 7, 8, 10, 76])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 3, 6, 10, 11]
(.force false [1, 2, 3, 6, 6, 10, 10, 11]
(.force true [4, 4, 4, 5, 7, 8, 9, 35]
(.force true [4, 5, 7, 8, 9, 9, 9, 49]
(.leaf false [1, 1, 1, 2, 3, 6, 10, 76])))))
(.force true [4, 4, 4, 5, 7, 8, 9, 11]
(.force true [4, 4, 5, 5, 7, 8, 9, 11]
(.force false [1, 1, 1, 2, 3, 6, 10, 52]
(.force false [1, 1, 1, 2, 3, 6, 52, 53]
(.leaf true [4, 5, 5, 5, 7, 8, 9, 76]))))))
(.force true [4, 4, 4, 5, 7, 8, 9, 10]
(.force true [4, 4, 5, 5, 7, 8, 9, 10]
(.force true [4, 5, 5, 5, 7, 8, 9, 10]
(.force false [1, 1, 1, 2, 3, 6, 51, 52]
(.force false [1, 1, 1, 2, 3, 51, 52, 53]
(.leaf true [4, 5, 7, 7, 7, 8, 9, 117]))))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 1, 2, 3, 7, 8, 9]
(.force false [1, 1, 2, 2, 3, 7, 8, 9]
(.force false [1, 2, 2, 2, 3, 7, 8, 9]
(.force false [1, 2, 3, 3, 3, 7, 8, 9]
(.force false [1, 1, 2, 3, 7, 7, 8, 9]
(.force false [1, 2, 3, 7, 7, 7, 8, 9]
(.force true [4, 4, 4, 5, 6, 32, 33, 34]
(.force true [4, 5, 6, 6, 6, 36, 38, 44]
(.leaf false [1, 1, 1, 2, 3, 7, 8, 122])))))))))
(.fork 10
(.force false [1, 1, 1, 2, 3, 7, 8, 10]
(.force false [1, 1, 2, 2, 3, 7, 8, 10]
(.force false [1, 1, 2, 3, 7, 7, 8, 10]
(.force false [1, 2, 3, 3, 7, 7, 8, 10]
(.force true [4, 4, 4, 5, 6, 9, 33, 34]
(.force true [4, 5, 6, 9, 9, 9, 39, 41]
(.leaf false [1, 1, 1, 2, 3, 7, 8, 99])))))))
(.fork 11
(.force false [1, 1, 1, 2, 3, 7, 8, 11]
(.force false [1, 2, 3, 7, 7, 7, 8, 11]
(.force true [4, 4, 4, 5, 6, 9, 10, 34]
(.force true [4, 5, 6, 9, 9, 10, 10, 46]
(.leaf false [1, 1, 1, 2, 3, 7, 8, 76])))))
(.force true [4, 4, 4, 5, 6, 9, 10, 11]
(.force true [4, 4, 5, 5, 6, 9, 10, 11]
(.force false [1, 1, 1, 2, 3, 7, 8, 53]
(.force false [1, 1, 1, 2, 3, 7, 53, 54]
(.leaf true [4, 5, 6, 6, 6, 9, 10, 76]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 1, 2, 3, 7, 9, 10]
(.force false [1, 1, 2, 2, 3, 7, 9, 10]
(.force false [1, 2, 2, 3, 7, 7, 9, 10]
(.force false [1, 2, 3, 7, 7, 7, 9, 10]
(.force true [4, 4, 4, 5, 6, 8, 34, 35]
(.force true [4, 5, 6, 6, 8, 8, 41, 46]
(.leaf false [1, 1, 1, 2, 3, 7, 9, 100])))))))
(.fork 11
(.force false [1, 1, 1, 2, 3, 7, 9, 11]
(.force false [1, 2, 3, 7, 7, 7, 9, 11]
(.force true [4, 4, 4, 5, 6, 8, 10, 35]
(.force true [4, 5, 6, 8, 10, 10, 10, 47]
(.leaf false [1, 1, 1, 2, 3, 7, 9, 76])))))
(.force true [4, 4, 4, 5, 6, 8, 10, 11]
(.force true [4, 4, 5, 5, 6, 8, 10, 11]
(.force false [1, 1, 1, 2, 3, 7, 9, 52]
(.force false [1, 1, 1, 2, 3, 7, 52, 53]
(.leaf true [4, 5, 5, 6, 6, 8, 10, 76])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 3, 7, 10, 11]
(.force false [1, 2, 3, 7, 7, 10, 10, 11]
(.force true [4, 4, 4, 5, 6, 8, 9, 36]
(.force true [4, 5, 6, 8, 9, 9, 9, 51]
(.leaf false [1, 1, 1, 2, 3, 7, 10, 76])))))
(.force true [4, 4, 4, 5, 6, 8, 9, 11]
(.force true [4, 4, 5, 5, 6, 8, 9, 11]
(.force false [1, 1, 1, 2, 3, 7, 10, 51]
(.force false [1, 1, 1, 2, 3, 7, 51, 52]
(.leaf true [4, 5, 5, 5, 6, 8, 9, 76]))))))
(.force true [4, 4, 4, 5, 6, 8, 9, 10]
(.force true [4, 4, 5, 5, 6, 8, 9, 10]
(.force true [4, 5, 5, 5, 6, 8, 9, 10]
(.force false [1, 1, 1, 2, 3, 7, 50, 51]
(.force false [1, 1, 1, 2, 3, 50, 51, 52]
(.leaf true [4, 5, 5, 6, 8, 8, 9, 116])))))))))
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 1, 2, 3, 8, 9, 10]
(.force false [1, 1, 2, 2, 3, 8, 9, 10]
(.force false [1, 1, 2, 3, 8, 8, 9, 10]
(.force false [1, 2, 3, 8, 8, 8, 9, 10]
(.force true [4, 4, 4, 5, 6, 7, 35, 36]
(.force true [4, 5, 6, 6, 7, 7, 42, 49]
(.leaf false [1, 1, 1, 2, 3, 8, 9, 101])))))))
(.fork 11
(.force false [1, 1, 1, 2, 3, 8, 9, 11]
(.force false [1, 2, 3, 8, 9, 9, 9, 11]
(.force true [4, 4, 4, 5, 6, 7, 10, 36]
(.force true [4, 5, 6, 7, 7, 10, 10, 52]
(.leaf false [1, 1, 1, 2, 3, 8, 9, 76])))))
(.force true [4, 4, 4, 5, 6, 7, 10, 11]
(.force true [4, 4, 5, 5, 6, 7, 10, 11]
(.force false [1, 1, 1, 2, 3, 8, 9, 51]
(.force false [1, 1, 1, 2, 3, 8, 51, 52]
(.leaf true [4, 5, 5, 6, 6, 7, 10, 76])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 3, 8, 10, 11]
(.force false [1, 2, 3, 8, 8, 10, 10, 11]
(.force true [4, 4, 4, 5, 6, 7, 9, 37]
(.force true [4, 5, 6, 7, 9, 9, 9, 53]
(.leaf false [1, 1, 1, 2, 3, 8, 10, 76])))))
(.force true [4, 4, 4, 5, 6, 7, 9, 11]
(.force true [4, 4, 5, 5, 6, 7, 9, 11]
(.force false [1, 1, 1, 2, 3, 8, 10, 50]
(.force false [1, 1, 1, 2, 3, 8, 50, 51]
(.leaf true [4, 5, 5, 5, 6, 7, 9, 76]))))))
(.force true [4, 4, 4, 5, 6, 7, 9, 10]
(.force true [4, 4, 5, 5, 6, 7, 9, 10]
(.force true [4, 5, 5, 5, 6, 7, 9, 10]
(.force false [1, 1, 1, 2, 3, 8, 49, 50]
(.force false [1, 1, 1, 2, 3, 49, 50, 51]
(.leaf true [4, 5, 6, 6, 6, 7, 9, 115]))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 3, 9, 10, 11]
(.force false [1, 2, 3, 9, 10, 10, 11, 11]
(.force true [4, 4, 4, 5, 6, 7, 8, 38]
(.force true [4, 5, 6, 7, 8, 8, 8, 57]
(.leaf false [1, 1, 1, 2, 3, 9, 10, 76])))))
(.force true [4, 4, 4, 5, 6, 7, 8, 11]
(.force true [4, 4, 5, 5, 6, 7, 8, 11]
(.force false [1, 1, 1, 2, 3, 9, 10, 49]
(.force false [1, 1, 1, 2, 3, 9, 49, 50]
(.leaf true [4, 5, 5, 5, 6, 7, 8, 76]))))))
(.force true [4, 4, 4, 5, 6, 7, 8, 10]
(.force true [4, 4, 5, 5, 6, 7, 8, 10]
(.force true [4, 5, 5, 5, 6, 7, 8, 10]
(.force false [1, 1, 1, 2, 3, 9, 48, 49]
(.force false [1, 1, 1, 2, 3, 48, 49, 50]
(.leaf true [4, 5, 5, 6, 6, 7, 8, 114])))))))
(.force true [4, 4, 4, 5, 6, 7, 8, 9]
(.force true [4, 4, 5, 5, 6, 7, 8, 9]
(.force true [4, 5, 5, 5, 6, 7, 8, 9]
(.force false [1, 1, 1, 2, 3, 47, 48, 49]
(.force false [1, 1, 2, 3, 47, 47, 48, 49]
(.leaf true [4, 5, 6, 7, 8, 8, 8, 152]))))))))))))
(.fork 4
(.fork 5
(.fork 6
(.fork 7
(.force false [1, 1, 1, 2, 4, 5, 6, 7]
(.force false [1, 1, 2, 2, 4, 5, 6, 7]
(.force false [1, 2, 2, 2, 4, 5, 6, 7]
(.force false [1, 1, 2, 4, 4, 5, 6, 7]
(.force false [1, 2, 2, 4, 4, 5, 6, 7]
(.force false [1, 2, 4, 4, 4, 5, 6, 7]
(.force false [1, 2, 2, 4, 5, 5, 6, 7]
(.force false [1, 2, 4, 4, 5, 5, 6, 7]
(.force false [1, 2, 4, 5, 5, 5, 6, 7]
(.force true [3, 3, 3, 27, 28, 29, 30, 31]
(.force true [3, 3, 3, 31, 33, 32, 34, 35]
(.leaf false [1, 1, 1, 2, 4, 5, 6, 154]))))))))))))
(.fork 8
(.force false [1, 1, 1, 2, 4, 5, 6, 8]
(.force false [1, 1, 2, 2, 4, 5, 6, 8]
(.force false [1, 2, 2, 2, 4, 5, 6, 8]
(.force false [1, 1, 2, 4, 4, 5, 6, 8]
(.force false [1, 2, 2, 4, 4, 5, 6, 8]
(.force false [1, 2, 4, 4, 4, 5, 6, 8]
(.force false [1, 2, 2, 4, 5, 5, 6, 8]
(.force true [3, 3, 3, 7, 28, 29, 30, 31]
(.force true [3, 7, 7, 7, 31, 32, 34, 33]
(.leaf false [1, 1, 1, 2, 4, 5, 6, 134]))))))))))
(.fork 9
(.force false [1, 1, 1, 2, 4, 5, 6, 9]
(.force false [1, 1, 2, 2, 4, 5, 6, 9]
(.force false [1, 2, 2, 2, 4, 5, 6, 9]
(.force false [1, 1, 2, 4, 4, 5, 6, 9]
(.force false [1, 2, 2, 4, 4, 5, 6, 9]
(.force false [1, 2, 4, 4, 4, 5, 6, 9]
(.force true [3, 3, 3, 7, 8, 29, 30, 31]
(.force true [3, 7, 8, 8, 8, 32, 33, 35]
(.leaf false [1, 1, 1, 2, 4, 5, 6, 114])))))))))
(.fork 10
(.force false [1, 1, 1, 2, 4, 5, 6, 10]
(.force false [1, 1, 2, 2, 4, 5, 6, 10]
(.force false [1, 1, 2, 4, 4, 5, 6, 10]
(.force false [1, 2, 4, 4, 4, 5, 6, 10]
(.force true [3, 3, 3, 7, 8, 9, 30, 31]
(.force true [3, 7, 8, 9, 9, 9, 33, 36]
(.leaf false [1, 1, 1, 2, 4, 5, 6, 94])))))))
(.fork 11
(.force false [1, 1, 1, 2, 4, 5, 6, 11]
(.force false [1, 2, 4, 4, 4, 5, 6, 11]
(.force true [3, 3, 3, 7, 8, 9, 10, 31]
(.force true [3, 7, 8, 9, 10, 10, 10, 37]
(.leaf false [1, 1, 1, 2, 4, 5, 6, 74])))))
(.force true [3, 3, 3, 7, 8, 9, 10, 11]
(.force true [3, 3, 7, 7, 8, 9, 10, 11]
(.force false [1, 1, 1, 2, 4, 5, 6, 54]
(.force false [1, 1, 1, 2, 4, 5, 54, 58]
(.leaf true [3, 7, 7, 8, 8, 9, 10, 74]))))))))))
(.fork 7
(.fork 8
(.force false [1, 1, 1, 2, 4, 5, 7, 8]
(.force false [1, 1, 2, 2, 4, 5, 7, 8]
(.force false [1, 2, 2, 2, 4, 5, 7, 8]
(.force false [1, 1, 2, 4, 4, 5, 7, 8]
(.force false [1, 2, 4, 4, 4, 5, 7, 8]
(.force false [1, 2, 2, 4, 5, 5, 7, 8]
(.force false [1, 2, 4, 4, 5, 5, 7, 8]
(.force true [3, 3, 3, 6, 29, 30, 31, 32]
(.force true [3, 6, 6, 6, 32, 35, 34, 36]
(.leaf false [1, 1, 1, 2, 4, 5, 7, 137]))))))))))
(.fork 9
(.force false [1, 1, 1, 2, 4, 5, 7, 9]
(.force false [1, 1, 2, 2, 4, 5, 7, 9]
(.force false [1, 2, 2, 2, 4, 5, 7, 9]
(.force false [1, 1, 2, 4, 4, 5, 7, 9]
(.force false [1, 2, 4, 4, 4, 5, 7, 9]
(.force false [1, 2, 2, 4, 5, 5, 7, 9]
(.force true [3, 3, 3, 6, 8, 30, 31, 32]
(.force true [3, 6, 8, 8, 8, 33, 36, 35]
(.leaf false [1, 1, 1, 2, 4, 5, 7, 116])))))))))
(.fork 10
(.force false [1, 1, 1, 2, 4, 5, 7, 10]
(.force false [1, 1, 2, 2, 4, 5, 7, 10]
(.force false [1, 2, 2, 4, 4, 5, 7, 10]
(.force false [1, 2, 4, 4, 4, 5, 7, 10]
(.force true [3, 3, 3, 6, 8, 9, 31, 32]
(.force true [3, 6, 8, 9, 9, 9, 35, 37]
(.leaf false [1, 1, 1, 2, 4, 5, 7, 95])))))))
(.fork 11
(.force false [1, 1, 1, 2, 4, 5, 7, 11]
(.force false [1, 2, 4, 4, 5, 5, 7, 11]
(.force true [3, 3, 3, 6, 8, 9, 10, 32]
(.force true [3, 6, 8, 9, 10, 10, 10, 39]
(.leaf false [1, 1, 1, 2, 4, 5, 7, 74])))))
(.force true [3, 3, 3, 6, 8, 9, 10, 11]
(.force true [3, 3, 6, 6, 8, 9, 10, 11]
(.force false [1, 1, 1, 2, 4, 5, 7, 53]
(.force false [1, 1, 2, 2, 4, 5, 53, 56]
(.leaf true [3, 6, 6, 8, 8, 9, 10, 74])))))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 2, 4, 5, 8, 9]
(.force false [1, 1, 2, 2, 4, 5, 8, 9]
(.force false [1, 2, 2, 2, 4, 5, 8, 9]
(.force false [1, 2, 2, 4, 4, 5, 8, 9]
(.force false [1, 2, 4, 4, 4, 5, 8, 9]
(.force false [1, 2, 4, 4, 5, 5, 8, 9]
(.force true [3, 3, 3, 6, 7, 31, 32, 33]
(.force true [3, 6, 7, 7, 7, 35, 37, 38]
(.leaf false [1, 1, 1, 2, 4, 5, 8, 118])))))))))
(.fork 10
(.force false [1, 1, 1, 2, 4, 5, 8, 10]
(.force false [1, 1, 2, 2, 4, 5, 8, 10]
(.force false [1, 2, 4, 4, 4, 5, 8, 10]
(.force false [1, 2, 2, 4, 5, 5, 8, 10]
(.force true [3, 3, 3, 6, 7, 9, 32, 33]
(.force true [3, 6, 7, 9, 9, 9, 38, 37]
(.leaf false [1, 1, 1, 2, 4, 5, 8, 96])))))))
(.fork 11
(.force false [1, 1, 1, 2, 4, 5, 8, 11]
(.force false [1, 2, 4, 5, 5, 5, 8, 11]
(.force true [3, 3, 3, 6, 7, 9, 10, 33]
(.force true [3, 6, 7, 9, 10, 10, 10, 41]
(.leaf false [1, 1, 1, 2, 4, 5, 8, 74])))))
(.force true [3, 3, 3, 6, 7, 9, 10, 11]
(.force true [3, 3, 6, 6, 7, 9, 10, 11]
(.force false [1, 1, 1, 2, 4, 5, 8, 52]
(.force false [1, 1, 1, 2, 4, 5, 52, 55]
(.leaf true [3, 6, 6, 6, 7, 9, 10, 74]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 1, 2, 4, 5, 9, 10]
(.force false [1, 1, 2, 2, 4, 5, 9, 10]
(.force false [1, 2, 4, 4, 4, 5, 9, 10]
(.force false [1, 2, 4, 5, 5, 5, 9, 10]
(.force true [3, 3, 3, 6, 7, 8, 33, 34]
(.force true [3, 6, 7, 8, 8, 8, 39, 41]
(.leaf false [1, 1, 1, 2, 4, 5, 9, 97])))))))
(.fork 11
(.force false [1, 1, 1, 2, 4, 5, 9, 11]
(.force false [1, 2, 2, 4, 5, 9, 9, 11]
(.force true [3, 3, 3, 6, 7, 8, 10, 34]
(.force true [3, 6, 7, 8, 10, 10, 10, 43]
(.leaf false [1, 1, 1, 2, 4, 5, 9, 74])))))
(.force true [3, 3, 3, 6, 7, 8, 10, 11]
(.force true [3, 3, 6, 6, 7, 8, 10, 11]
(.force false [1, 1, 1, 2, 4, 5, 9, 51]
(.force false [1, 1, 2, 2, 4, 5, 51, 54]
(.leaf true [3, 6, 6, 6, 7, 8, 10, 74])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 4, 5, 10, 11]
(.force false [1, 2, 4, 4, 5, 10, 10, 11]
(.force true [3, 3, 3, 6, 7, 8, 9, 35]
(.force true [3, 6, 7, 8, 9, 9, 9, 47]
(.leaf false [1, 1, 1, 2, 4, 5, 10, 74])))))
(.force true [3, 3, 3, 6, 7, 8, 9, 11]
(.force true [3, 3, 6, 6, 7, 8, 9, 11]
(.force false [1, 1, 1, 2, 4, 5, 10, 50]
(.force false [1, 2, 2, 2, 4, 5, 50, 53]
(.leaf true [3, 6, 6, 6, 7, 8, 9, 74]))))))
(.force true [3, 3, 3, 6, 7, 8, 9, 10]
(.force true [3, 3, 6, 6, 7, 8, 9, 10]
(.force false [1, 1, 1, 2, 4, 5, 49, 52]
(.force false [1, 1, 2, 4, 5, 49, 49, 52]
(.leaf true [3, 6, 7, 7, 8, 8, 9, 115]))))))))))
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 1, 2, 4, 6, 7, 8]
(.force false [1, 1, 2, 2, 4, 6, 7, 8]
(.force false [1, 2, 2, 2, 4, 6, 7, 8]
(.force false [1, 1, 2, 4, 4, 6, 7, 8]
(.force false [1, 2, 4, 4, 4, 6, 7, 8]
(.force false [1, 1, 2, 4, 6, 6, 7, 8]
(.force false [1, 2, 4, 6, 6, 6, 7, 8]
(.force true [3, 3, 3, 5, 30, 31, 32, 33]
(.force true [3, 5, 5, 5, 33, 36, 35, 40]
(.leaf false [1, 1, 1, 2, 4, 6, 7, 140]))))))))))
(.fork 9
(.force false [1, 1, 1, 2, 4, 6, 7, 9]
(.force false [1, 1, 2, 2, 4, 6, 7, 9]
(.force false [1, 2, 2, 2, 4, 6, 7, 9]
(.force false [1, 2, 2, 4, 4, 6, 7, 9]
(.force false [1, 2, 4, 4, 4, 6, 7, 9]
(.force false [1, 1, 2, 4, 6, 6, 7, 9]
(.force true [3, 3, 3, 5, 8, 31, 32, 33]
(.force true [3, 5, 8, 8, 8, 35, 37, 36]
(.leaf false [1, 1, 1, 2, 4, 6, 7, 118])))))))))
(.fork 10
(.force false [1, 1, 1, 2, 4, 6, 7, 10]
(.force false [1, 1, 2, 2, 4, 6, 7, 10]
(.force false [1, 2, 4, 4, 4, 6, 7, 10]
(.force false [1, 1, 2, 4, 6, 6, 7, 10]
(.force true [3, 3, 3, 5, 8, 9, 32, 33]
(.force true [3, 5, 8, 9, 9, 9, 38, 37]
(.leaf false [1, 1, 1, 2, 4, 6, 7, 96])))))))
(.fork 11
(.force false [1, 1, 1, 2, 4, 6, 7, 11]
(.force false [1, 2, 4, 4, 6, 6, 7, 11]
(.force true [3, 3, 3, 5, 8, 9, 10, 33]
(.force true [3, 5, 8, 9, 10, 10, 10, 41]
(.leaf false [1, 1, 1, 2, 4, 6, 7, 74])))))
(.force true [3, 3, 3, 5, 8, 9, 10, 11]
(.force true [3, 3, 5, 5, 8, 9, 10, 11]
(.force false [1, 1, 1, 2, 4, 6, 7, 52]
(.force false [1, 1, 2, 2, 4, 6, 52, 54]
(.leaf true [3, 5, 5, 8, 8, 9, 10, 74])))))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 2, 4, 6, 8, 9]
(.force false [1, 1, 2, 2, 4, 6, 8, 9]
(.force false [1, 2, 2, 2, 4, 6, 8, 9]
(.force false [1, 2, 2, 4, 4, 6, 8, 9]
(.force false [1, 2, 4, 4, 4, 6, 8, 9]
(.force false [1, 2, 4, 4, 6, 6, 8, 9]
(.force true [3, 3, 3, 5, 7, 32, 33, 34]
(.force true [3, 5, 7, 7, 7, 36, 38, 40]
(.leaf false [1, 1, 1, 2, 4, 6, 8, 120])))))))))
(.fork 10
(.force false [1, 1, 1, 2, 4, 6, 8, 10]
(.force false [1, 1, 2, 2, 4, 6, 8, 10]
(.force false [1, 2, 2, 4, 4, 6, 8, 10]
(.force false [1, 2, 4, 4, 6, 6, 8, 10]
(.force true [3, 3, 3, 5, 7, 9, 33, 34]
(.force true [3, 5, 7, 9, 9, 9, 37, 41]
(.leaf false [1, 1, 1, 2, 4, 6, 8, 97])))))))
(.fork 11
(.force false [1, 1, 1, 2, 4, 6, 8, 11]
(.force false [1, 2, 4, 6, 6, 6, 8, 11]
(.force true [3, 3, 3, 5, 7, 9, 10, 34]
(.force true [3, 5, 7, 9, 9, 10, 10, 44]
(.leaf false [1, 1, 1, 2, 4, 6, 8, 74])))))
(.force true [3, 3, 3, 5, 7, 9, 10, 11]
(.force true [3, 3, 5, 5, 7, 9, 10, 11]
(.force false [1, 1, 1, 2, 4, 6, 8, 51]
(.force false [1, 1, 2, 2, 4, 6, 51, 53]
(.leaf true [3, 5, 5, 7, 7, 9, 10, 74]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 1, 2, 4, 6, 9, 10]
(.force false [1, 1, 2, 2, 4, 6, 9, 10]
(.force false [1, 2, 4, 4, 4, 6, 9, 10]
(.force false [1, 2, 4, 6, 6, 6, 9, 10]
(.force true [3, 3, 3, 5, 7, 8, 34, 35]
(.force true [3, 5, 7, 7, 8, 8, 40, 44]
(.leaf false [1, 1, 1, 2, 4, 6, 9, 98])))))))
(.fork 11
(.force false [1, 1, 1, 2, 4, 6, 9, 11]
(.force false [1, 2, 4, 6, 6, 6, 9, 11]
(.force true [3, 3, 3, 5, 7, 8, 10, 35]
(.force true [3, 5, 7, 8, 10, 10, 10, 45]
(.leaf false [1, 1, 1, 2, 4, 6, 9, 74])))))
(.force true [3, 3, 3, 5, 7, 8, 10, 11]
(.force true [3, 3, 5, 5, 7, 8, 10, 11]
(.force false [1, 1, 1, 2, 4, 6, 9, 50]
(.force false [1, 1, 1, 2, 4, 6, 50, 52]
(.leaf true [3, 5, 5, 5, 7, 8, 10, 74])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 4, 6, 10, 11]
(.force false [1, 2, 4, 6, 6, 10, 10, 11]
(.force true [3, 3, 3, 5, 7, 8, 9, 36]
(.force true [3, 5, 7, 8, 8, 9, 9, 50]
(.leaf false [1, 1, 1, 2, 4, 6, 10, 74])))))
(.force true [3, 3, 3, 5, 7, 8, 9, 11]
(.force true [3, 3, 5, 5, 7, 8, 9, 11]
(.force false [1, 1, 1, 2, 4, 6, 10, 49]
(.force false [1, 1, 2, 2, 4, 6, 49, 51]
(.leaf true [3, 5, 5, 5, 7, 8, 9, 74]))))))
(.force true [3, 3, 3, 5, 7, 8, 9, 10]
(.force true [3, 3, 5, 5, 7, 8, 9, 10]
(.force true [3, 5, 5, 5, 7, 8, 9, 10]
(.force false [1, 1, 1, 2, 4, 6, 48, 50]
(.force false [1, 1, 1, 2, 4, 48, 50, 52]
(.leaf true [3, 5, 7, 7, 7, 8, 9, 113]))))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 1, 2, 4, 7, 8, 9]
(.force false [1, 1, 2, 2, 4, 7, 8, 9]
(.force false [1, 2, 2, 2, 4, 7, 8, 9]
(.force false [1, 2, 4, 4, 4, 7, 8, 9]
(.force false [1, 2, 2, 4, 7, 7, 8, 9]
(.force false [1, 2, 4, 4, 7, 7, 8, 9]
(.force true [3, 3, 3, 5, 6, 33, 34, 35]
(.force true [3, 5, 5, 6, 6, 39, 40, 42]
(.leaf false [1, 1, 1, 2, 4, 7, 8, 122])))))))))
(.fork 10
(.force false [1, 1, 1, 2, 4, 7, 8, 10]
(.force false [1, 1, 2, 2, 4, 7, 8, 10]
(.force false [1, 2, 4, 4, 4, 7, 8, 10]
(.force false [1, 2, 2, 4, 7, 7, 8, 10]
(.force true [3, 3, 3, 5, 6, 9, 34, 35]
(.force true [3, 5, 6, 9, 9, 9, 40, 41]
(.leaf false [1, 1, 1, 2, 4, 7, 8, 98])))))))
(.fork 11
(.force false [1, 1, 1, 2, 4, 7, 8, 11]
(.force false [1, 2, 4, 7, 7, 7, 8, 11]
(.force true [3, 3, 3, 5, 6, 9, 10, 35]
(.force true [3, 5, 6, 9, 9, 9, 10, 47]
(.leaf false [1, 1, 1, 2, 4, 7, 8, 74])))))
(.force true [3, 3, 3, 5, 6, 9, 10, 11]
(.force true [3, 3, 5, 5, 6, 9, 10, 11]
(.force false [1, 1, 1, 2, 4, 7, 8, 50]
(.force false [1, 1, 1, 2, 4, 7, 50, 52]
(.leaf true [3, 5, 5, 6, 6, 9, 10, 74]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 1, 2, 4, 7, 9, 10]
(.force false [1, 1, 2, 2, 4, 7, 9, 10]
(.force false [1, 2, 2, 4, 7, 7, 9, 10]
(.force false [1, 2, 4, 4, 7, 7, 9, 10]
(.force true [3, 3, 3, 5, 6, 8, 35, 36]
(.force true [3, 5, 6, 8, 8, 8, 42, 44]
(.leaf false [1, 1, 1, 2, 4, 7, 9, 99])))))))
(.fork 11
(.force false [1, 1, 1, 2, 4, 7, 9, 11]
(.force false [1, 2, 4, 4, 7, 9, 9, 11]
(.force true [3, 3, 3, 5, 6, 8, 10, 36]
(.force true [3, 5, 6, 8, 10, 10, 10, 47]
(.leaf false [1, 1, 1, 2, 4, 7, 9, 74])))))
(.force true [3, 3, 3, 5, 6, 8, 10, 11]
(.force true [3, 3, 5, 5, 6, 8, 10, 11]
(.force false [1, 1, 1, 2, 4, 7, 9, 49]
(.force false [1, 1, 1, 2, 4, 7, 49, 51]
(.leaf true [3, 5, 5, 5, 6, 8, 10, 74])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 4, 7, 10, 11]
(.force false [1, 2, 4, 7, 7, 10, 10, 11]
(.force true [3, 3, 3, 5, 6, 8, 9, 37]
(.force true [3, 5, 6, 8, 8, 9, 9, 52]
(.leaf false [1, 1, 1, 2, 4, 7, 10, 74])))))
(.force true [3, 3, 3, 5, 6, 8, 9, 11]
(.force true [3, 3, 5, 5, 6, 8, 9, 11]
(.force false [1, 1, 1, 2, 4, 7, 10, 48]
(.force false [1, 1, 2, 2, 4, 7, 48, 50]
(.leaf true [3, 5, 5, 5, 6, 8, 9, 74]))))))
(.force true [3, 3, 3, 5, 6, 8, 9, 10]
(.force true [3, 3, 5, 5, 6, 8, 9, 10]
(.force true [3, 5, 6, 8, 9, 9, 10, 10]
(.force true [3, 5, 6, 8, 9, 10, 10, 10]
(.force false [1, 1, 1, 2, 4, 7, 47, 49]
(.force false [1, 2, 4, 7, 7, 7, 60, 61]
(.leaf true [3, 3, 3, 5, 6, 8, 9, 112]))))))))))
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 1, 2, 4, 8, 9, 10]
(.force false [1, 1, 2, 2, 4, 8, 9, 10]
(.force false [1, 2, 4, 4, 4, 8, 9, 10]
(.force false [1, 2, 4, 8, 8, 8, 9, 10]
(.force true [3, 3, 3, 5, 6, 7, 36, 37]
(.force true [3, 5, 6, 6, 7, 7, 42, 50]
(.leaf false [1, 1, 1, 2, 4, 8, 9, 100])))))))
(.fork 11
(.force false [1, 1, 1, 2, 4, 8, 9, 11]
(.force false [1, 2, 4, 8, 8, 9, 9, 11]
(.force true [3, 3, 3, 5, 6, 7, 10, 37]
(.force true [3, 5, 6, 7, 7, 10, 10, 52]
(.leaf false [1, 1, 1, 2, 4, 8, 9, 74])))))
(.force true [3, 3, 3, 5, 6, 7, 10, 11]
(.force true [3, 3, 5, 5, 6, 7, 10, 11]
(.force false [1, 1, 1, 2, 4, 8, 9, 48]
(.force false [1, 1, 1, 2, 4, 8, 48, 50]
(.leaf true [3, 5, 5, 5, 6, 7, 10, 74])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 4, 8, 10, 11]
(.force false [1, 2, 4, 8, 10, 10, 10, 11]
(.force true [3, 3, 3, 5, 6, 7, 9, 38]
(.force true [3, 5, 6, 6, 7, 9, 9, 56]
(.leaf false [1, 1, 1, 2, 4, 8, 10, 74])))))
(.force true [3, 3, 3, 5, 6, 7, 9, 11]
(.force true [3, 3, 5, 5, 6, 7, 9, 11]
(.force false [1, 1, 1, 2, 4, 8, 10, 47]
(.force false [1, 1, 2, 2, 4, 8, 47, 49]
(.leaf true [3, 5, 5, 5, 6, 7, 9, 74]))))))
(.force true [3, 3, 3, 5, 6, 7, 9, 10]
(.force true [3, 3, 5, 5, 6, 7, 9, 10]
(.force true [3, 5, 6, 7, 7, 9, 10, 10]
(.force true [3, 5, 6, 7, 9, 9, 10, 10]
(.force false [1, 1, 1, 2, 4, 8, 46, 48]
(.force false [1, 2, 4, 8, 8, 8, 57, 59]
(.leaf true [3, 3, 3, 5, 6, 7, 9, 111])))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 4, 9, 10, 11]
(.force false [1, 2, 4, 9, 10, 10, 10, 11]
(.force true [3, 3, 3, 5, 6, 7, 8, 39]
(.force true [3, 5, 6, 7, 8, 8, 8, 57]
(.leaf false [1, 1, 1, 2, 4, 9, 10, 74])))))
(.force true [3, 3, 3, 5, 6, 7, 8, 11]
(.force true [3, 3, 5, 5, 6, 7, 8, 11]
(.force false [1, 1, 1, 2, 4, 9, 10, 46]
(.force false [1, 1, 2, 2, 4, 9, 46, 48]
(.leaf true [3, 5, 5, 5, 6, 7, 8, 74]))))))
(.force true [3, 3, 3, 5, 6, 7, 8, 10]
(.force true [3, 3, 5, 5, 6, 7, 8, 10]
(.force true [3, 5, 6, 7, 8, 8, 8, 10]
(.force true [3, 5, 6, 7, 7, 8, 10, 10]
(.force false [1, 1, 1, 2, 4, 9, 45, 47]
(.force false [1, 2, 4, 9, 9, 9, 55, 56]
(.leaf true [3, 3, 3, 5, 6, 7, 8, 110]))))))))
(.force true [3, 3, 3, 5, 6, 7, 8, 9]
(.force true [3, 3, 5, 5, 6, 7, 8, 9]
(.force true [3, 5, 5, 5, 6, 7, 8, 9]
(.force true [3, 3, 5, 6, 6, 7, 8, 9]
(.force false [1, 1, 1, 2, 4, 44, 46, 48]
(.force false [1, 1, 2, 4, 44, 44, 46, 47]
(.leaf true [3, 5, 6, 6, 7, 7, 8, 147]))))))))))))
(.fork 5
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 1, 2, 5, 6, 7, 8]
(.force false [1, 1, 2, 2, 5, 6, 7, 8]
(.force false [1, 2, 2, 2, 5, 6, 7, 8]
(.force false [1, 1, 2, 5, 5, 6, 7, 8]
(.force false [1, 2, 2, 5, 5, 6, 7, 8]
(.force false [1, 2, 5, 5, 5, 6, 7, 8]
(.force false [1, 2, 2, 5, 6, 6, 7, 8]
(.force false [1, 2, 5, 5, 6, 6, 7, 8]
(.force true [3, 3, 3, 4, 31, 32, 33, 35]
(.force true [3, 4, 4, 4, 36, 39, 37, 40]
(.leaf false [1, 1, 1, 2, 5, 6, 7, 144])))))))))))
(.fork 9
(.force false [1, 1, 1, 2, 5, 6, 7, 9]
(.force false [1, 1, 2, 2, 5, 6, 7, 9]
(.force false [1, 2, 2, 2, 5, 6, 7, 9]
(.force false [1, 2, 5, 5, 5, 6, 7, 9]
(.force false [1, 2, 2, 5, 6, 6, 7, 9]
(.force true [3, 3, 3, 4, 8, 32, 33, 34]
(.force true [3, 4, 8, 8, 8, 34, 40, 38]
(.leaf false [1, 1, 1, 2, 5, 6, 7, 120]))))))))
(.fork 10
(.force false [1, 1, 1, 2, 5, 6, 7, 10]
(.force false [1, 1, 2, 2, 5, 6, 7, 10]
(.force false [1, 1, 2, 5, 5, 6, 7, 10]
(.force false [1, 2, 5, 5, 5, 6, 7, 10]
(.force true [3, 3, 3, 4, 8, 9, 33, 34]
(.force true [3, 4, 8, 9, 9, 9, 37, 41]
(.leaf false [1, 1, 1, 2, 5, 6, 7, 97])))))))
(.fork 11
(.force false [1, 1, 1, 2, 5, 6, 7, 11]
(.force false [1, 2, 5, 5, 6, 6, 7, 11]
(.force true [3, 3, 3, 4, 8, 9, 10, 34]
(.force true [3, 4, 8, 9, 10, 10, 10, 43]
(.leaf false [1, 1, 1, 2, 5, 6, 7, 74])))))
(.force true [3, 3, 3, 4, 8, 9, 10, 11]
(.force true [3, 3, 4, 4, 8, 9, 10, 11]
(.force false [1, 1, 1, 2, 5, 6, 7, 51]
(.force false [1, 1, 1, 2, 5, 6, 51, 52]
(.leaf true [3, 3, 4, 8, 8, 9, 10, 74])))))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 2, 5, 6, 8, 9]
(.force false [1, 1, 2, 2, 5, 6, 8, 9]
(.force false [1, 2, 2, 2, 5, 6, 8, 9]
(.force false [1, 2, 2, 5, 5, 6, 8, 9]
(.force false [1, 2, 5, 5, 5, 6, 8, 9]
(.force false [1, 2, 2, 5, 6, 6, 8, 9]
(.force true [3, 3, 3, 4, 7, 33, 34, 35]
(.force true [3, 4, 7, 7, 7, 38, 41, 39]
(.leaf false [1, 1, 1, 2, 5, 6, 8, 122])))))))))
(.fork 10
(.force false [1, 1, 1, 2, 5, 6, 8, 10]
(.force false [1, 1, 2, 2, 5, 6, 8, 10]
(.force false [1, 2, 2, 5, 5, 6, 8, 10]
(.force false [1, 2, 5, 5, 5, 6, 8, 10]
(.force true [3, 3, 3, 4, 7, 9, 34, 35]
(.force true [3, 4, 7, 9, 9, 9, 39, 42]
(.leaf false [1, 1, 1, 2, 5, 6, 8, 98])))))))
(.fork 11
(.force false [1, 1, 1, 2, 5, 6, 8, 11]
(.force false [1, 2, 5, 6, 6, 6, 8, 11]
(.force true [3, 3, 3, 4, 7, 9, 10, 35]
(.force true [3, 4, 7, 9, 10, 10, 10, 45]
(.leaf false [1, 1, 1, 2, 5, 6, 8, 74])))))
(.force true [3, 3, 3, 4, 7, 9, 10, 11]
(.force true [3, 3, 4, 4, 7, 9, 10, 11]
(.force false [1, 1, 1, 2, 5, 6, 8, 50]
(.force false [1, 1, 1, 2, 5, 6, 50, 51]
(.leaf true [3, 3, 4, 7, 7, 9, 10, 74]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 1, 2, 5, 6, 9, 10]
(.force false [1, 1, 2, 2, 5, 6, 9, 10]
(.force false [1, 2, 5, 5, 5, 6, 9, 10]
(.force false [1, 2, 5, 5, 6, 6, 9, 10]
(.force true [3, 3, 3, 4, 7, 8, 35, 36]
(.force true [3, 4, 7, 7, 8, 8, 43, 44]
(.leaf false [1, 1, 1, 2, 5, 6, 9, 99])))))))
(.fork 11
(.force false [1, 1, 1, 2, 5, 6, 9, 11]
(.force false [1, 2, 5, 6, 6, 9, 9, 11]
(.force true [3, 3, 3, 4, 7, 8, 10, 36]
(.force true [3, 4, 7, 8, 8, 10, 10, 49]
(.leaf false [1, 1, 1, 2, 5, 6, 9, 74])))))
(.force true [3, 3, 3, 4, 7, 8, 10, 11]
(.force true [3, 3, 4, 4, 7, 8, 10, 11]
(.force false [1, 1, 1, 2, 5, 6, 9, 49]
(.force false [1, 1, 2, 2, 5, 6, 49, 50]
(.leaf true [3, 3, 4, 7, 7, 8, 10, 74])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 5, 6, 10, 11]
(.force false [1, 2, 5, 6, 6, 10, 10, 11]
(.force true [3, 3, 3, 4, 7, 8, 9, 37]
(.force true [3, 4, 7, 8, 9, 9, 9, 51]
(.leaf false [1, 1, 1, 2, 5, 6, 10, 74])))))
(.force true [3, 3, 3, 4, 7, 8, 9, 11]
(.force true [3, 3, 4, 4, 7, 8, 9, 11]
(.force false [1, 1, 1, 2, 5, 6, 10, 48]
(.force false [1, 1, 1, 2, 5, 6, 48, 49]
(.leaf true [3, 4, 4, 4, 7, 8, 9, 74]))))))
(.force true [3, 3, 3, 4, 7, 8, 9, 10]
(.force true [3, 3, 4, 4, 7, 8, 9, 10]
(.force true [3, 4, 4, 4, 7, 8, 9, 10]
(.force false [1, 1, 1, 2, 5, 6, 47, 48]
(.force false [1, 2, 2, 2, 5, 47, 48, 49]
(.leaf true [3, 4, 7, 7, 7, 8, 9, 111]))))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 1, 2, 5, 7, 8, 9]
(.force false [1, 1, 2, 2, 5, 7, 8, 9]
(.force false [1, 2, 2, 2, 5, 7, 8, 9]
(.force false [1, 1, 2, 5, 5, 7, 8, 9]
(.force false [1, 2, 5, 5, 5, 7, 8, 9]
(.force false [1, 2, 5, 5, 7, 7, 8, 9]
(.force true [3, 3, 3, 4, 6, 34, 35, 36]
(.force true [3, 4, 6, 6, 6, 38, 42, 44]
(.leaf false [1, 1, 1, 2, 5, 7, 8, 124])))))))))
(.fork 10
(.force false [1, 1, 1, 2, 5, 7, 8, 10]
(.force false [1, 1, 2, 2, 5, 7, 8, 10]
(.force false [1, 2, 5, 5, 5, 7, 8, 10]
(.force false [1, 1, 2, 5, 7, 7, 8, 10]
(.force true [3, 3, 3, 4, 6, 9, 35, 36]
(.force true [3, 4, 6, 9, 9, 9, 43, 41]
(.leaf false [1, 1, 1, 2, 5, 7, 8, 99])))))))
(.fork 11
(.force false [1, 1, 1, 2, 5, 7, 8, 11]
(.force false [1, 2, 5, 7, 7, 7, 8, 11]
(.force true [3, 3, 3, 4, 6, 9, 10, 36]
(.force true [3, 4, 6, 9, 9, 10, 10, 48]
(.leaf false [1, 1, 1, 2, 5, 7, 8, 74])))))
(.force true [3, 3, 3, 4, 6, 9, 10, 11]
(.force true [3, 3, 4, 4, 6, 9, 10, 11]
(.force false [1, 1, 1, 2, 5, 7, 8, 49]
(.force false [1, 1, 1, 2, 5, 7, 49, 50]
(.leaf true [3, 4, 4, 6, 6, 9, 10, 74]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 1, 2, 5, 7, 9, 10]
(.force false [1, 1, 2, 2, 5, 7, 9, 10]
(.force false [1, 2, 2, 5, 7, 7, 9, 10]
(.force false [1, 2, 5, 5, 7, 7, 9, 10]
(.force true [3, 3, 3, 4, 6, 8, 36, 37]
(.force true [3, 4, 6, 8, 8, 8, 43, 46]
(.leaf false [1, 1, 1, 2, 5, 7, 9, 100])))))))
(.fork 11
(.force false [1, 1, 1, 2, 5, 7, 9, 11]
(.force false [1, 2, 5, 7, 7, 7, 9, 11]
(.force true [3, 3, 3, 4, 6, 8, 10, 37]
(.force true [3, 4, 6, 8, 10, 10, 10, 49]
(.leaf false [1, 1, 1, 2, 5, 7, 9, 74])))))
(.force true [3, 3, 3, 4, 6, 8, 10, 11]
(.force true [3, 3, 4, 4, 6, 8, 10, 11]
(.force false [1, 1, 1, 2, 5, 7, 9, 48]
(.force false [1, 1, 1, 2, 5, 7, 48, 49]
(.leaf true [3, 3, 4, 6, 6, 8, 10, 74])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 5, 7, 10, 11]
(.force false [1, 2, 5, 7, 7, 10, 10, 11]
(.force true [3, 3, 3, 4, 6, 8, 9, 38]
(.force true [3, 4, 6, 8, 9, 9, 9, 53]
(.leaf false [1, 1, 1, 2, 5, 7, 10, 74])))))
(.force true [3, 3, 3, 4, 6, 8, 9, 11]
(.force true [3, 3, 4, 4, 6, 8, 9, 11]
(.force false [1, 1, 1, 2, 5, 7, 10, 47]
(.force false [1, 1, 1, 2, 5, 7, 47, 48]
(.leaf true [3, 4, 4, 4, 6, 8, 9, 74]))))))
(.force true [3, 3, 3, 4, 6, 8, 9, 10]
(.force true [3, 3, 4, 4, 6, 8, 9, 10]
(.force true [3, 4, 6, 8, 9, 9, 9, 10]
(.force true [3, 4, 6, 8, 9, 9, 10, 10]
(.force false [1, 1, 1, 2, 5, 7, 46, 47]
(.force false [1, 2, 5, 7, 7, 7, 58, 59]
(.leaf true [3, 3, 3, 4, 6, 8, 9, 110]))))))))))
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 1, 2, 5, 8, 9, 10]
(.force false [1, 1, 2, 2, 5, 8, 9, 10]
(.force false [1, 2, 5, 5, 5, 8, 9, 10]
(.force false [1, 2, 5, 8, 8, 8, 9, 10]
(.force true [3, 3, 3, 4, 6, 7, 37, 38]
(.force true [3, 4, 6, 6, 6, 7, 45, 51]
(.leaf false [1, 1, 1, 2, 5, 8, 9, 101])))))))
(.fork 11
(.force false [1, 1, 1, 2, 5, 8, 9, 11]
(.force false [1, 2, 5, 8, 9, 9, 9, 11]
(.force true [3, 3, 3, 4, 6, 7, 10, 38]
(.force true [3, 4, 6, 7, 7, 10, 10, 54]
(.leaf false [1, 1, 1, 2, 5, 8, 9, 74])))))
(.force true [3, 3, 3, 4, 6, 7, 10, 11]
(.force true [3, 3, 4, 4, 6, 7, 10, 11]
(.force false [1, 1, 1, 2, 5, 8, 9, 47]
(.force false [1, 1, 1, 2, 5, 8, 47, 48]
(.leaf true [3, 3, 4, 6, 6, 7, 10, 74])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 5, 8, 10, 11]
(.force false [1, 2, 5, 8, 8, 10, 10, 11]
(.force true [3, 3, 3, 4, 6, 7, 9, 39]
(.force true [3, 4, 6, 7, 9, 9, 9, 55]
(.leaf false [1, 1, 1, 2, 5, 8, 10, 74])))))
(.force true [3, 3, 3, 4, 6, 7, 9, 11]
(.force true [3, 3, 4, 4, 6, 7, 9, 11]
(.force false [1, 1, 1, 2, 5, 8, 10, 46]
(.force false [1, 1, 1, 2, 5, 8, 46, 47]
(.leaf true [3, 4, 4, 4, 6, 7, 9, 74]))))))
(.force true [3, 3, 3, 4, 6, 7, 9, 10]
(.force true [3, 3, 4, 4, 6, 7, 9, 10]
(.force true [3, 4, 6, 7, 7, 9, 9, 10]
(.force true [3, 4, 6, 7, 9, 9, 9, 10]
(.force false [1, 1, 1, 2, 5, 8, 45, 46]
(.force false [1, 2, 5, 8, 8, 8, 55, 57]
(.leaf true [3, 3, 3, 4, 6, 7, 9, 109])))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 5, 9, 10, 11]
(.force false [1, 2, 5, 9, 10, 10, 11, 11]
(.force true [3, 3, 3, 4, 6, 7, 8, 40]
(.force true [3, 4, 6, 7, 8, 8, 8, 59]
(.leaf false [1, 1, 1, 2, 5, 9, 10, 74])))))
(.force true [3, 3, 3, 4, 6, 7, 8, 11]
(.force true [3, 4, 6, 7, 8, 11, 11, 11]
(.force false [1, 1, 1, 2, 5, 9, 10, 45]
(.force false [1, 2, 5, 9, 10, 10, 10, 61]
(.leaf true [3, 3, 3, 4, 6, 7, 8, 74]))))))
(.force true [3, 3, 3, 4, 6, 7, 8, 10]
(.force true [3, 3, 4, 4, 6, 7, 8, 10]
(.force true [3, 4, 6, 7, 7, 8, 8, 10]
(.force true [3, 4, 6, 7, 8, 8, 8, 10]
(.force false [1, 1, 1, 2, 5, 9, 44, 45]
(.force false [1, 2, 5, 9, 9, 9, 53, 54]
(.leaf true [3, 3, 3, 4, 6, 7, 8, 108]))))))))
(.force true [3, 3, 3, 4, 6, 7, 8, 9]
(.force true [3, 3, 4, 4, 6, 7, 8, 9]
(.force true [3, 4, 4, 4, 6, 7, 8, 9]
(.force true [3, 4, 6, 7, 7, 7, 8, 9]
(.force true [3, 4, 6, 7, 8, 8, 8, 9]
(.force true [3, 4, 6, 7, 8, 8, 9, 9]
(.force false [1, 1, 1, 2, 5, 43, 44, 45]
(.force false [1, 2, 5, 5, 5, 51, 53, 54]
(.leaf true [3, 3, 3, 4, 6, 7, 8, 142])))))))))))))
(.fork 6
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 1, 2, 6, 7, 8, 9]
(.force false [1, 1, 2, 2, 6, 7, 8, 9]
(.force false [1, 2, 2, 2, 6, 7, 8, 9]
(.force false [1, 1, 2, 6, 6, 7, 8, 9]
(.force false [1, 2, 6, 6, 6, 7, 8, 9]
(.force false [1, 2, 6, 6, 7, 7, 8, 9]
(.force true [3, 3, 3, 4, 5, 35, 36, 37]
(.force true [3, 4, 4, 5, 5, 40, 45, 46]
(.leaf false [1, 1, 1, 2, 6, 7, 8, 126])))))))))
(.fork 10
(.force false [1, 1, 1, 2, 6, 7, 8, 10]
(.force false [1, 1, 2, 2, 6, 7, 8, 10]
(.force false [1, 1, 2, 6, 6, 7, 8, 10]
(.force false [1, 2, 6, 6, 6, 7, 8, 10]
(.force true [3, 3, 3, 4, 5, 9, 36, 37]
(.force true [3, 4, 5, 9, 9, 9, 41, 46]
(.leaf false [1, 1, 1, 2, 6, 7, 8, 100])))))))
(.fork 11
(.force false [1, 1, 1, 2, 6, 7, 8, 11]
(.force false [1, 2, 6, 7, 7, 7, 8, 11]
(.force true [3, 3, 3, 4, 5, 9, 10, 37]
(.force true [3, 4, 5, 9, 10, 10, 10, 49]
(.leaf false [1, 1, 1, 2, 6, 7, 8, 74])))))
(.force true [3, 3, 3, 4, 5, 9, 10, 11]
(.force true [3, 3, 4, 4, 5, 9, 10, 11]
(.force false [1, 1, 1, 2, 6, 7, 8, 48]
(.force false [1, 1, 1, 2, 6, 7, 48, 49]
(.leaf true [3, 4, 5, 5, 5, 9, 10, 74]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 1, 2, 6, 7, 9, 10]
(.force false [1, 1, 2, 2, 6, 7, 9, 10]
(.force false [1, 2, 6, 6, 6, 7, 9, 10]
(.force false [1, 2, 6, 6, 7, 7, 9, 10]
(.force true [3, 3, 3, 4, 5, 8, 37, 38]
(.force true [3, 4, 5, 5, 8, 8, 47, 48]
(.leaf false [1, 1, 1, 2, 6, 7, 9, 101])))))))
(.fork 11
(.force false [1, 1, 1, 2, 6, 7, 9, 11]
(.force false [1, 2, 6, 6, 7, 9, 9, 11]
(.force true [3, 3, 3, 4, 5, 8, 10, 38]
(.force true [3, 4, 5, 8, 10, 10, 10, 51]
(.leaf false [1, 1, 1, 2, 6, 7, 9, 74])))))
(.force true [3, 3, 3, 4, 5, 8, 10, 11]
(.force true [3, 3, 4, 4, 5, 8, 10, 11]
(.force false [1, 1, 1, 2, 6, 7, 9, 47]
(.force false [1, 1, 1, 2, 6, 7, 47, 48]
(.leaf true [3, 4, 4, 5, 5, 8, 10, 74])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 6, 7, 10, 11]
(.force false [1, 2, 6, 7, 10, 10, 10, 11]
(.force true [3, 3, 3, 4, 5, 8, 9, 39]
(.force true [3, 4, 5, 8, 8, 8, 9, 57]
(.leaf false [1, 1, 1, 2, 6, 7, 10, 74])))))
(.force true [3, 3, 3, 4, 5, 8, 9, 11]
(.force true [3, 3, 4, 4, 5, 8, 9, 11]
(.force false [1, 1, 1, 2, 6, 7, 10, 46]
(.force false [1, 1, 1, 2, 6, 7, 46, 47]
(.leaf true [3, 4, 4, 4, 5, 8, 9, 74]))))))
(.force true [3, 3, 3, 4, 5, 8, 9, 10]
(.force true [3, 3, 4, 4, 5, 8, 9, 10]
(.force true [3, 4, 5, 8, 8, 9, 9, 10]
(.force true [3, 4, 5, 8, 9, 9, 10, 10]
(.force false [1, 1, 1, 2, 6, 7, 45, 46]
(.force false [1, 2, 6, 7, 7, 7, 56, 58]
(.leaf true [3, 3, 3, 4, 5, 8, 9, 109]))))))))))
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 1, 2, 6, 8, 9, 10]
(.force false [1, 1, 2, 2, 6, 8, 9, 10]
(.force false [1, 2, 6, 6, 6, 8, 9, 10]
(.force false [1, 2, 6, 8, 8, 8, 9, 10]
(.force true [3, 3, 3, 4, 5, 7, 38, 39]
(.force true [3, 4, 4, 5, 7, 7, 48, 52]
(.leaf false [1, 1, 1, 2, 6, 8, 9, 102])))))))
(.fork 11
(.force false [1, 1, 1, 2, 6, 8, 9, 11]
(.force false [1, 2, 6, 8, 8, 8, 9, 11]
(.force true [3, 3, 3, 4, 5, 7, 10, 39]
(.force true [3, 4, 5, 7, 10, 10, 10, 53]
(.leaf false [1, 1, 1, 2, 6, 8, 9, 74])))))
(.force true [3, 3, 3, 4, 5, 7, 10, 11]
(.force true [3, 3, 4, 4, 5, 7, 10, 11]
(.force false [1, 1, 1, 2, 6, 8, 9, 46]
(.force false [1, 1, 1, 2, 6, 8, 46, 47]
(.leaf true [3, 4, 4, 5, 5, 7, 10, 74])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 6, 8, 10, 11]
(.force false [1, 2, 6, 8, 8, 10, 11, 11]
(.force true [3, 3, 3, 4, 5, 7, 9, 40]
(.force true [3, 4, 5, 7, 9, 9, 9, 57]
(.leaf false [1, 1, 1, 2, 6, 8, 10, 74])))))
(.force true [3, 3, 3, 4, 5, 7, 9, 11]
(.force true [3, 4, 5, 7, 9, 11, 11, 11]
(.force false [1, 1, 1, 2, 6, 8, 10, 45]
(.force false [1, 2, 6, 8, 10, 10, 10, 61]
(.leaf true [3, 3, 3, 4, 5, 7, 9, 74]))))))
(.force true [3, 3, 3, 4, 5, 7, 9, 10]
(.force true [3, 3, 4, 4, 5, 7, 9, 10]
(.force true [3, 4, 5, 7, 9, 9, 9, 10]
(.force true [3, 4, 5, 5, 7, 9, 10, 10]
(.force false [1, 1, 1, 2, 6, 8, 44, 45]
(.force false [1, 2, 6, 8, 8, 8, 56, 53]
(.leaf true [3, 3, 3, 4, 5, 7, 9, 108])))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 6, 9, 10, 11]
(.force false [1, 2, 6, 9, 10, 11, 11, 11]
(.force true [3, 3, 3, 4, 5, 7, 8, 41]
(.force true [3, 4, 5, 7, 8, 8, 8, 61]
(.leaf false [1, 1, 1, 2, 6, 9, 10, 74])))))
(.force true [3, 3, 3, 4, 5, 7, 8, 11]
(.force true [3, 4, 5, 7, 8, 11, 11, 11]
(.force false [1, 1, 1, 2, 6, 9, 10, 44]
(.force false [1, 2, 6, 9, 9, 10, 10, 60]
(.leaf true [3, 3, 3, 4, 5, 7, 8, 74]))))))
(.force true [3, 3, 3, 4, 5, 7, 8, 10]
(.force true [3, 3, 4, 4, 5, 7, 8, 10]
(.force true [3, 4, 5, 7, 7, 7, 8, 10]
(.force true [3, 4, 5, 7, 8, 8, 8, 10]
(.force false [1, 1, 1, 2, 6, 9, 43, 44]
(.force false [1, 2, 6, 9, 9, 9, 51, 53]
(.leaf true [3, 3, 3, 4, 5, 7, 8, 107]))))))))
(.force true [3, 3, 3, 4, 5, 7, 8, 9]
(.force true [3, 3, 4, 4, 5, 7, 8, 9]
(.force true [3, 4, 4, 4, 5, 7, 8, 9]
(.force true [3, 4, 5, 5, 7, 8, 8, 9]
(.force true [3, 4, 5, 7, 7, 8, 8, 9]
(.force true [3, 4, 5, 7, 8, 8, 8, 9]
(.force false [1, 1, 1, 2, 6, 42, 43, 44]
(.force false [1, 2, 6, 6, 6, 49, 51, 52]
(.leaf true [3, 3, 3, 4, 5, 7, 8, 140]))))))))))))
(.fork 7
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 1, 2, 7, 8, 9, 10]
(.force false [1, 1, 2, 2, 7, 8, 9, 10]
(.force false [1, 2, 7, 7, 7, 8, 9, 10]
(.force false [1, 2, 7, 7, 8, 8, 9, 10]
(.force true [3, 3, 3, 4, 5, 6, 39, 40]
(.force true [3, 4, 5, 5, 6, 6, 51, 52]
(.leaf false [1, 1, 1, 2, 7, 8, 9, 103])))))))
(.fork 11
(.force false [1, 1, 1, 2, 7, 8, 9, 11]
(.force false [1, 2, 7, 8, 8, 9, 9, 11]
(.force true [3, 3, 3, 4, 5, 6, 10, 40]
(.force true [3, 4, 5, 6, 10, 10, 10, 55]
(.leaf false [1, 1, 1, 2, 7, 8, 9, 74])))))
(.force true [3, 3, 3, 4, 5, 6, 10, 11]
(.force true [3, 3, 4, 4, 5, 6, 10, 11]
(.force false [1, 1, 1, 2, 7, 8, 9, 45]
(.force false [1, 1, 1, 2, 7, 8, 45, 46]
(.leaf true [3, 4, 4, 5, 5, 6, 10, 74])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 7, 8, 10, 11]
(.force false [1, 2, 7, 8, 10, 10, 10, 11]
(.force true [3, 3, 3, 4, 5, 6, 9, 41]
(.force true [3, 4, 5, 6, 9, 9, 9, 59]
(.leaf false [1, 1, 1, 2, 7, 8, 10, 74])))))
(.force true [3, 3, 3, 4, 5, 6, 9, 11]
(.force true [3, 4, 5, 6, 9, 11, 11, 11]
(.force false [1, 1, 1, 2, 7, 8, 10, 44]
(.force false [1, 2, 7, 8, 10, 10, 10, 60]
(.leaf true [3, 3, 4, 4, 5, 6, 9, 74]))))))
(.force true [3, 3, 3, 4, 5, 6, 9, 10]
(.force true [3, 3, 4, 4, 5, 6, 9, 10]
(.force true [3, 4, 5, 5, 6, 9, 9, 10]
(.force true [3, 4, 5, 6, 9, 9, 9, 10]
(.force false [1, 1, 1, 2, 7, 8, 43, 44]
(.force false [1, 2, 7, 8, 8, 8, 51, 55]
(.leaf true [3, 3, 3, 4, 5, 6, 9, 107])))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 7, 9, 10, 11]
(.force false [1, 1, 2, 2, 7, 9, 10, 11]
(.force true [3, 3, 3, 4, 5, 6, 8, 42]
(.force true [3, 4, 4, 4, 5, 6, 42, 43]
(.leaf false [1, 1, 2, 7, 7, 9, 10, 74])))))
(.force true [3, 3, 3, 4, 5, 6, 8, 11]
(.force true [3, 4, 5, 6, 8, 11, 11, 11]
(.force false [1, 1, 1, 2, 7, 9, 10, 43]
(.force false [1, 2, 7, 9, 9, 9, 10, 59]
(.leaf true [3, 3, 3, 4, 5, 6, 8, 74]))))))
(.force true [3, 3, 3, 4, 5, 6, 8, 10]
(.force true [3, 3, 4, 4, 5, 6, 8, 10]
(.force true [3, 4, 5, 5, 6, 8, 8, 10]
(.force true [3, 4, 5, 6, 8, 8, 8, 10]
(.force false [1, 1, 1, 2, 7, 9, 42, 43]
(.force false [1, 2, 7, 9, 9, 9, 49, 52]
(.leaf true [3, 3, 3, 4, 5, 6, 8, 106]))))))))
(.force true [3, 3, 3, 4, 5, 6, 8, 9]
(.force true [3, 3, 4, 4, 5, 6, 8, 9]
(.force true [3, 4, 4, 4, 5, 6, 8, 9]
(.force true [3, 4, 5, 6, 6, 6, 8, 9]
(.force true [3, 4, 5, 5, 6, 8, 8, 9]
(.force true [3, 4, 5, 6, 8, 8, 8, 9]
(.force false [1, 1, 1, 2, 7, 41, 42, 43]
(.force false [1, 2, 7, 7, 7, 47, 48, 51]
(.leaf true [3, 3, 3, 4, 5, 6, 8, 138])))))))))))
(.fork 8
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 2, 8, 9, 10, 11]
(.force false [1, 1, 2, 2, 8, 9, 10, 11]
(.force true [3, 3, 3, 4, 5, 6, 7, 43]
(.force true [3, 4, 4, 4, 5, 6, 43, 44]
(.leaf false [1, 1, 2, 8, 8, 9, 10, 74])))))
(.force true [3, 3, 3, 4, 5, 6, 7, 11]
(.force true [3, 4, 5, 6, 7, 11, 11, 11]
(.force false [1, 1, 1, 2, 8, 9, 10, 42]
(.force false [1, 2, 8, 8, 9, 9, 10, 58]
(.leaf true [3, 3, 3, 4, 5, 6, 7, 74]))))))
(.force true [3, 3, 3, 4, 5, 6, 7, 10]
(.force true [3, 3, 4, 4, 5, 6, 7, 10]
(.force true [3, 4, 5, 6, 6, 7, 7, 10]
(.force true [3, 4, 5, 5, 6, 7, 10, 10]
(.force false [1, 1, 1, 2, 8, 9, 41, 42]
(.force false [1, 2, 8, 9, 9, 9, 48, 50]
(.leaf true [3, 3, 3, 4, 5, 6, 7, 105]))))))))
(.force true [3, 3, 3, 4, 5, 6, 7, 9]
(.force true [3, 3, 4, 4, 5, 6, 7, 9]
(.force true [3, 4, 4, 4, 5, 6, 7, 9]
(.force true [3, 4, 5, 5, 6, 6, 7, 9]
(.force true [3, 4, 5, 6, 6, 7, 7, 9]
(.force true [3, 4, 5, 6, 7, 7, 7, 9]
(.force false [1, 1, 1, 2, 8, 40, 41, 42]
(.force false [1, 2, 8, 8, 8, 45, 47, 48]
(.leaf true [3, 3, 3, 4, 5, 6, 7, 136]))))))))))
(.force true [3, 3, 3, 4, 5, 6, 7, 8]
(.force true [3, 3, 4, 4, 5, 6, 7, 8]
(.force true [3, 4, 4, 4, 5, 6, 7, 8]
(.force true [3, 4, 4, 5, 5, 6, 7, 8]
(.force false [1, 1, 1, 2, 39, 40, 41, 42]
(.force false [1, 1, 2, 39, 39, 40, 41, 42]
(.leaf true [3, 4, 5, 6, 6, 7, 7, 167])))))))))))))
(.fork 3
(.fork 4
(.fork 5
(.fork 6
(.fork 7
(.force false [1, 1, 1, 3, 4, 5, 6, 7]
(.force false [1, 1, 3, 3, 4, 5, 6, 7]
(.force false [1, 3, 3, 3, 4, 5, 6, 7]
(.force false [1, 1, 3, 4, 4, 5, 6, 7]
(.force false [1, 3, 3, 4, 4, 5, 6, 7]
(.force false [1, 3, 4, 4, 4, 5, 6, 7]
(.force false [1, 3, 4, 4, 5, 5, 6, 7]
(.force false [1, 3, 4, 5, 5, 5, 6, 7]
(.force false [1, 3, 4, 5, 5, 6, 6, 7]
(.force true [2, 2, 2, 28, 30, 32, 31, 33]
(.force true [2, 2, 2, 33, 34, 35, 36, 37]
(.leaf false [1, 1, 1, 3, 4, 5, 6, 160]))))))))))))
(.fork 8
(.force false [1, 1, 1, 3, 4, 5, 6, 8]
(.force false [1, 1, 3, 3, 4, 5, 6, 8]
(.force false [1, 3, 3, 3, 4, 5, 6, 8]
(.force false [1, 1, 3, 4, 4, 5, 6, 8]
(.force false [1, 3, 4, 4, 4, 5, 6, 8]
(.force false [1, 3, 4, 4, 5, 5, 6, 8]
(.force true [2, 2, 2, 7, 29, 31, 33, 32]
(.force true [2, 7, 7, 7, 33, 32, 35, 36]
(.leaf false [1, 1, 1, 3, 4, 5, 6, 138])))))))))
(.fork 9
(.force false [1, 1, 1, 3, 4, 5, 6, 9]
(.force false [1, 1, 3, 3, 4, 5, 6, 9]
(.force false [1, 3, 3, 3, 4, 5, 6, 9]
(.force false [1, 3, 3, 4, 4, 5, 6, 9]
(.force false [1, 3, 4, 4, 4, 5, 6, 9]
(.force true [2, 2, 2, 7, 8, 30, 32, 34]
(.force true [2, 7, 8, 8, 8, 34, 35, 36]
(.leaf false [1, 1, 1, 3, 4, 5, 6, 117]))))))))
(.fork 10
(.force false [1, 1, 1, 3, 4, 5, 6, 10]
(.force false [1, 1, 3, 3, 4, 5, 6, 10]
(.force false [1, 3, 3, 3, 4, 5, 6, 10]
(.force false [1, 3, 3, 4, 4, 5, 6, 10]
(.force true [2, 2, 2, 7, 8, 9, 31, 33]
(.force true [2, 7, 8, 9, 9, 9, 35, 36]
(.leaf false [1, 1, 1, 3, 4, 5, 6, 94])))))))
(.fork 11
(.force false [1, 1, 1, 3, 4, 5, 6, 11]
(.force false [1, 3, 3, 4, 4, 5, 6, 11]
(.force true [2, 2, 2, 7, 8, 9, 10, 32]
(.force true [2, 7, 8, 9, 10, 10, 10, 37]
(.leaf false [1, 1, 1, 3, 4, 5, 6, 72])))))
(.force true [2, 2, 2, 7, 8, 9, 10, 11]
(.force false [1, 1, 1, 3, 4, 5, 6, 51]
(.force false [1, 1, 3, 4, 5, 6, 51, 51]
(.leaf true [2, 7, 7, 7, 8, 9, 10, 72])))))))))
(.fork 7
(.fork 8
(.force false [1, 1, 1, 3, 4, 5, 7, 8]
(.force false [1, 1, 3, 3, 4, 5, 7, 8]
(.force false [1, 3, 3, 3, 4, 5, 7, 8]
(.force false [1, 1, 3, 4, 4, 5, 7, 8]
(.force false [1, 3, 3, 4, 4, 5, 7, 8]
(.force false [1, 3, 4, 4, 4, 5, 7, 8]
(.force false [1, 3, 4, 5, 5, 5, 7, 8]
(.force true [2, 2, 2, 6, 30, 32, 34, 33]
(.force true [2, 6, 6, 6, 34, 35, 36, 38]
(.leaf false [1, 1, 1, 3, 4, 5, 7, 141]))))))))))
(.fork 9
(.force false [1, 1, 1, 3, 4, 5, 7, 9]
(.force false [1, 1, 3, 3, 4, 5, 7, 9]
(.force false [1, 3, 3, 3, 4, 5, 7, 9]
(.force false [1, 3, 3, 4, 4, 5, 7, 9]
(.force false [1, 3, 4, 4, 5, 5, 7, 9]
(.force true [2, 2, 2, 6, 8, 31, 33, 35]
(.force true [2, 6, 8, 8, 8, 35, 36, 38]
(.leaf false [1, 1, 1, 3, 4, 5, 7, 119]))))))))
(.fork 10
(.force false [1, 1, 1, 3, 4, 5, 7, 10]
(.force false [1, 1, 3, 3, 4, 5, 7, 10]
(.force false [1, 3, 3, 3, 4, 5, 7, 10]
(.force false [1, 3, 4, 4, 4, 5, 7, 10]
(.force true [2, 2, 2, 6, 8, 9, 32, 34]
(.force true [2, 6, 8, 9, 9, 9, 36, 38]
(.leaf false [1, 1, 1, 3, 4, 5, 7, 95])))))))
(.fork 11
(.force false [1, 1, 1, 3, 4, 5, 7, 11]
(.force false [1, 3, 4, 4, 4, 5, 7, 11]
(.force true [2, 2, 2, 6, 8, 9, 10, 33]
(.force true [2, 6, 8, 9, 10, 10, 10, 39]
(.leaf false [1, 1, 1, 3, 4, 5, 7, 72])))))
(.force true [2, 2, 2, 6, 8, 9, 10, 11]
(.force true [2, 2, 6, 6, 8, 9, 10, 11]
(.force false [1, 1, 1, 3, 4, 5, 7, 50]
(.force false [1, 1, 1, 3, 4, 5, 50, 54]
(.leaf true [2, 6, 6, 6, 8, 9, 10, 72])))))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 3, 4, 5, 8, 9]
(.force false [1, 1, 3, 3, 4, 5, 8, 9]
(.force false [1, 3, 3, 3, 4, 5, 8, 9]
(.force false [1, 3, 3, 4, 4, 5, 8, 9]
(.force false [1, 3, 4, 4, 4, 5, 8, 9]
(.force false [1, 3, 4, 5, 5, 5, 8, 9]
(.force true [2, 2, 2, 6, 7, 32, 34, 36]
(.force true [2, 6, 7, 7, 7, 37, 38, 40]
(.leaf false [1, 1, 1, 3, 4, 5, 8, 121])))))))))
(.fork 10
(.force false [1, 1, 1, 3, 4, 5, 8, 10]
(.force false [1, 1, 3, 3, 4, 5, 8, 10]
(.force false [1, 3, 3, 4, 4, 5, 8, 10]
(.force false [1, 3, 4, 4, 4, 5, 8, 10]
(.force true [2, 2, 2, 6, 7, 9, 33, 35]
(.force true [2, 6, 7, 9, 9, 9, 38, 39]
(.leaf false [1, 1, 1, 3, 4, 5, 8, 96])))))))
(.fork 11
(.force false [1, 1, 1, 3, 4, 5, 8, 11]
(.force false [1, 3, 4, 4, 5, 5, 8, 11]
(.force true [2, 2, 2, 6, 7, 9, 10, 34]
(.force true [2, 6, 7, 9, 10, 10, 10, 41]
(.leaf false [1, 1, 1, 3, 4, 5, 8, 72])))))
(.force true [2, 2, 2, 6, 7, 9, 10, 11]
(.force true [2, 2, 6, 7, 7, 9, 10, 11]
(.force false [1, 1, 1, 3, 4, 5, 8, 49]
(.force false [1, 1, 1, 3, 4, 5, 49, 54]
(.leaf true [2, 6, 6, 6, 7, 9, 10, 72]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 1, 3, 4, 5, 9, 10]
(.force false [1, 1, 3, 3, 4, 5, 9, 10]
(.force false [1, 3, 4, 4, 4, 5, 9, 10]
(.force false [1, 3, 4, 5, 5, 5, 9, 10]
(.force true [2, 2, 2, 6, 7, 8, 34, 36]
(.force true [2, 6, 7, 8, 8, 8, 40, 42]
(.leaf false [1, 1, 1, 3, 4, 5, 9, 97])))))))
(.fork 11
(.force false [1, 1, 1, 3, 4, 5, 9, 11]
(.force false [1, 3, 4, 5, 5, 5, 9, 11]
(.force true [2, 2, 2, 6, 7, 8, 10, 35]
(.force true [2, 6, 7, 8, 10, 10, 10, 43]
(.leaf false [1, 1, 1, 3, 4, 5, 9, 72])))))
(.force true [2, 2, 2, 6, 7, 8, 10, 11]
(.force true [2, 2, 6, 6, 7, 8, 10, 11]
(.force false [1, 1, 1, 3, 4, 5, 9, 48]
(.force false [1, 1, 3, 3, 4, 5, 48, 52]
(.leaf true [2, 6, 6, 6, 7, 8, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 3, 4, 5, 10, 11]
(.force false [1, 3, 3, 4, 5, 10, 10, 11]
(.force true [2, 2, 2, 6, 7, 8, 9, 36]
(.force true [2, 6, 7, 8, 9, 9, 9, 47]
(.leaf false [1, 1, 1, 3, 4, 5, 10, 72])))))
(.force true [2, 2, 2, 6, 7, 8, 9, 11]
(.force true [2, 6, 7, 8, 9, 11, 11, 11]
(.force false [1, 1, 1, 3, 4, 5, 10, 47]
(.force false [1, 3, 4, 5, 10, 10, 10, 65]
(.leaf true [2, 2, 2, 6, 7, 8, 9, 72]))))))
(.force true [2, 2, 2, 6, 7, 8, 9, 10]
(.force true [2, 2, 6, 6, 7, 8, 9, 10]
(.force false [1, 1, 1, 3, 4, 5, 46, 50]
(.force false [1, 1, 3, 4, 5, 46, 46, 50]
(.leaf true [2, 6, 6, 7, 7, 8, 9, 111]))))))))))
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 1, 3, 4, 6, 7, 8]
(.force false [1, 1, 3, 3, 4, 6, 7, 8]
(.force false [1, 3, 3, 3, 4, 6, 7, 8]
(.force false [1, 1, 3, 4, 4, 6, 7, 8]
(.force false [1, 3, 3, 4, 4, 6, 7, 8]
(.force false [1, 3, 4, 4, 4, 6, 7, 8]
(.force false [1, 3, 3, 4, 6, 6, 7, 8]
(.force false [1, 3, 4, 4, 6, 6, 7, 8]
(.force true [2, 2, 2, 5, 31, 33, 35, 34]
(.force true [2, 5, 5, 5, 36, 37, 38, 39]
(.leaf false [1, 1, 1, 3, 4, 6, 7, 144])))))))))))
(.fork 9
(.force false [1, 1, 1, 3, 4, 6, 7, 9]
(.force false [1, 1, 3, 3, 4, 6, 7, 9]
(.force false [1, 3, 3, 3, 4, 6, 7, 9]
(.force false [1, 3, 4, 4, 4, 6, 7, 9]
(.force false [1, 3, 3, 4, 6, 6, 7, 9]
(.force true [2, 2, 2, 5, 8, 32, 34, 36]
(.force true [2, 5, 8, 8, 8, 36, 38, 39]
(.leaf false [1, 1, 1, 3, 4, 6, 7, 121]))))))))
(.fork 10
(.force false [1, 1, 1, 3, 4, 6, 7, 10]
(.force false [1, 1, 3, 3, 4, 6, 7, 10]
(.force false [1, 3, 3, 4, 4, 6, 7, 10]
(.force false [1, 3, 4, 4, 4, 6, 7, 10]
(.force true [2, 2, 2, 5, 8, 9, 33, 35]
(.force true [2, 5, 8, 9, 9, 9, 38, 39]
(.leaf false [1, 1, 1, 3, 4, 6, 7, 96])))))))
(.fork 11
(.force false [1, 1, 1, 3, 4, 6, 7, 11]
(.force false [1, 3, 3, 4, 6, 6, 7, 11]
(.force true [2, 2, 2, 5, 8, 9, 10, 34]
(.force true [2, 5, 8, 9, 10, 10, 10, 41]
(.leaf false [1, 1, 1, 3, 4, 6, 7, 72])))))
(.force true [2, 2, 2, 5, 8, 9, 10, 11]
(.force true [2, 2, 5, 5, 8, 9, 10, 11]
(.force false [1, 1, 1, 3, 4, 6, 7, 49]
(.force false [1, 1, 3, 3, 4, 6, 49, 52]
(.leaf true [2, 5, 5, 8, 8, 9, 10, 72])))))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 3, 4, 6, 8, 9]
(.force false [1, 1, 3, 3, 4, 6, 8, 9]
(.force false [1, 3, 3, 3, 4, 6, 8, 9]
(.force false [1, 3, 3, 4, 4, 6, 8, 9]
(.force false [1, 3, 3, 4, 6, 6, 8, 9]
(.force false [1, 3, 4, 4, 6, 6, 8, 9]
(.force true [2, 2, 2, 5, 7, 33, 35, 37]
(.force true [2, 5, 7, 7, 7, 38, 40, 41]
(.leaf false [1, 1, 1, 3, 4, 6, 8, 123])))))))))
(.fork 10
(.force false [1, 1, 1, 3, 4, 6, 8, 10]
(.force false [1, 1, 3, 3, 4, 6, 8, 10]
(.force false [1, 3, 3, 4, 4, 6, 8, 10]
(.force false [1, 3, 3, 4, 6, 6, 8, 10]
(.force true [2, 2, 2, 5, 7, 9, 34, 36]
(.force true [2, 5, 7, 9, 9, 9, 39, 41]
(.leaf false [1, 1, 1, 3, 4, 6, 8, 97])))))))
(.fork 11
(.force false [1, 1, 1, 3, 4, 6, 8, 11]
(.force false [1, 3, 4, 4, 6, 6, 8, 11]
(.force true [2, 2, 2, 5, 7, 9, 10, 35]
(.force true [2, 5, 7, 9, 10, 10, 10, 43]
(.leaf false [1, 1, 1, 3, 4, 6, 8, 72])))))
(.force true [2, 2, 2, 5, 7, 9, 10, 11]
(.force true [2, 2, 5, 5, 7, 9, 10, 11]
(.force false [1, 1, 1, 3, 4, 6, 8, 48]
(.force false [1, 1, 1, 3, 4, 6, 48, 51]
(.leaf true [2, 5, 5, 5, 7, 9, 10, 72]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 1, 3, 4, 6, 9, 10]
(.force false [1, 1, 3, 3, 4, 6, 9, 10]
(.force false [1, 3, 3, 4, 6, 6, 9, 10]
(.force false [1, 3, 4, 4, 6, 6, 9, 10]
(.force true [2, 2, 2, 5, 7, 8, 35, 37]
(.force true [2, 5, 7, 8, 8, 8, 42, 43]
(.leaf false [1, 1, 1, 3, 4, 6, 9, 98])))))))
(.fork 11
(.force false [1, 1, 1, 3, 4, 6, 9, 11]
(.force false [1, 3, 4, 4, 6, 9, 9, 11]
(.force true [2, 2, 2, 5, 7, 8, 10, 36]
(.force true [2, 5, 7, 8, 8, 10, 10, 47]
(.leaf false [1, 1, 1, 3, 4, 6, 9, 72])))))
(.force true [2, 2, 2, 5, 7, 8, 10, 11]
(.force true [2, 2, 5, 5, 7, 8, 10, 11]
(.force false [1, 1, 1, 3, 4, 6, 9, 47]
(.force false [1, 1, 1, 3, 4, 6, 47, 50]
(.leaf true [2, 2, 5, 7, 7, 8, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 3, 4, 6, 10, 11]
(.force false [1, 3, 4, 4, 6, 10, 10, 11]
(.force true [2, 2, 2, 5, 7, 8, 9, 37]
(.force true [2, 5, 7, 8, 9, 9, 9, 49]
(.leaf false [1, 1, 1, 3, 4, 6, 10, 72])))))
(.force true [2, 2, 2, 5, 7, 8, 9, 11]
(.force true [2, 2, 5, 5, 7, 8, 9, 11]
(.force false [1, 1, 1, 3, 4, 6, 10, 46]
(.force false [1, 1, 3, 3, 4, 6, 46, 49]
(.leaf true [2, 5, 5, 5, 7, 8, 9, 72]))))))
(.force true [2, 2, 2, 5, 7, 8, 9, 10]
(.force true [2, 2, 5, 5, 7, 8, 9, 10]
(.force true [2, 5, 7, 8, 8, 9, 9, 10]
(.force true [2, 5, 7, 8, 9, 9, 10, 10]
(.force false [1, 1, 1, 3, 4, 6, 45, 48]
(.force false [1, 3, 4, 6, 6, 6, 58, 60]
(.leaf true [2, 2, 2, 5, 7, 8, 9, 109])))))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 1, 3, 4, 7, 8, 9]
(.force false [1, 1, 3, 3, 4, 7, 8, 9]
(.force false [1, 3, 3, 3, 4, 7, 8, 9]
(.force false [1, 3, 4, 4, 4, 7, 8, 9]
(.force false [1, 3, 3, 4, 7, 7, 8, 9]
(.force false [1, 3, 4, 4, 7, 7, 8, 9]
(.force true [2, 2, 2, 5, 6, 34, 36, 38]
(.force true [2, 5, 6, 6, 6, 40, 42, 43]
(.leaf false [1, 1, 1, 3, 4, 7, 8, 125])))))))))
(.fork 10
(.force false [1, 1, 1, 3, 4, 7, 8, 10]
(.force false [1, 1, 3, 3, 4, 7, 8, 10]
(.force false [1, 3, 3, 4, 4, 7, 8, 10]
(.force false [1, 3, 3, 4, 7, 7, 8, 10]
(.force true [2, 2, 2, 5, 6, 9, 35, 37]
(.force true [2, 5, 6, 9, 9, 9, 40, 43]
(.leaf false [1, 1, 1, 3, 4, 7, 8, 98])))))))
(.fork 11
(.force false [1, 1, 1, 3, 4, 7, 8, 11]
(.force false [1, 3, 4, 4, 7, 7, 8, 11]
(.force true [2, 2, 2, 5, 6, 9, 10, 36]
(.force true [2, 5, 6, 9, 10, 10, 10, 45]
(.leaf false [1, 1, 1, 3, 4, 7, 8, 72])))))
(.force true [2, 2, 2, 5, 6, 9, 10, 11]
(.force true [2, 2, 5, 5, 6, 9, 10, 11]
(.force false [1, 1, 1, 3, 4, 7, 8, 47]
(.force false [1, 1, 1, 3, 4, 7, 47, 50]
(.leaf true [2, 5, 5, 5, 6, 9, 10, 72]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 1, 3, 4, 7, 9, 10]
(.force false [1, 1, 3, 3, 4, 7, 9, 10]
(.force false [1, 3, 3, 3, 4, 7, 9, 10]
(.force false [1, 3, 4, 7, 7, 7, 9, 10]
(.force true [2, 2, 2, 5, 6, 8, 36, 38]
(.force true [2, 5, 6, 8, 8, 8, 40, 48]
(.leaf false [1, 1, 1, 3, 4, 7, 9, 99])))))))
(.fork 11
(.force false [1, 1, 1, 3, 4, 7, 9, 11]
(.force false [1, 3, 4, 7, 7, 7, 9, 11]
(.force true [2, 2, 2, 5, 6, 8, 10, 37]
(.force true [2, 5, 6, 8, 8, 10, 10, 49]
(.leaf false [1, 1, 1, 3, 4, 7, 9, 72])))))
(.force true [2, 2, 2, 5, 6, 8, 10, 11]
(.force true [2, 2, 5, 6, 6, 8, 10, 11]
(.force false [1, 1, 1, 3, 4, 7, 9, 46]
(.force false [1, 1, 1, 3, 4, 7, 46, 50]
(.leaf true [2, 5, 5, 5, 6, 8, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 3, 4, 7, 10, 11]
(.force false [1, 3, 4, 7, 7, 10, 10, 11]
(.force true [2, 2, 2, 5, 6, 8, 9, 38]
(.force true [2, 5, 6, 8, 8, 8, 9, 53]
(.leaf false [1, 1, 1, 3, 4, 7, 10, 72])))))
(.force true [2, 2, 2, 5, 6, 8, 9, 11]
(.force true [2, 5, 6, 8, 9, 9, 11, 11]
(.force false [1, 1, 1, 3, 4, 7, 10, 45]
(.force false [1, 3, 4, 7, 10, 10, 10, 61]
(.leaf true [2, 2, 2, 5, 6, 8, 9, 72]))))))
(.force true [2, 2, 2, 5, 6, 8, 9, 10]
(.force true [2, 2, 5, 5, 6, 8, 9, 10]
(.force true [2, 5, 6, 8, 8, 8, 9, 10]
(.force true [2, 5, 6, 8, 8, 9, 9, 10]
(.force false [1, 1, 1, 3, 4, 7, 44, 47]
(.force false [1, 3, 4, 7, 7, 7, 56, 57]
(.leaf true [2, 2, 2, 5, 6, 8, 9, 108]))))))))))
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 1, 3, 4, 8, 9, 10]
(.force false [1, 1, 3, 3, 4, 8, 9, 10]
(.force false [1, 3, 3, 4, 8, 8, 9, 10]
(.force false [1, 3, 4, 4, 8, 8, 9, 10]
(.force true [2, 2, 2, 5, 6, 7, 37, 39]
(.force true [2, 5, 6, 7, 7, 7, 46, 47]
(.leaf false [1, 1, 1, 3, 4, 8, 9, 100])))))))
(.fork 11
(.force false [1, 1, 1, 3, 4, 8, 9, 11]
(.force false [1, 3, 4, 8, 8, 8, 9, 11]
(.force true [2, 2, 2, 5, 6, 7, 10, 38]
(.force true [2, 5, 6, 7, 7, 10, 10, 52]
(.leaf false [1, 1, 1, 3, 4, 8, 9, 72])))))
(.force true [2, 2, 2, 5, 6, 7, 10, 11]
(.force true [2, 5, 6, 7, 10, 11, 11, 11]
(.force false [1, 1, 1, 3, 4, 8, 9, 45]
(.force false [1, 3, 4, 8, 9, 9, 9, 63]
(.leaf true [2, 2, 2, 5, 6, 7, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 3, 4, 8, 10, 11]
(.force false [1, 3, 4, 8, 8, 8, 10, 11]
(.force true [2, 2, 2, 5, 6, 7, 9, 39]
(.force true [2, 5, 6, 7, 9, 9, 9, 53]
(.leaf false [1, 1, 1, 3, 4, 8, 10, 72])))))
(.force true [2, 2, 2, 5, 6, 7, 9, 11]
(.force true [2, 5, 6, 7, 9, 11, 11, 11]
(.force false [1, 1, 1, 3, 4, 8, 10, 44]
(.force false [1, 3, 4, 8, 10, 10, 10, 62]
(.leaf true [2, 2, 5, 5, 6, 7, 9, 72]))))))
(.force true [2, 2, 2, 5, 6, 7, 9, 10]
(.force true [2, 2, 5, 5, 6, 7, 9, 10]
(.force true [2, 5, 6, 7, 7, 7, 9, 10]
(.force true [2, 5, 6, 7, 7, 9, 9, 10]
(.force false [1, 1, 1, 3, 4, 8, 43, 46]
(.force false [1, 3, 4, 8, 8, 8, 53, 55]
(.leaf true [2, 2, 2, 5, 6, 7, 9, 107])))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 3, 4, 9, 10, 11]
(.force false [1, 3, 4, 9, 9, 10, 10, 11]
(.force true [2, 2, 2, 5, 6, 7, 8, 40]
(.force true [2, 5, 6, 7, 8, 8, 8, 57]
(.leaf false [1, 1, 1, 3, 4, 9, 10, 72])))))
(.force true [2, 2, 2, 5, 6, 7, 8, 11]
(.force true [2, 5, 6, 7, 7, 8, 11, 11]
(.force false [1, 1, 1, 3, 4, 9, 10, 43]
(.force false [1, 3, 4, 9, 10, 10, 10, 57]
(.leaf true [2, 2, 2, 5, 6, 7, 8, 72]))))))
(.force true [2, 2, 2, 5, 6, 7, 8, 10]
(.force true [2, 2, 5, 5, 6, 7, 8, 10]
(.force true [2, 5, 6, 6, 7, 7, 8, 10]
(.force true [2, 5, 6, 7, 7, 7, 8, 10]
(.force false [1, 1, 1, 3, 4, 9, 42, 45]
(.force false [1, 3, 4, 9, 9, 9, 51, 52]
(.leaf true [2, 2, 2, 5, 6, 7, 8, 106]))))))))
(.force true [2, 2, 2, 5, 6, 7, 8, 9]
(.force true [2, 2, 5, 5, 6, 7, 8, 9]
(.force true [2, 5, 5, 5, 6, 7, 8, 9]
(.force true [2, 5, 6, 7, 7, 7, 8, 9]
(.force true [2, 5, 6, 7, 8, 8, 8, 9]
(.force true [2, 5, 6, 7, 8, 8, 9, 9]
(.force false [1, 1, 1, 3, 4, 41, 44, 47]
(.force false [1, 3, 4, 4, 4, 51, 53, 54]
(.leaf true [2, 2, 2, 5, 6, 7, 8, 142]))))))))))))))
(.fork 5
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 1, 3, 5, 6, 7, 8]
(.force false [1, 1, 3, 3, 5, 6, 7, 8]
(.force false [1, 3, 3, 3, 5, 6, 7, 8]
(.force false [1, 3, 3, 5, 5, 6, 7, 8]
(.force false [1, 3, 5, 5, 5, 6, 7, 8]
(.force false [1, 1, 3, 5, 6, 6, 7, 8]
(.force false [1, 3, 5, 5, 6, 6, 7, 8]
(.force false [1, 3, 5, 6, 6, 6, 7, 8]
(.force true [2, 2, 2, 4, 32, 34, 36, 38]
(.force true [2, 4, 4, 4, 40, 37, 41, 42]
(.leaf false [1, 1, 1, 3, 5, 6, 7, 150])))))))))))
(.fork 9
(.force false [1, 1, 1, 3, 5, 6, 7, 9]
(.force false [1, 1, 3, 3, 5, 6, 7, 9]
(.force false [1, 3, 3, 3, 5, 6, 7, 9]
(.force false [1, 3, 3, 5, 5, 6, 7, 9]
(.force false [1, 3, 5, 5, 5, 6, 7, 9]
(.force true [2, 2, 2, 4, 8, 33, 35, 37]
(.force true [2, 4, 8, 8, 8, 37, 39, 41]
(.leaf false [1, 1, 1, 3, 5, 6, 7, 123]))))))))
(.fork 10
(.force false [1, 1, 1, 3, 5, 6, 7, 10]
(.force false [1, 1, 3, 3, 5, 6, 7, 10]
(.force false [1, 3, 3, 3, 5, 6, 7, 10]
(.force false [1, 3, 5, 5, 5, 6, 7, 10]
(.force true [2, 2, 2, 4, 8, 9, 34, 36]
(.force true [2, 4, 8, 9, 9, 9, 38, 42]
(.leaf false [1, 1, 1, 3, 5, 6, 7, 97])))))))
(.fork 11
(.force false [1, 1, 1, 3, 5, 6, 7, 11]
(.force false [1, 3, 5, 5, 5, 6, 7, 11]
(.force true [2, 2, 2, 4, 8, 9, 10, 35]
(.force true [2, 4, 8, 9, 10, 10, 10, 43]
(.leaf false [1, 1, 1, 3, 5, 6, 7, 72])))))
(.force true [2, 2, 2, 4, 8, 9, 10, 11]
(.force true [2, 2, 4, 4, 8, 9, 10, 11]
(.force false [1, 1, 1, 3, 5, 6, 7, 48]
(.force false [1, 1, 1, 3, 5, 6, 48, 50]
(.leaf true [2, 2, 4, 8, 8, 9, 10, 72])))))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 3, 5, 6, 8, 9]
(.force false [1, 1, 3, 3, 5, 6, 8, 9]
(.force false [1, 3, 3, 3, 5, 6, 8, 9]
(.force false [1, 3, 3, 5, 5, 6, 8, 9]
(.force false [1, 3, 5, 5, 5, 6, 8, 9]
(.force false [1, 3, 3, 5, 6, 6, 8, 9]
(.force true [2, 2, 2, 4, 7, 34, 36, 38]
(.force true [2, 4, 7, 7, 7, 40, 42, 41]
(.leaf false [1, 1, 1, 3, 5, 6, 8, 125])))))))))
(.fork 10
(.force false [1, 1, 1, 3, 5, 6, 8, 10]
(.force false [1, 1, 3, 3, 5, 6, 8, 10]
(.force false [1, 3, 5, 5, 5, 6, 8, 10]
(.force false [1, 1, 3, 5, 6, 6, 8, 10]
(.force true [2, 2, 2, 4, 7, 9, 35, 37]
(.force true [2, 4, 7, 9, 9, 9, 43, 40]
(.leaf false [1, 1, 1, 3, 5, 6, 8, 98])))))))
(.fork 11
(.force false [1, 1, 1, 3, 5, 6, 8, 11]
(.force false [1, 3, 5, 5, 6, 6, 8, 11]
(.force true [2, 2, 2, 4, 7, 9, 10, 36]
(.force true [2, 4, 7, 9, 10, 10, 10, 45]
(.leaf false [1, 1, 1, 3, 5, 6, 8, 72])))))
(.force true [2, 2, 2, 4, 7, 9, 10, 11]
(.force true [2, 2, 4, 4, 7, 9, 10, 11]
(.force false [1, 1, 1, 3, 5, 6, 8, 47]
(.force false [1, 1, 1, 3, 5, 6, 47, 49]
(.leaf true [2, 2, 4, 7, 7, 9, 10, 72]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 1, 3, 5, 6, 9, 10]
(.force false [1, 1, 3, 3, 5, 6, 9, 10]
(.force false [1, 3, 5, 5, 5, 6, 9, 10]
(.force false [1, 3, 5, 5, 6, 6, 9, 10]
(.force true [2, 2, 2, 4, 7, 8, 36, 38]
(.force true [2, 4, 7, 7, 8, 8, 44, 45]
(.leaf false [1, 1, 1, 3, 5, 6, 9, 99])))))))
(.fork 11
(.force false [1, 1, 1, 3, 5, 6, 9, 11]
(.force false [1, 3, 5, 6, 6, 6, 9, 11]
(.force true [2, 2, 2, 4, 7, 8, 10, 37]
(.force true [2, 4, 7, 8, 10, 10, 10, 47]
(.leaf false [1, 1, 1, 3, 5, 6, 9, 72])))))
(.force true [2, 2, 2, 4, 7, 8, 10, 11]
(.force true [2, 2, 4, 4, 7, 8, 10, 11]
(.force false [1, 1, 1, 3, 5, 6, 9, 46]
(.force false [1, 1, 1, 3, 5, 6, 46, 48]
(.leaf true [2, 4, 4, 4, 7, 8, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 3, 5, 6, 10, 11]
(.force false [1, 3, 5, 5, 6, 10, 10, 11]
(.force true [2, 2, 2, 4, 7, 8, 9, 38]
(.force true [2, 4, 7, 8, 9, 9, 9, 51]
(.leaf false [1, 1, 1, 3, 5, 6, 10, 72])))))
(.force true [2, 2, 2, 4, 7, 8, 9, 11]
(.force true [2, 4, 7, 8, 9, 9, 11, 11]
(.force false [1, 1, 1, 3, 5, 6, 10, 45]
(.force false [1, 3, 5, 6, 10, 10, 10, 61]
(.leaf true [2, 2, 2, 4, 7, 8, 9, 72]))))))
(.force true [2, 2, 2, 4, 7, 8, 9, 10]
(.force true [2, 2, 4, 4, 7, 8, 9, 10]
(.force true [2, 4, 7, 8, 8, 8, 9, 10]
(.force true [2, 4, 7, 8, 9, 9, 9, 10]
(.force false [1, 1, 1, 3, 5, 6, 44, 46]
(.force false [1, 3, 5, 6, 6, 6, 56, 58]
(.leaf true [2, 2, 2, 4, 7, 8, 9, 107])))))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 1, 3, 5, 7, 8, 9]
(.force false [1, 1, 3, 3, 5, 7, 8, 9]
(.force false [1, 3, 3, 3, 5, 7, 8, 9]
(.force false [1, 3, 3, 5, 5, 7, 8, 9]
(.force false [1, 3, 5, 5, 5, 7, 8, 9]
(.force false [1, 3, 5, 5, 7, 7, 8, 9]
(.force true [2, 2, 2, 4, 6, 35, 37, 39]
(.force true [2, 4, 6, 6, 6, 41, 43, 45]
(.leaf false [1, 1, 1, 3, 5, 7, 8, 127])))))))))
(.fork 10
(.force false [1, 1, 1, 3, 5, 7, 8, 10]
(.force false [1, 1, 3, 3, 5, 7, 8, 10]
(.force false [1, 3, 3, 5, 5, 7, 8, 10]
(.force false [1, 3, 5, 5, 5, 7, 8, 10]
(.force true [2, 2, 2, 4, 6, 9, 36, 38]
(.force true [2, 4, 6, 9, 9, 9, 42, 44]
(.leaf false [1, 1, 1, 3, 5, 7, 8, 99])))))))
(.fork 11
(.force false [1, 1, 1, 3, 5, 7, 8, 11]
(.force false [1, 3, 5, 5, 7, 7, 8, 11]
(.force true [2, 2, 2, 4, 6, 9, 10, 37]
(.force true [2, 4, 6, 9, 10, 10, 10, 47]
(.leaf false [1, 1, 1, 3, 5, 7, 8, 72])))))
(.force true [2, 2, 2, 4, 6, 9, 10, 11]
(.force true [2, 2, 4, 4, 6, 9, 10, 11]
(.force false [1, 1, 1, 3, 5, 7, 8, 46]
(.force false [1, 1, 1, 3, 5, 8, 46, 48]
(.leaf true [2, 4, 4, 6, 6, 9, 10, 72]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 1, 3, 5, 7, 9, 10]
(.force false [1, 1, 3, 3, 5, 7, 9, 10]
(.force false [1, 3, 5, 5, 5, 7, 9, 10]
(.force false [1, 1, 3, 5, 7, 9, 10, 10]
(.force true [2, 2, 2, 4, 6, 8, 37, 39]
(.force true [2, 4, 6, 8, 8, 8, 45, 46]
(.leaf false [1, 1, 1, 3, 5, 7, 9, 100])))))))
(.fork 11
(.force false [1, 1, 1, 3, 5, 7, 9, 11]
(.force false [1, 1, 3, 3, 5, 7, 9, 11]
(.force false [1, 3, 3, 3, 5, 7, 9, 11]
(.force false [1, 3, 3, 5, 5, 7, 9, 11]
(.force true [2, 2, 2, 4, 6, 8, 10, 38]
(.force true [6, 8, 10, 10, 10, 40, 42, 44]
(.leaf false [1, 1, 3, 5, 7, 9, 72, 72])))))))
(.force true [2, 2, 2, 4, 6, 8, 10, 11]
(.force true [2, 4, 6, 8, 10, 11, 11, 11]
(.force false [1, 1, 1, 3, 5, 7, 9, 45]
(.force false [1, 3, 5, 7, 9, 9, 9, 63]
(.leaf true [2, 2, 2, 4, 6, 8, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 3, 5, 7, 10, 11]
(.force false [1, 3, 5, 7, 7, 10, 10, 11]
(.force true [2, 2, 2, 4, 6, 8, 9, 39]
(.force true [2, 4, 6, 8, 8, 9, 9, 54]
(.leaf false [1, 1, 1, 3, 5, 7, 10, 72])))))
(.force true [2, 2, 2, 4, 6, 8, 9, 11]
(.force true [2, 4, 6, 8, 8, 9, 11, 11]
(.force false [1, 1, 1, 3, 5, 7, 10, 44]
(.force false [1, 3, 5, 7, 10, 10, 10, 59]
(.leaf true [2, 2, 2, 4, 6, 8, 9, 72]))))))
(.force true [2, 2, 2, 4, 6, 8, 9, 10]
(.force true [2, 2, 4, 4, 6, 8, 9, 10]
(.force true [2, 4, 6, 8, 8, 8, 9, 10]
(.force true [2, 4, 6, 6, 8, 9, 9, 10]
(.force false [1, 1, 1, 3, 5, 7, 43, 45]
(.force false [1, 3, 5, 7, 7, 7, 55, 54]
(.leaf true [2, 2, 2, 4, 6, 8, 9, 106]))))))))))
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 1, 3, 5, 8, 9, 10]
(.force false [1, 1, 3, 3, 5, 8, 9, 10]
(.force false [1, 3, 3, 5, 8, 8, 9, 10]
(.force false [1, 3, 5, 5, 8, 8, 9, 10]
(.force true [2, 2, 2, 4, 6, 7, 38, 40]
(.force true [2, 4, 6, 7, 7, 7, 47, 49]
(.leaf false [1, 1, 1, 3, 5, 8, 9, 101])))))))
(.fork 11
(.force false [1, 1, 1, 3, 5, 8, 9, 11]
(.force false [1, 3, 5, 5, 8, 9, 9, 11]
(.force true [2, 2, 2, 4, 6, 7, 10, 39]
(.force true [2, 4, 6, 7, 10, 10, 10, 51]
(.leaf false [1, 1, 1, 3, 5, 8, 9, 72])))))
(.force true [2, 2, 2, 4, 6, 7, 10, 11]
(.force true [2, 4, 6, 7, 10, 10, 11, 11]
(.force false [1, 1, 1, 3, 5, 8, 9, 44]
(.force false [1, 3, 5, 8, 9, 9, 9, 61]
(.leaf true [2, 2, 2, 4, 6, 7, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 3, 5, 8, 10, 11]
(.force false [1, 3, 5, 8, 10, 10, 10, 11]
(.force true [2, 2, 2, 4, 6, 7, 9, 40]
(.force true [2, 4, 6, 6, 7, 9, 9, 58]
(.leaf false [1, 1, 1, 3, 5, 8, 10, 72])))))
(.force true [2, 2, 2, 4, 6, 7, 9, 11]
(.force true [2, 4, 6, 7, 9, 9, 9, 11]
(.force false [1, 1, 1, 3, 5, 8, 10, 43]
(.force false [1, 3, 5, 8, 10, 10, 10, 57]
(.leaf true [2, 2, 2, 4, 6, 7, 9, 72]))))))
(.force true [2, 2, 2, 4, 6, 7, 9, 10]
(.force true [2, 2, 4, 4, 6, 7, 9, 10]
(.force true [2, 4, 6, 6, 7, 7, 9, 10]
(.force true [2, 4, 6, 6, 7, 9, 9, 10]
(.force false [1, 1, 1, 3, 5, 8, 42, 44]
(.force false [1, 3, 5, 8, 8, 8, 51, 53]
(.leaf true [2, 2, 2, 4, 6, 7, 9, 105])))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 3, 5, 9, 10, 11]
(.force false [1, 3, 5, 9, 10, 10, 10, 11]
(.force true [2, 2, 2, 4, 6, 7, 8, 41]
(.force true [2, 4, 6, 7, 8, 8, 8, 59]
(.leaf false [1, 1, 1, 3, 5, 9, 10, 72])))))
(.force true [2, 2, 2, 4, 6, 7, 8, 11]
(.force true [2, 4, 6, 6, 7, 8, 11, 11]
(.force false [1, 1, 1, 3, 5, 9, 10, 42]
(.force false [1, 3, 5, 9, 10, 10, 10, 55]
(.leaf true [2, 2, 2, 4, 6, 7, 8, 72]))))))
(.force true [2, 2, 2, 4, 6, 7, 8, 10]
(.force true [2, 2, 4, 4, 6, 7, 8, 10]
(.force true [2, 4, 6, 6, 6, 7, 8, 10]
(.force true [2, 4, 6, 6, 7, 7, 8, 10]
(.force false [1, 1, 1, 3, 5, 9, 41, 43]
(.force false [1, 3, 5, 9, 9, 9, 49, 50]
(.leaf true [2, 2, 2, 4, 6, 7, 8, 104]))))))))
(.force true [2, 2, 2, 4, 6, 7, 8, 9]
(.force true [2, 2, 4, 4, 6, 7, 8, 9]
(.force true [2, 4, 4, 4, 6, 7, 8, 9]
(.force true [2, 4, 6, 6, 6, 7, 8, 9]
(.force true [2, 4, 6, 7, 7, 7, 8, 9]
(.force true [2, 4, 6, 7, 7, 8, 8, 9]
(.force false [1, 1, 1, 3, 5, 40, 42, 44]
(.force false [1, 3, 5, 5, 5, 48, 50, 51]
(.leaf true [2, 2, 2, 4, 6, 7, 8, 137])))))))))))))
(.fork 6
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 1, 3, 6, 7, 8, 9]
(.force false [1, 1, 3, 3, 6, 7, 8, 9]
(.force false [1, 3, 3, 3, 6, 7, 8, 9]
(.force false [1, 3, 3, 6, 6, 7, 8, 9]
(.force false [1, 3, 6, 6, 6, 7, 8, 9]
(.force false [1, 3, 6, 6, 7, 7, 8, 9]
(.force true [2, 2, 2, 4, 5, 36, 38, 40]
(.force true [2, 4, 4, 5, 5, 43, 46, 47]
(.leaf false [1, 1, 1, 3, 6, 7, 8, 129])))))))))
(.fork 10
(.force false [1, 1, 1, 3, 6, 7, 8, 10]
(.force false [1, 1, 3, 3, 6, 7, 8, 10]
(.force false [1, 1, 3, 6, 6, 7, 8, 10]
(.force false [1, 3, 6, 6, 6, 7, 8, 10]
(.force true [2, 2, 2, 4, 5, 9, 37, 39]
(.force true [2, 4, 5, 9, 9, 9, 42, 47]
(.leaf false [1, 1, 1, 3, 6, 7, 8, 100])))))))
(.fork 11
(.force false [1, 1, 1, 3, 6, 7, 8, 11]
(.force false [1, 3, 6, 6, 7, 7, 8, 11]
(.force true [2, 2, 2, 4, 5, 9, 10, 38]
(.force true [2, 4, 5, 9, 10, 10, 10, 49]
(.leaf false [1, 1, 1, 3, 6, 7, 8, 72])))))
(.force true [2, 2, 2, 4, 5, 9, 10, 11]
(.force true [2, 2, 4, 4, 5, 9, 10, 11]
(.force false [1, 1, 1, 3, 6, 7, 8, 45]
(.force false [1, 1, 1, 3, 6, 7, 45, 47]
(.leaf true [2, 4, 4, 5, 5, 9, 10, 72]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 1, 3, 6, 7, 9, 10]
(.force false [1, 1, 3, 3, 6, 7, 9, 10]
(.force false [1, 3, 6, 6, 6, 7, 9, 10]
(.force false [1, 3, 3, 6, 7, 7, 9, 10]
(.force true [2, 2, 2, 4, 5, 8, 38, 40]
(.force true [2, 4, 5, 8, 8, 8, 48, 46]
(.leaf false [1, 1, 1, 3, 6, 7, 9, 101])))))))
(.fork 11
(.force false [1, 1, 1, 3, 6, 7, 9, 11]
(.force false [1, 3, 6, 7, 7, 7, 9, 11]
(.force true [2, 2, 2, 4, 5, 8, 10, 39]
(.force true [2, 4, 5, 8, 10, 10, 10, 51]
(.leaf false [1, 1, 1, 3, 6, 7, 9, 72])))))
(.force true [2, 2, 2, 4, 5, 8, 10, 11]
(.force true [2, 4, 5, 8, 10, 10, 11, 11]
(.force false [1, 1, 1, 3, 6, 7, 9, 44]
(.force false [1, 3, 6, 7, 9, 9, 9, 61]
(.leaf true [2, 2, 2, 4, 5, 8, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 3, 6, 7, 10, 11]
(.force false [1, 3, 6, 7, 7, 10, 10, 11]
(.force true [2, 2, 2, 4, 5, 8, 9, 40]
(.force true [2, 4, 5, 8, 9, 9, 9, 55]
(.leaf false [1, 1, 1, 3, 6, 7, 10, 72])))))
(.force true [2, 2, 2, 4, 5, 8, 9, 11]
(.force true [2, 4, 5, 8, 9, 9, 9, 11]
(.force false [1, 1, 1, 3, 6, 7, 10, 43]
(.force false [1, 3, 6, 7, 10, 10, 10, 57]
(.leaf true [2, 2, 2, 4, 5, 8, 9, 72]))))))
(.force true [2, 2, 2, 4, 5, 8, 9, 10]
(.force true [2, 2, 4, 4, 5, 8, 9, 10]
(.force true [2, 4, 5, 8, 8, 8, 9, 10]
(.force true [2, 4, 5, 5, 8, 9, 9, 10]
(.force false [1, 1, 1, 3, 6, 7, 42, 44]
(.force false [1, 3, 6, 7, 7, 7, 54, 52]
(.leaf true [2, 2, 2, 4, 5, 8, 9, 105]))))))))))
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 1, 3, 6, 8, 9, 10]
(.force false [1, 1, 3, 3, 6, 8, 9, 10]
(.force false [1, 3, 3, 6, 8, 8, 9, 10]
(.force false [1, 3, 6, 6, 8, 8, 9, 10]
(.force true [2, 2, 2, 4, 5, 7, 39, 41]
(.force true [2, 4, 5, 7, 7, 7, 48, 51]
(.leaf false [1, 1, 1, 3, 6, 8, 9, 102])))))))
(.fork 11
(.force false [1, 1, 1, 3, 6, 8, 9, 11]
(.force false [1, 3, 6, 6, 8, 9, 9, 11]
(.force true [2, 2, 2, 4, 5, 7, 10, 40]
(.force true [2, 4, 5, 7, 10, 10, 10, 53]
(.leaf false [1, 1, 1, 3, 6, 8, 9, 72])))))
(.force true [2, 2, 2, 4, 5, 7, 10, 11]
(.force true [2, 4, 5, 7, 10, 10, 10, 11]
(.force false [1, 1, 1, 3, 6, 8, 9, 43]
(.force false [1, 3, 6, 8, 9, 9, 9, 59]
(.leaf true [2, 2, 2, 4, 5, 7, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 3, 6, 8, 10, 11]
(.force false [1, 3, 6, 8, 8, 10, 10, 11]
(.force true [2, 2, 2, 4, 5, 7, 9, 41]
(.force true [2, 4, 5, 7, 9, 9, 9, 57]
(.leaf false [1, 1, 1, 3, 6, 8, 10, 72])))))
(.force true [2, 2, 2, 4, 5, 7, 9, 11]
(.force true [2, 2, 4, 5, 5, 7, 9, 11]
(.force false [1, 1, 1, 3, 6, 8, 10, 42]
(.force false [1, 1, 1, 3, 6, 8, 42, 45]
(.leaf true [2, 4, 4, 4, 5, 7, 9, 72]))))))
(.force true [2, 2, 2, 4, 5, 7, 9, 10]
(.force true [2, 2, 4, 4, 5, 7, 9, 10]
(.force true [2, 4, 5, 7, 7, 7, 9, 10]
(.force true [2, 4, 4, 5, 7, 9, 9, 10]
(.force false [1, 1, 1, 3, 6, 8, 41, 43]
(.force false [1, 3, 6, 8, 8, 8, 51, 50]
(.leaf true [2, 2, 2, 4, 5, 7, 9, 104])))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 3, 6, 9, 10, 11]
(.force false [1, 3, 6, 9, 10, 10, 11, 11]
(.force true [2, 2, 2, 4, 5, 7, 8, 42]
(.force true [2, 4, 5, 7, 8, 8, 8, 61]
(.leaf false [1, 1, 1, 3, 6, 9, 10, 72])))))
(.force true [2, 2, 2, 4, 5, 7, 8, 11]
(.force true [2, 4, 5, 7, 8, 8, 8, 11]
(.force false [1, 1, 1, 3, 6, 9, 10, 41]
(.force false [1, 3, 6, 9, 10, 10, 10, 53]
(.leaf true [2, 2, 2, 4, 5, 7, 8, 72]))))))
(.force true [2, 2, 2, 4, 5, 7, 8, 10]
(.force true [2, 2, 4, 4, 5, 7, 8, 10]
(.force true [2, 4, 5, 5, 5, 7, 8, 10]
(.force true [2, 4, 5, 7, 7, 7, 8, 10]
(.force false [1, 1, 1, 3, 6, 9, 40, 42]
(.force false [1, 3, 6, 9, 9, 9, 46, 50]
(.leaf true [2, 2, 2, 4, 5, 7, 8, 103]))))))))
(.force true [2, 2, 2, 4, 5, 7, 8, 9]
(.force true [2, 2, 4, 4, 5, 7, 8, 9]
(.force true [2, 4, 4, 4, 5, 7, 8, 9]
(.force true [2, 4, 4, 5, 7, 7, 8, 9]
(.force true [2, 4, 5, 7, 7, 7, 8, 9]
(.force true [2, 4, 5, 5, 7, 8, 8, 9]
(.force false [1, 1, 1, 3, 6, 39, 41, 43]
(.force false [1, 3, 6, 6, 6, 46, 49, 48]
(.leaf true [2, 2, 2, 4, 5, 7, 8, 135]))))))))))))
(.fork 7
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 1, 3, 7, 8, 9, 10]
(.force false [1, 1, 3, 3, 7, 8, 9, 10]
(.force false [1, 3, 7, 7, 7, 8, 9, 10]
(.force false [1, 3, 7, 7, 8, 8, 9, 10]
(.force true [2, 2, 2, 4, 5, 6, 40, 42]
(.force true [2, 4, 5, 5, 6, 6, 52, 53]
(.leaf false [1, 1, 1, 3, 7, 8, 9, 103])))))))
(.fork 11
(.force false [1, 1, 1, 3, 7, 8, 9, 11]
(.force false [1, 3, 7, 8, 8, 8, 9, 11]
(.force true [2, 2, 2, 4, 5, 6, 10, 41]
(.force true [2, 4, 5, 6, 10, 10, 10, 55]
(.leaf false [1, 1, 1, 3, 7, 8, 9, 72])))))
(.force true [2, 2, 2, 4, 5, 6, 10, 11]
(.force true [2, 4, 5, 6, 10, 10, 10, 11]
(.force false [1, 1, 1, 3, 7, 8, 9, 42]
(.force false [1, 3, 7, 8, 8, 9, 9, 58]
(.leaf true [2, 2, 2, 4, 5, 6, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 3, 7, 8, 10, 11]
(.force false [1, 3, 7, 8, 8, 10, 11, 11]
(.force true [2, 2, 2, 4, 5, 6, 9, 42]
(.force true [2, 4, 5, 6, 9, 9, 9, 59]
(.leaf false [1, 1, 1, 3, 7, 8, 10, 72])))))
(.force true [2, 2, 2, 4, 5, 6, 9, 11]
(.force true [2, 4, 5, 6, 9, 9, 9, 11]
(.force false [1, 1, 1, 3, 7, 8, 10, 41]
(.force false [1, 3, 7, 8, 8, 10, 10, 55]
(.leaf true [2, 2, 2, 4, 5, 6, 9, 72]))))))
(.force true [2, 2, 2, 4, 5, 6, 9, 10]
(.force true [2, 2, 4, 4, 5, 6, 9, 10]
(.force true [2, 4, 5, 6, 6, 6, 9, 10]
(.force true [2, 4, 5, 5, 6, 9, 9, 10]
(.force false [1, 1, 1, 3, 7, 8, 40, 42]
(.force false [1, 3, 7, 8, 8, 8, 48, 50]
(.leaf true [2, 2, 2, 4, 5, 6, 9, 103])))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 3, 7, 9, 10, 11]
(.force false [1, 3, 7, 9, 10, 11, 11, 11]
(.force true [2, 2, 2, 4, 5, 6, 8, 43]
(.force true [2, 4, 5, 6, 8, 8, 8, 63]
(.leaf false [1, 1, 1, 3, 7, 9, 10, 72])))))
(.force true [2, 2, 2, 4, 5, 6, 8, 11]
(.force true [2, 4, 5, 6, 8, 8, 8, 11]
(.force false [1, 1, 1, 3, 7, 9, 10, 40]
(.force false [1, 3, 7, 9, 9, 10, 10, 52]
(.leaf true [2, 2, 2, 4, 5, 6, 8, 72]))))))
(.force true [2, 2, 2, 4, 5, 6, 8, 10]
(.force true [2, 2, 4, 4, 5, 6, 8, 10]
(.force true [2, 4, 5, 5, 6, 6, 8, 10]
(.force true [2, 4, 5, 6, 6, 6, 8, 10]
(.force false [1, 1, 1, 3, 7, 9, 39, 41]
(.force false [1, 3, 7, 9, 9, 9, 46, 47]
(.leaf true [2, 2, 2, 4, 5, 6, 8, 102]))))))))
(.force true [2, 2, 2, 4, 5, 6, 8, 9]
(.force true [2, 2, 4, 4, 5, 6, 8, 9]
(.force true [2, 4, 4, 4, 5, 6, 8, 9]
(.force true [2, 4, 5, 5, 5, 6, 8, 9]
(.force true [2, 4, 5, 6, 6, 6, 8, 9]
(.force true [2, 4, 5, 5, 6, 8, 8, 9]
(.force false [1, 1, 1, 3, 7, 38, 40, 42]
(.force false [1, 3, 7, 7, 7, 44, 46, 47]
(.leaf true [2, 2, 2, 4, 5, 6, 8, 133])))))))))))
(.fork 8
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 3, 8, 9, 10, 11]
(.force false [1, 1, 3, 3, 8, 9, 10, 11]
(.force true [2, 2, 2, 4, 5, 6, 7, 44]
(.force true [2, 2, 2, 4, 5, 7, 44, 46]
(.leaf false [1, 1, 3, 8, 8, 9, 10, 72])))))
(.force true [2, 2, 2, 4, 5, 6, 7, 11]
(.force true [2, 4, 5, 6, 7, 7, 7, 11]
(.force false [1, 1, 1, 3, 8, 9, 10, 39]
(.force false [1, 3, 8, 9, 10, 10, 10, 49]
(.leaf true [2, 2, 2, 4, 5, 6, 7, 72]))))))
(.force true [2, 2, 2, 4, 5, 6, 7, 10]
(.force true [2, 2, 4, 4, 5, 6, 7, 10]
(.force true [2, 4, 5, 5, 5, 6, 7, 10]
(.force true [2, 4, 5, 6, 6, 6, 7, 10]
(.force false [1, 1, 1, 3, 8, 9, 38, 40]
(.force false [1, 3, 8, 9, 9, 9, 44, 46]
(.leaf true [2, 2, 2, 4, 5, 6, 7, 101]))))))))
(.force true [2, 2, 2, 4, 5, 6, 7, 9]
(.force true [2, 2, 4, 4, 5, 6, 7, 9]
(.force true [2, 4, 4, 4, 5, 6, 7, 9]
(.force true [2, 4, 4, 5, 5, 6, 7, 9]
(.force true [2, 4, 5, 5, 6, 6, 7, 9]
(.force true [2, 4, 5, 6, 6, 6, 7, 9]
(.force false [1, 1, 1, 3, 8, 37, 39, 41]
(.force false [1, 3, 8, 8, 8, 42, 44, 45]
(.leaf true [2, 2, 2, 4, 5, 6, 7, 131]))))))))))
(.force true [2, 2, 2, 4, 5, 6, 7, 8]
(.force true [2, 2, 4, 4, 5, 6, 7, 8]
(.force true [2, 4, 4, 4, 5, 6, 7, 8]
(.force true [2, 2, 4, 5, 5, 6, 7, 8]
(.force true [2, 4, 5, 5, 5, 6, 7, 8]
(.force true [2, 4, 5, 6, 6, 6, 7, 8]
(.force true [2, 4, 5, 6, 6, 7, 7, 8]
(.force true [2, 4, 5, 6, 7, 7, 7, 8]
(.force false [1, 1, 1, 3, 36, 38, 40, 39]
(.force false [1, 3, 3, 3, 42, 44, 45, 46]
(.leaf true [2, 2, 2, 4, 5, 6, 7, 159]))))))))))))))))
(.fork 4
(.fork 5
(.fork 6
(.fork 7
(.fork 8
(.force false [1, 1, 1, 4, 5, 6, 7, 8]
(.force false [1, 1, 4, 4, 5, 6, 7, 8]
(.force false [1, 4, 4, 4, 5, 6, 7, 8]
(.force false [1, 1, 4, 5, 5, 6, 7, 8]
(.force false [1, 4, 4, 5, 5, 6, 7, 8]
(.force false [1, 4, 5, 5, 5, 6, 7, 8]
(.force false [1, 4, 5, 6, 6, 6, 7, 8]
(.force false [1, 4, 5, 6, 6, 7, 7, 8]
(.force true [2, 2, 2, 3, 33, 36, 39, 37]
(.force true [2, 3, 3, 3, 40, 41, 43, 44]
(.leaf false [1, 1, 1, 4, 5, 6, 7, 154])))))))))))
(.fork 9
(.force false [1, 1, 1, 4, 5, 6, 7, 9]
(.force false [1, 1, 4, 4, 5, 6, 7, 9]
(.force false [1, 4, 4, 4, 5, 6, 7, 9]
(.force false [1, 4, 4, 5, 5, 6, 7, 9]
(.force false [1, 4, 5, 5, 6, 6, 7, 9]
(.force true [2, 2, 2, 3, 8, 34, 37, 40]
(.force true [2, 3, 8, 8, 8, 40, 41, 43]
(.leaf false [1, 1, 1, 4, 5, 6, 7, 128]))))))))
(.fork 10
(.force false [1, 1, 1, 4, 5, 6, 7, 10]
(.force false [1, 1, 4, 4, 5, 6, 7, 10]
(.force false [1, 4, 4, 4, 5, 6, 7, 10]
(.force false [1, 4, 5, 5, 5, 6, 7, 10]
(.force true [2, 2, 2, 3, 8, 9, 35, 38]
(.force true [2, 3, 8, 9, 9, 9, 41, 43]
(.leaf false [1, 1, 1, 4, 5, 6, 7, 99])))))))
(.fork 11
(.force false [1, 1, 1, 4, 5, 6, 7, 11]
(.force false [1, 4, 5, 5, 6, 6, 7, 11]
(.force true [2, 2, 2, 3, 8, 9, 10, 36]
(.force true [2, 3, 8, 9, 10, 10, 10, 45]
(.leaf false [1, 1, 1, 4, 5, 6, 7, 72])))))
(.force true [2, 2, 2, 3, 8, 9, 10, 11]
(.force true [2, 2, 3, 3, 8, 9, 10, 11]
(.force false [1, 1, 1, 4, 5, 6, 7, 47]
(.force false [1, 1, 1, 4, 5, 7, 47, 48]
(.leaf true [2, 2, 3, 8, 8, 9, 10, 72])))))))))
(.fork 8
(.fork 9
(.force false [1, 1, 1, 4, 5, 6, 8, 9]
(.force false [1, 1, 4, 4, 5, 6, 8, 9]
(.force false [1, 4, 4, 4, 5, 6, 8, 9]
(.force false [1, 4, 4, 5, 5, 6, 8, 9]
(.force false [1, 4, 5, 5, 5, 6, 8, 9]
(.force false [1, 4, 5, 6, 6, 6, 8, 9]
(.force true [2, 2, 2, 3, 7, 35, 38, 41]
(.force true [2, 3, 7, 7, 7, 42, 43, 45]
(.leaf false [1, 1, 1, 4, 5, 6, 8, 130])))))))))
(.fork 10
(.force false [1, 1, 1, 4, 5, 6, 8, 10]
(.force false [1, 1, 4, 4, 5, 6, 8, 10]
(.force false [1, 4, 4, 5, 5, 6, 8, 10]
(.force false [1, 4, 5, 5, 5, 6, 8, 10]
(.force true [2, 2, 2, 3, 7, 9, 36, 39]
(.force true [2, 3, 7, 9, 9, 9, 43, 44]
(.leaf false [1, 1, 1, 4, 5, 6, 8, 100])))))))
(.fork 11
(.force false [1, 1, 1, 4, 5, 6, 8, 11]
(.force false [1, 4, 5, 6, 6, 6, 8, 11]
(.force true [2, 2, 2, 3, 7, 9, 10, 37]
(.force true [2, 3, 7, 9, 10, 10, 10, 47]
(.leaf false [1, 1, 1, 4, 5, 6, 8, 72])))))
(.force true [2, 2, 2, 3, 7, 9, 10, 11]
(.force true [2, 3, 3, 3, 7, 9, 10, 11]
(.force false [1, 1, 1, 4, 5, 6, 8, 46]
(.force false [1, 1, 1, 4, 5, 6, 46, 48]
(.leaf true [2, 2, 3, 7, 7, 9, 10, 72]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 1, 4, 5, 6, 9, 10]
(.force false [1, 1, 4, 4, 5, 6, 9, 10]
(.force false [1, 4, 5, 5, 5, 6, 9, 10]
(.force false [1, 4, 5, 6, 6, 6, 9, 10]
(.force true [2, 2, 2, 3, 7, 8, 37, 40]
(.force true [2, 3, 7, 8, 8, 8, 45, 47]
(.leaf false [1, 1, 1, 4, 5, 6, 9, 101])))))))
(.fork 11
(.force false [1, 1, 1, 4, 5, 6, 9, 11]
(.force false [1, 4, 4, 5, 6, 9, 9, 11]
(.force true [2, 2, 2, 3, 7, 8, 10, 38]
(.force true [2, 3, 7, 8, 10, 10, 10, 49]
(.leaf false [1, 1, 1, 4, 5, 6, 9, 72])))))
(.force true [2, 2, 2, 3, 7, 8, 10, 11]
(.force true [2, 3, 7, 8, 10, 11, 11, 11]
(.force false [1, 1, 1, 4, 5, 6, 9, 45]
(.force false [1, 4, 5, 6, 9, 9, 9, 63]
(.leaf true [2, 2, 2, 3, 7, 8, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 4, 5, 6, 10, 11]
(.force false [1, 4, 5, 6, 6, 10, 10, 11]
(.force true [2, 2, 2, 3, 7, 8, 9, 39]
(.force true [2, 3, 7, 8, 9, 9, 9, 53]
(.leaf false [1, 1, 1, 4, 5, 6, 10, 72])))))
(.force true [2, 2, 2, 3, 7, 8, 9, 11]
(.force true [2, 3, 7, 8, 8, 9, 11, 11]
(.force false [1, 1, 1, 4, 5, 6, 10, 44]
(.force false [1, 4, 5, 6, 10, 10, 10, 59]
(.leaf true [2, 2, 2, 3, 7, 8, 9, 72]))))))
(.force true [2, 2, 2, 3, 7, 8, 9, 10]
(.force true [2, 2, 3, 3, 7, 8, 9, 10]
(.force true [2, 3, 7, 7, 8, 8, 9, 10]
(.force true [2, 3, 7, 8, 8, 9, 9, 10]
(.force false [1, 1, 1, 4, 5, 6, 43, 44]
(.force false [1, 4, 5, 6, 6, 6, 54, 56]
(.leaf true [2, 2, 2, 3, 7, 8, 9, 105])))))))))))
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 1, 4, 5, 7, 8, 9]
(.force false [1, 1, 4, 4, 5, 7, 8, 9]
(.force false [1, 4, 4, 4, 5, 7, 8, 9]
(.force false [1, 4, 4, 5, 5, 7, 8, 9]
(.force false [1, 4, 4, 5, 7, 7, 8, 9]
(.force false [1, 4, 5, 7, 7, 7, 8, 9]
(.force true [2, 2, 2, 3, 6, 36, 39, 42]
(.force true [2, 3, 6, 6, 6, 43, 45, 48]
(.leaf false [1, 1, 1, 4, 5, 7, 8, 132])))))))))
(.fork 10
(.force false [1, 1, 1, 4, 5, 7, 8, 10]
(.force false [1, 1, 4, 4, 5, 7, 8, 10]
(.force false [1, 4, 4, 5, 5, 7, 8, 10]
(.force false [1, 4, 4, 5, 7, 7, 8, 10]
(.force true [2, 2, 2, 3, 6, 9, 37, 40]
(.force true [2, 3, 6, 9, 9, 9, 44, 46]
(.leaf false [1, 1, 1, 4, 5, 7, 8, 101])))))))
(.fork 11
(.force false [1, 1, 1, 4, 5, 7, 8, 11]
(.force false [1, 4, 5, 7, 7, 7, 8, 11]
(.force true [2, 2, 2, 3, 6, 9, 10, 38]
(.force true [2, 3, 6, 9, 9, 10, 10, 50]
(.leaf false [1, 1, 1, 4, 5, 7, 8, 72])))))
(.force true [2, 2, 2, 3, 6, 9, 10, 11]
(.force true [2, 2, 3, 3, 6, 9, 10, 11]
(.force false [1, 1, 1, 4, 5, 7, 8, 45]
(.force false [1, 1, 1, 4, 5, 7, 45, 46]
(.leaf true [2, 2, 3, 6, 6, 9, 10, 72]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 1, 4, 5, 7, 9, 10]
(.force false [1, 1, 4, 4, 5, 7, 9, 10]
(.force false [1, 4, 4, 5, 7, 7, 9, 10]
(.force false [1, 4, 5, 5, 7, 7, 9, 10]
(.force true [2, 2, 2, 3, 6, 8, 38, 41]
(.force true [2, 3, 6, 8, 8, 8, 47, 48]
(.leaf false [1, 1, 1, 4, 5, 7, 9, 102])))))))
(.fork 11
(.force false [1, 1, 1, 4, 5, 7, 9, 11]
(.force false [1, 4, 5, 7, 7, 7, 9, 11]
(.force true [2, 2, 2, 3, 6, 8, 10, 39]
(.force true [2, 3, 6, 8, 10, 10, 10, 51]
(.leaf false [1, 1, 1, 4, 5, 7, 9, 72])))))
(.force true [2, 2, 2, 3, 6, 8, 10, 11]
(.force true [2, 3, 6, 8, 10, 10, 11, 11]
(.force false [1, 1, 1, 4, 5, 7, 9, 44]
(.force false [1, 4, 5, 7, 9, 9, 9, 61]
(.leaf true [2, 2, 2, 3, 6, 8, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 4, 5, 7, 10, 11]
(.force false [1, 4, 5, 7, 7, 10, 10, 11]
(.force true [2, 2, 2, 3, 6, 8, 9, 40]
(.force true [2, 3, 6, 8, 9, 9, 9, 55]
(.leaf false [1, 1, 1, 4, 5, 7, 10, 72])))))
(.force true [2, 2, 2, 3, 6, 8, 9, 11]
(.force true [2, 3, 6, 8, 9, 9, 9, 11]
(.force false [1, 1, 1, 4, 5, 7, 10, 43]
(.force false [1, 4, 5, 7, 10, 10, 10, 57]
(.leaf true [2, 2, 2, 3, 6, 8, 9, 72]))))))
(.force true [2, 2, 2, 3, 6, 8, 9, 10]
(.force true [2, 2, 3, 3, 6, 8, 9, 10]
(.force true [2, 3, 6, 6, 8, 8, 9, 10]
(.force true [2, 3, 6, 6, 8, 9, 9, 10]
(.force false [1, 1, 1, 4, 5, 7, 42, 43]
(.force false [1, 4, 5, 7, 7, 7, 52, 53]
(.leaf true [2, 2, 2, 3, 6, 8, 9, 104]))))))))))
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 1, 4, 5, 8, 9, 10]
(.force false [1, 1, 4, 4, 5, 8, 9, 10]
(.force false [1, 4, 5, 5, 5, 8, 9, 10]
(.force false [1, 4, 5, 8, 8, 8, 9, 10]
(.force true [2, 2, 2, 3, 6, 7, 39, 42]
(.force true [2, 3, 6, 7, 7, 7, 47, 53]
(.leaf false [1, 1, 1, 4, 5, 8, 9, 103])))))))
(.fork 11
(.force false [1, 1, 1, 4, 5, 8, 9, 11]
(.force false [1, 4, 5, 8, 9, 9, 9, 11]
(.force true [2, 2, 2, 3, 6, 7, 10, 40]
(.force true [2, 3, 6, 7, 7, 10, 10, 56]
(.leaf false [1, 1, 1, 4, 5, 8, 9, 72])))))
(.force true [2, 2, 2, 3, 6, 7, 10, 11]
(.force true [2, 3, 6, 7, 10, 10, 10, 11]
(.force false [1, 1, 1, 4, 5, 8, 9, 43]
(.force false [1, 4, 5, 8, 9, 9, 9, 59]
(.leaf true [2, 2, 2, 3, 6, 7, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 4, 5, 8, 10, 11]
(.force false [1, 4, 5, 8, 8, 10, 10, 11]
(.force true [2, 2, 2, 3, 6, 7, 9, 41]
(.force true [2, 3, 6, 7, 9, 9, 9, 57]
(.leaf false [1, 1, 1, 4, 5, 8, 10, 72])))))
(.force true [2, 2, 2, 3, 6, 7, 9, 11]
(.force true [2, 3, 6, 6, 7, 9, 11, 11]
(.force false [1, 1, 1, 4, 5, 8, 10, 42]
(.force false [1, 4, 5, 8, 10, 10, 10, 55]
(.leaf true [2, 2, 2, 3, 6, 7, 9, 72]))))))
(.force true [2, 2, 2, 3, 6, 7, 9, 10]
(.force true [2, 2, 3, 3, 6, 7, 9, 10]
(.force true [2, 3, 6, 6, 6, 7, 9, 10]
(.force true [2, 3, 6, 7, 7, 7, 9, 10]
(.force false [1, 1, 1, 4, 5, 8, 41, 42]
(.force false [1, 4, 5, 8, 8, 8, 49, 51]
(.leaf true [2, 2, 2, 3, 6, 7, 9, 103])))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 4, 5, 9, 10, 11]
(.force false [1, 4, 5, 9, 10, 10, 11, 11]
(.force true [2, 2, 2, 3, 6, 7, 8, 42]
(.force true [2, 3, 6, 7, 8, 8, 8, 61]
(.leaf false [1, 1, 1, 4, 5, 9, 10, 72])))))
(.force true [2, 2, 2, 3, 6, 7, 8, 11]
(.force true [2, 3, 6, 7, 8, 8, 8, 11]
(.force false [1, 1, 1, 4, 5, 9, 10, 41]
(.force false [1, 4, 5, 9, 10, 10, 10, 53]
(.leaf true [2, 2, 2, 3, 6, 7, 8, 72]))))))
(.force true [2, 2, 2, 3, 6, 7, 8, 10]
(.force true [2, 2, 3, 3, 6, 7, 8, 10]
(.force true [2, 3, 3, 6, 7, 7, 8, 10]
(.force true [2, 3, 6, 6, 7, 7, 8, 10]
(.force false [1, 1, 1, 4, 5, 9, 40, 41]
(.force false [1, 4, 5, 9, 9, 9, 46, 49]
(.leaf true [2, 2, 2, 3, 6, 7, 8, 102]))))))))
(.force true [2, 2, 2, 3, 6, 7, 8, 9]
(.force true [2, 2, 3, 3, 6, 7, 8, 9]
(.force true [2, 3, 3, 3, 6, 7, 8, 9]
(.force true [2, 3, 6, 6, 6, 7, 8, 9]
(.force true [2, 3, 6, 6, 7, 7, 8, 9]
(.force true [2, 3, 6, 7, 7, 7, 8, 9]
(.force false [1, 1, 1, 4, 5, 39, 40, 41]
(.force false [1, 4, 4, 4, 5, 47, 48, 49]
(.leaf true [2, 2, 2, 3, 6, 7, 8, 132])))))))))))))
(.fork 6
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 1, 4, 6, 7, 8, 9]
(.force false [1, 1, 4, 4, 6, 7, 8, 9]
(.force false [1, 4, 4, 4, 6, 7, 8, 9]
(.force false [1, 4, 6, 6, 6, 7, 8, 9]
(.force false [1, 4, 4, 6, 7, 7, 8, 9]
(.force false [1, 4, 6, 7, 7, 7, 8, 9]
(.force true [2, 2, 2, 3, 5, 37, 40, 43]
(.force true [2, 3, 5, 5, 5, 47, 46, 49]
(.leaf false [1, 1, 1, 4, 6, 7, 8, 134])))))))))
(.fork 10
(.force false [1, 1, 1, 4, 6, 7, 8, 10]
(.force false [1, 1, 4, 4, 6, 7, 8, 10]
(.force false [1, 4, 4, 6, 6, 7, 8, 10]
(.force false [1, 4, 4, 6, 7, 7, 8, 10]
(.force true [2, 2, 2, 3, 5, 9, 38, 41]
(.force true [2, 3, 5, 9, 9, 9, 46, 47]
(.leaf false [1, 1, 1, 4, 6, 7, 8, 102])))))))
(.fork 11
(.force false [1, 1, 1, 4, 6, 7, 8, 11]
(.force false [1, 4, 6, 7, 7, 7, 8, 11]
(.force true [2, 2, 2, 3, 5, 9, 10, 39]
(.force true [2, 3, 5, 9, 10, 10, 10, 51]
(.leaf false [1, 1, 1, 4, 6, 7, 8, 72])))))
(.force true [2, 2, 2, 3, 5, 9, 10, 11]
(.force true [2, 2, 3, 3, 5, 9, 10, 11]
(.force false [1, 1, 1, 4, 6, 7, 8, 44]
(.force false [1, 1, 1, 4, 6, 7, 44, 45]
(.leaf true [2, 3, 3, 5, 5, 9, 10, 72]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 1, 4, 6, 7, 9, 10]
(.force false [1, 1, 4, 4, 6, 7, 9, 10]
(.force false [1, 4, 4, 6, 7, 7, 9, 10]
(.force false [1, 4, 6, 6, 7, 7, 9, 10]
(.force true [2, 2, 2, 3, 5, 8, 39, 42]
(.force true [2, 3, 5, 8, 8, 8, 48, 50]
(.leaf false [1, 1, 1, 4, 6, 7, 9, 103])))))))
(.fork 11
(.force false [1, 1, 1, 4, 6, 7, 9, 11]
(.force false [1, 4, 6, 6, 7, 9, 9, 11]
(.force true [2, 2, 2, 3, 5, 8, 10, 40]
(.force true [2, 3, 5, 8, 10, 10, 10, 53]
(.leaf false [1, 1, 1, 4, 6, 7, 9, 72])))))
(.force true [2, 2, 2, 3, 5, 8, 10, 11]
(.force true [2, 3, 5, 8, 10, 10, 10, 11]
(.force false [1, 1, 1, 4, 6, 7, 9, 43]
(.force false [1, 4, 6, 7, 9, 9, 9, 59]
(.leaf true [2, 2, 2, 3, 5, 8, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 4, 6, 7, 10, 11]
(.force false [1, 4, 6, 7, 10, 10, 10, 11]
(.force true [2, 2, 2, 3, 5, 8, 9, 41]
(.force true [2, 3, 5, 8, 8, 8, 9, 59]
(.leaf false [1, 1, 1, 4, 6, 7, 10, 72])))))
(.force true [2, 2, 2, 3, 5, 8, 9, 11]
(.force true [2, 3, 5, 8, 8, 9, 9, 11]
(.force false [1, 1, 1, 4, 6, 7, 10, 42]
(.force false [1, 4, 6, 7, 10, 10, 10, 55]
(.leaf true [2, 2, 2, 3, 5, 8, 9, 72]))))))
(.force true [2, 2, 2, 3, 5, 8, 9, 10]
(.force true [2, 2, 3, 3, 5, 8, 9, 10]
(.force true [2, 3, 5, 5, 8, 8, 9, 10]
(.force true [2, 3, 5, 8, 8, 8, 9, 10]
(.force false [1, 1, 1, 4, 6, 7, 41, 42]
(.force false [1, 4, 6, 6, 7, 7, 50, 53]
(.leaf true [2, 2, 2, 3, 5, 8, 9, 103]))))))))))
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 1, 4, 6, 8, 9, 10]
(.force false [1, 1, 4, 4, 6, 8, 9, 10]
(.force false [1, 4, 6, 6, 8, 8, 9, 10]
(.force false [1, 4, 4, 6, 8, 9, 9, 10]
(.force true [2, 2, 2, 3, 5, 7, 40, 43]
(.force true [2, 3, 5, 7, 7, 7, 52, 51]
(.leaf false [1, 1, 1, 4, 6, 8, 9, 104])))))))
(.fork 11
(.force false [1, 1, 1, 4, 6, 8, 9, 11]
(.force false [1, 4, 6, 8, 8, 8, 9, 11]
(.force true [2, 2, 2, 3, 5, 7, 10, 41]
(.force true [2, 3, 5, 7, 10, 10, 10, 55]
(.leaf false [1, 1, 1, 4, 6, 8, 9, 72])))))
(.force true [2, 2, 2, 3, 5, 7, 10, 11]
(.force true [2, 3, 5, 7, 10, 10, 10, 11]
(.force false [1, 1, 1, 4, 6, 8, 9, 42]
(.force false [1, 4, 6, 8, 8, 9, 9, 58]
(.leaf true [2, 2, 2, 3, 5, 7, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 4, 6, 8, 10, 11]
(.force false [1, 4, 6, 8, 8, 10, 11, 11]
(.force true [2, 2, 2, 3, 5, 7, 9, 42]
(.force true [2, 3, 5, 7, 9, 9, 9, 59]
(.leaf false [1, 1, 1, 4, 6, 8, 10, 72])))))
(.force true [2, 2, 2, 3, 5, 7, 9, 11]
(.force true [2, 3, 5, 7, 7, 9, 9, 11]
(.force false [1, 1, 1, 4, 6, 8, 10, 41]
(.force false [1, 4, 6, 8, 10, 10, 10, 53]
(.leaf true [2, 2, 2, 3, 5, 7, 9, 72]))))))
(.force true [2, 2, 2, 3, 5, 7, 9, 10]
(.force true [2, 2, 3, 3, 5, 7, 9, 10]
(.force true [2, 3, 5, 7, 7, 7, 9, 10]
(.force true [2, 2, 3, 5, 7, 9, 9, 10]
(.force false [1, 1, 1, 4, 6, 8, 40, 41]
(.force false [1, 4, 6, 8, 8, 8, 50, 47]
(.leaf true [2, 2, 2, 3, 5, 7, 9, 102])))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 4, 6, 9, 10, 11]
(.force false [1, 4, 6, 9, 10, 11, 11, 11]
(.force true [2, 2, 2, 3, 5, 7, 8, 43]
(.force true [2, 3, 5, 7, 8, 8, 8, 63]
(.leaf false [1, 1, 1, 4, 6, 9, 10, 72])))))
(.force true [2, 2, 2, 3, 5, 7, 8, 11]
(.force true [2, 3, 5, 7, 7, 8, 8, 11]
(.force false [1, 1, 1, 4, 6, 9, 10, 40]
(.force false [1, 4, 6, 9, 10, 10, 10, 51]
(.leaf true [2, 2, 2, 3, 5, 7, 8, 72]))))))
(.force true [2, 2, 2, 3, 5, 7, 8, 10]
(.force true [2, 2, 3, 3, 5, 7, 8, 10]
(.force true [2, 3, 5, 5, 5, 7, 8, 10]
(.force true [2, 3, 5, 5, 7, 7, 8, 10]
(.force false [1, 1, 1, 4, 6, 9, 39, 40]
(.force false [1, 4, 6, 9, 9, 9, 45, 47]
(.leaf true [2, 2, 2, 3, 5, 7, 8, 101]))))))))
(.force true [2, 2, 2, 3, 5, 7, 8, 9]
(.force true [2, 2, 3, 3, 5, 7, 8, 9]
(.force true [2, 3, 3, 3, 5, 7, 8, 9]
(.force true [2, 3, 3, 5, 5, 7, 8, 9]
(.force true [2, 3, 5, 5, 7, 7, 8, 9]
(.force true [2, 3, 5, 7, 7, 7, 8, 9]
(.force false [1, 1, 1, 4, 6, 38, 39, 40]
(.force false [1, 4, 6, 6, 6, 42, 46, 48]
(.leaf true [2, 2, 2, 3, 5, 7, 8, 130]))))))))))))
(.fork 7
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 1, 4, 7, 8, 9, 10]
(.force false [1, 1, 4, 4, 7, 8, 9, 10]
(.force false [1, 4, 7, 7, 7, 8, 9, 10]
(.force false [1, 4, 7, 8, 8, 8, 9, 10]
(.force true [2, 2, 2, 3, 5, 6, 41, 44]
(.force true [2, 3, 5, 6, 6, 6, 53, 55]
(.leaf false [1, 1, 1, 4, 7, 8, 9, 105])))))))
(.fork 11
(.force false [1, 1, 1, 4, 7, 8, 9, 11]
(.force false [1, 4, 7, 8, 8, 9, 9, 11]
(.force true [2, 2, 2, 3, 5, 6, 10, 42]
(.force true [2, 3, 5, 6, 10, 10, 10, 57]
(.leaf false [1, 1, 1, 4, 7, 8, 9, 72])))))
(.force true [2, 2, 2, 3, 5, 6, 10, 11]
(.force true [2, 3, 5, 6, 10, 10, 10, 11]
(.force false [1, 1, 1, 4, 7, 8, 9, 41]
(.force false [1, 4, 7, 8, 8, 8, 9, 57]
(.leaf true [2, 2, 2, 3, 5, 6, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 4, 7, 8, 10, 11]
(.force false [1, 4, 7, 8, 10, 10, 10, 11]
(.force true [2, 2, 2, 3, 5, 6, 9, 43]
(.force true [2, 3, 5, 6, 9, 9, 9, 61]
(.leaf false [1, 1, 1, 4, 7, 8, 10, 72])))))
(.force true [2, 2, 2, 3, 5, 6, 9, 11]
(.force true [2, 3, 5, 6, 6, 9, 9, 11]
(.force false [1, 1, 1, 4, 7, 8, 10, 40]
(.force false [1, 4, 7, 8, 10, 10, 10, 51]
(.leaf true [2, 2, 2, 3, 5, 6, 9, 72]))))))
(.force true [2, 2, 2, 3, 5, 6, 9, 10]
(.force true [2, 2, 3, 3, 5, 6, 9, 10]
(.force true [2, 3, 5, 5, 5, 6, 9, 10]
(.force true [2, 3, 5, 5, 6, 9, 9, 10]
(.force false [1, 1, 1, 4, 7, 8, 39, 40]
(.force false [1, 4, 7, 8, 8, 8, 45, 49]
(.leaf true [2, 2, 2, 3, 5, 6, 9, 101])))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 4, 7, 9, 10, 11]
(.force false [1, 1, 4, 4, 7, 9, 10, 11]
(.force true [2, 2, 2, 3, 5, 6, 8, 44]
(.force true [2, 2, 2, 3, 5, 6, 44, 47]
(.leaf false [1, 4, 4, 4, 7, 9, 10, 72])))))
(.force true [2, 2, 2, 3, 5, 6, 8, 11]
(.force true [2, 3, 5, 6, 6, 8, 8, 11]
(.force false [1, 1, 1, 4, 7, 9, 10, 39]
(.force false [1, 4, 7, 9, 10, 10, 10, 49]
(.leaf true [2, 2, 2, 3, 5, 6, 8, 72]))))))
(.force true [2, 2, 2, 3, 5, 6, 8, 10]
(.force true [2, 2, 3, 3, 5, 6, 8, 10]
(.force true [2, 3, 5, 5, 5, 6, 8, 10]
(.force true [2, 3, 5, 5, 6, 6, 8, 10]
(.force false [1, 1, 1, 4, 7, 9, 38, 39]
(.force false [1, 4, 7, 9, 9, 9, 44, 45]
(.leaf true [2, 2, 2, 3, 5, 6, 8, 100]))))))))
(.force true [2, 2, 2, 3, 5, 6, 8, 9]
(.force true [2, 2, 3, 3, 5, 6, 8, 9]
(.force true [2, 3, 3, 3, 5, 6, 8, 9]
(.force true [2, 3, 5, 5, 5, 6, 8, 9]
(.force true [2, 3, 3, 5, 6, 6, 8, 9]
(.force true [2, 3, 5, 6, 6, 6, 8, 9]
(.force false [1, 1, 1, 4, 7, 37, 38, 39]
(.force false [1, 4, 7, 7, 7, 43, 42, 45]
(.leaf true [2, 2, 2, 3, 5, 6, 8, 128])))))))))))
(.fork 8
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 4, 8, 9, 10, 11]
(.force false [1, 1, 4, 4, 8, 9, 10, 11]
(.force true [2, 2, 2, 3, 5, 6, 7, 45]
(.force true [2, 2, 2, 3, 5, 6, 45, 48]
(.leaf false [1, 1, 4, 8, 8, 9, 10, 72])))))
(.force true [2, 2, 2, 3, 5, 6, 7, 11]
(.force true [2, 3, 5, 6, 6, 7, 7, 11]
(.force false [1, 1, 1, 4, 8, 9, 10, 38]
(.force false [1, 4, 8, 9, 10, 10, 10, 47]
(.leaf true [2, 2, 2, 3, 5, 6, 7, 72]))))))
(.force true [2, 2, 2, 3, 5, 6, 7, 10]
(.force true [2, 2, 3, 3, 5, 6, 7, 10]
(.force true [2, 3, 5, 5, 5, 6, 7, 10]
(.force true [2, 3, 5, 5, 6, 6, 7, 10]
(.force false [1, 1, 1, 4, 8, 9, 37, 38]
(.force false [1, 4, 8, 8, 9, 9, 43, 44]
(.leaf true [2, 2, 2, 3, 5, 6, 7, 99]))))))))
(.force true [2, 2, 2, 3, 5, 6, 7, 9]
(.force true [2, 2, 3, 3, 5, 6, 7, 9]
(.force true [2, 3, 3, 3, 5, 6, 7, 9]
(.force true [2, 2, 3, 5, 5, 6, 7, 9]
(.force true [2, 3, 5, 5, 5, 6, 7, 9]
(.force true [2, 3, 5, 5, 6, 6, 7, 9]
(.force false [1, 1, 1, 4, 8, 36, 37, 38]
(.force false [1, 4, 8, 8, 8, 39, 42, 43]
(.leaf true [2, 2, 2, 3, 5, 6, 7, 126]))))))))))
(.force true [2, 2, 2, 3, 5, 6, 7, 8]
(.force true [2, 2, 3, 3, 5, 6, 7, 8]
(.force true [2, 3, 3, 3, 5, 6, 7, 8]
(.force true [2, 2, 3, 5, 5, 6, 7, 8]
(.force true [2, 3, 5, 5, 5, 6, 7, 8]
(.force true [2, 3, 3, 5, 6, 6, 7, 8]
(.force true [2, 3, 5, 5, 6, 6, 7, 8]
(.force true [2, 3, 5, 6, 6, 7, 7, 8]
(.force false [1, 1, 1, 4, 35, 36, 37, 38]
(.force false [1, 4, 4, 4, 41, 40, 42, 44]
(.leaf true [2, 2, 2, 3, 5, 6, 7, 153])))))))))))))))
(.fork 5
(.fork 6
(.fork 7
(.fork 8
(.fork 9
(.force false [1, 1, 1, 5, 6, 7, 8, 9]
(.force false [1, 1, 5, 5, 6, 7, 8, 9]
(.force false [1, 5, 5, 5, 6, 7, 8, 9]
(.force false [1, 5, 6, 6, 7, 7, 8, 9]
(.force false [1, 5, 6, 7, 7, 7, 8, 9]
(.force false [1, 5, 6, 7, 8, 8, 8, 9]
(.force true [2, 2, 2, 3, 4, 38, 42, 46]
(.force true [2, 3, 4, 4, 4, 49, 50, 52]
(.leaf false [1, 1, 1, 5, 6, 7, 8, 139])))))))))
(.fork 10
(.force false [1, 1, 1, 5, 6, 7, 8, 10]
(.force false [1, 1, 5, 5, 6, 7, 8, 10]
(.force false [1, 5, 5, 6, 6, 7, 8, 10]
(.force false [1, 5, 6, 6, 6, 7, 8, 10]
(.force true [2, 2, 2, 3, 4, 9, 39, 43]
(.force true [2, 3, 4, 9, 9, 9, 48, 49]
(.leaf false [1, 1, 1, 5, 6, 7, 8, 104])))))))
(.fork 11
(.force false [1, 1, 1, 5, 6, 7, 8, 11]
(.force false [1, 5, 6, 7, 7, 8, 8, 11]
(.force true [2, 2, 2, 3, 4, 9, 10, 40]
(.force true [2, 3, 4, 9, 10, 10, 10, 53]
(.leaf false [1, 1, 1, 5, 6, 7, 8, 72])))))
(.force true [2, 2, 2, 3, 4, 9, 10, 11]
(.force true [2, 3, 4, 9, 10, 11, 11, 11]
(.force false [1, 1, 1, 5, 6, 7, 8, 43]
(.force false [1, 5, 6, 7, 8, 8, 8, 61]
(.leaf true [2, 2, 2, 3, 4, 9, 10, 72]))))))))
(.fork 9
(.fork 10
(.force false [1, 1, 1, 5, 6, 7, 9, 10]
(.force false [1, 1, 5, 5, 6, 7, 9, 10]
(.force false [1, 5, 6, 6, 6, 7, 9, 10]
(.force false [1, 5, 6, 7, 7, 7, 9, 10]
(.force true [2, 2, 2, 3, 4, 8, 40, 44]
(.force true [2, 3, 4, 8, 8, 8, 50, 52]
(.leaf false [1, 1, 1, 5, 6, 7, 9, 105])))))))
(.fork 11
(.force false [1, 1, 1, 5, 6, 7, 9, 11]
(.force false [1, 5, 6, 7, 7, 9, 9, 11]
(.force true [2, 2, 2, 3, 4, 8, 10, 41]
(.force true [2, 3, 4, 8, 10, 10, 10, 55]
(.leaf false [1, 1, 1, 5, 6, 7, 9, 72])))))
(.force true [2, 2, 2, 3, 4, 8, 10, 11]
(.force true [2, 3, 4, 8, 8, 10, 11, 11]
(.force false [1, 1, 1, 5, 6, 7, 9, 42]
(.force false [1, 5, 6, 7, 9, 9, 9, 57]
(.leaf true [2, 2, 2, 3, 4, 8, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 5, 6, 7, 10, 11]
(.force false [1, 5, 6, 7, 10, 10, 10, 11]
(.force true [2, 2, 2, 3, 4, 8, 9, 42]
(.force true [2, 3, 4, 8, 8, 9, 9, 60]
(.leaf false [1, 1, 1, 5, 6, 7, 10, 72])))))
(.force true [2, 2, 2, 3, 4, 8, 9, 11]
(.force true [2, 3, 4, 8, 8, 8, 9, 11]
(.force false [1, 1, 1, 5, 6, 7, 10, 41]
(.force false [1, 5, 6, 7, 10, 10, 10, 53]
(.leaf true [2, 2, 2, 3, 4, 8, 9, 72]))))))
(.force true [2, 2, 2, 3, 4, 8, 9, 10]
(.force true [2, 2, 3, 3, 4, 8, 9, 10]
(.force true [2, 3, 3, 4, 8, 8, 9, 10]
(.force true [2, 3, 4, 8, 8, 8, 9, 10]
(.force false [1, 1, 1, 5, 6, 7, 40, 41]
(.force false [1, 5, 6, 7, 7, 7, 47, 52]
(.leaf true [2, 2, 2, 3, 4, 8, 9, 102]))))))))))
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 1, 5, 6, 8, 9, 10]
(.force false [1, 1, 5, 5, 6, 8, 9, 10]
(.force false [1, 5, 5, 6, 8, 8, 9, 10]
(.force false [1, 5, 6, 8, 8, 8, 9, 10]
(.force true [2, 2, 2, 3, 4, 7, 41, 45]
(.force true [2, 3, 4, 7, 7, 7, 52, 55]
(.leaf false [1, 1, 1, 5, 6, 8, 9, 106])))))))
(.fork 11
(.force false [1, 1, 1, 5, 6, 8, 9, 11]
(.force false [1, 5, 6, 8, 8, 9, 9, 11]
(.force true [2, 2, 2, 3, 4, 7, 10, 42]
(.force true [2, 3, 4, 7, 10, 10, 10, 57]
(.leaf false [1, 1, 1, 5, 6, 8, 9, 72])))))
(.force true [2, 2, 2, 3, 4, 7, 10, 11]
(.force true [2, 3, 4, 7, 10, 10, 10, 11]
(.force false [1, 1, 1, 5, 6, 8, 9, 41]
(.force false [1, 5, 6, 8, 8, 8, 9, 57]
(.leaf true [2, 2, 2, 3, 4, 7, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 5, 6, 8, 10, 11]
(.force false [1, 5, 6, 8, 10, 10, 10, 11]
(.force true [2, 2, 2, 3, 4, 7, 9, 43]
(.force true [2, 3, 4, 7, 9, 9, 9, 61]
(.leaf false [1, 1, 1, 5, 6, 8, 10, 72])))))
(.force true [2, 2, 2, 3, 4, 7, 9, 11]
(.force true [2, 3, 4, 4, 7, 9, 11, 11]
(.force false [1, 1, 1, 5, 6, 8, 10, 40]
(.force false [1, 5, 6, 8, 10, 10, 10, 51]
(.leaf true [2, 2, 2, 3, 4, 7, 9, 72]))))))
(.force true [2, 2, 2, 3, 4, 7, 9, 10]
(.force true [2, 2, 3, 3, 4, 7, 9, 10]
(.force true [2, 3, 3, 4, 7, 7, 9, 10]
(.force true [2, 3, 4, 7, 7, 7, 9, 10]
(.force false [1, 1, 1, 5, 6, 8, 39, 40]
(.force false [1, 5, 6, 8, 8, 8, 45, 49]
(.leaf true [2, 2, 2, 3, 4, 7, 9, 101])))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 5, 6, 9, 10, 11]
(.force false [1, 1, 5, 5, 6, 9, 10, 11]
(.force true [2, 2, 2, 3, 4, 7, 8, 44]
(.force true [2, 2, 3, 3, 4, 7, 44, 48]
(.leaf false [1, 5, 5, 5, 6, 9, 10, 72])))))
(.force true [2, 2, 2, 3, 4, 7, 8, 11]
(.force true [2, 3, 4, 7, 7, 7, 8, 11]
(.force false [1, 1, 1, 5, 6, 9, 10, 39]
(.force false [1, 5, 6, 9, 10, 10, 10, 49]
(.leaf true [2, 2, 2, 3, 4, 7, 8, 72]))))))
(.force true [2, 2, 2, 3, 4, 7, 8, 10]
(.force true [2, 2, 3, 3, 4, 7, 8, 10]
(.force true [2, 3, 3, 4, 7, 7, 8, 10]
(.force true [2, 3, 4, 4, 7, 7, 8, 10]
(.force false [1, 1, 1, 5, 6, 9, 38, 39]
(.force false [1, 5, 6, 9, 9, 9, 44, 45]
(.leaf true [2, 2, 2, 3, 4, 7, 8, 100]))))))))
(.force true [2, 2, 2, 3, 4, 7, 8, 9]
(.force true [2, 2, 3, 3, 4, 7, 8, 9]
(.force true [2, 3, 3, 3, 4, 7, 8, 9]
(.force true [2, 2, 3, 4, 7, 7, 8, 9]
(.force true [2, 3, 3, 4, 7, 7, 8, 9]
(.force true [2, 3, 4, 7, 7, 7, 8, 9]
(.force false [1, 1, 1, 5, 6, 37, 38, 39]
(.force false [1, 5, 6, 6, 6, 42, 43, 47]
(.leaf true [2, 2, 2, 3, 4, 7, 8, 128]))))))))))))
(.fork 7
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 1, 5, 7, 8, 9, 10]
(.force false [1, 1, 5, 5, 7, 8, 9, 10]
(.force false [1, 5, 7, 7, 8, 8, 9, 10]
(.force false [1, 5, 7, 8, 8, 9, 9, 10]
(.force true [2, 2, 2, 3, 4, 6, 42, 46]
(.force true [2, 3, 4, 6, 6, 6, 55, 57]
(.leaf false [1, 1, 1, 5, 7, 8, 9, 107])))))))
(.fork 11
(.force false [1, 1, 1, 5, 7, 8, 9, 11]
(.force false [1, 5, 7, 8, 9, 9, 9, 11]
(.force true [2, 2, 2, 3, 4, 6, 10, 43]
(.force true [2, 3, 4, 6, 10, 10, 10, 59]
(.leaf false [1, 1, 1, 5, 7, 8, 9, 72])))))
(.force true [2, 2, 2, 3, 4, 6, 10, 11]
(.force true [2, 3, 4, 6, 10, 10, 10, 11]
(.force false [1, 1, 1, 5, 7, 8, 9, 40]
(.force false [1, 5, 7, 7, 8, 8, 9, 56]
(.leaf true [2, 2, 2, 3, 4, 6, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 5, 7, 8, 10, 11]
(.force false [1, 5, 7, 8, 10, 10, 11, 11]
(.force true [2, 2, 2, 3, 4, 6, 9, 44]
(.force true [2, 3, 4, 6, 9, 9, 9, 63]
(.leaf false [1, 1, 1, 5, 7, 8, 10, 72])))))
(.force true [2, 2, 2, 3, 4, 6, 9, 11]
(.force true [2, 3, 4, 6, 9, 9, 9, 11]
(.force false [1, 1, 1, 5, 7, 8, 10, 39]
(.force false [1, 5, 7, 8, 8, 8, 10, 53]
(.leaf true [2, 2, 2, 3, 4, 6, 9, 72]))))))
(.force true [2, 2, 2, 3, 4, 6, 9, 10]
(.force true [2, 2, 3, 3, 4, 6, 9, 10]
(.force true [2, 3, 4, 6, 6, 6, 9, 10]
(.force true [2, 2, 3, 4, 6, 9, 9, 10]
(.force false [1, 1, 1, 5, 7, 8, 38, 39]
(.force false [1, 5, 7, 8, 8, 8, 46, 45]
(.leaf true [2, 2, 2, 3, 4, 6, 9, 100])))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 5, 7, 9, 10, 11]
(.force false [1, 1, 5, 5, 7, 9, 10, 11]
(.force true [2, 2, 2, 3, 4, 6, 8, 45]
(.force true [2, 2, 3, 3, 4, 6, 45, 49]
(.leaf false [1, 5, 5, 5, 7, 9, 10, 72])))))
(.force true [2, 2, 2, 3, 4, 6, 8, 11]
(.force true [2, 3, 4, 6, 6, 8, 8, 11]
(.force false [1, 1, 1, 5, 7, 9, 10, 38]
(.force false [1, 5, 7, 9, 9, 10, 10, 48]
(.leaf true [2, 2, 2, 3, 4, 6, 8, 72]))))))
(.force true [2, 2, 2, 3, 4, 6, 8, 10]
(.force true [2, 2, 3, 3, 4, 6, 8, 10]
(.force true [2, 3, 4, 4, 4, 6, 8, 10]
(.force true [2, 3, 4, 6, 6, 6, 8, 10]
(.force false [1, 1, 1, 5, 7, 9, 37, 38]
(.force false [1, 5, 7, 9, 9, 9, 41, 45]
(.leaf true [2, 2, 2, 3, 4, 6, 8, 99]))))))))
(.force true [2, 2, 2, 3, 4, 6, 8, 9]
(.force true [2, 2, 3, 3, 4, 6, 8, 9]
(.force true [2, 3, 3, 3, 4, 6, 8, 9]
(.force true [2, 3, 4, 4, 4, 6, 8, 9]
(.force true [2, 3, 4, 4, 6, 6, 8, 9]
(.force true [2, 3, 4, 6, 6, 6, 8, 9]
(.force false [1, 1, 1, 5, 7, 36, 37, 38]
(.force false [1, 5, 7, 7, 7, 40, 42, 44]
(.leaf true [2, 2, 2, 3, 4, 6, 8, 126])))))))))))
(.fork 8
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 5, 8, 9, 10, 11]
(.force false [1, 1, 5, 5, 8, 9, 10, 11]
(.force true [2, 2, 2, 3, 4, 6, 7, 46]
(.force true [2, 2, 2, 3, 4, 6, 46, 50]
(.leaf false [1, 5, 5, 5, 8, 9, 10, 72])))))
(.force true [2, 2, 2, 3, 4, 6, 7, 11]
(.force true [2, 3, 4, 6, 6, 6, 7, 11]
(.force false [1, 1, 1, 5, 8, 9, 10, 37]
(.force false [1, 5, 8, 9, 10, 10, 10, 45]
(.leaf true [2, 2, 2, 3, 4, 6, 7, 72]))))))
(.force true [2, 2, 2, 3, 4, 6, 7, 10]
(.force true [2, 2, 3, 3, 4, 6, 7, 10]
(.force true [2, 3, 3, 4, 6, 6, 7, 10]
(.force true [2, 3, 4, 4, 6, 6, 7, 10]
(.force false [1, 1, 1, 5, 8, 9, 36, 37]
(.force false [1, 5, 8, 9, 9, 9, 41, 42]
(.leaf true [2, 2, 2, 3, 4, 6, 7, 98]))))))))
(.force true [2, 2, 2, 3, 4, 6, 7, 9]
(.force true [2, 2, 3, 3, 4, 6, 7, 9]
(.force true [2, 3, 3, 3, 4, 6, 7, 9]
(.force true [2, 3, 4, 4, 4, 6, 7, 9]
(.force true [2, 3, 3, 4, 6, 6, 7, 9]
(.force true [2, 3, 4, 4, 6, 6, 7, 9]
(.force false [1, 1, 1, 5, 8, 35, 36, 37]
(.force false [1, 5, 8, 8, 8, 39, 40, 41]
(.leaf true [2, 2, 2, 3, 4, 6, 7, 124]))))))))))
(.force true [2, 2, 2, 3, 4, 6, 7, 8]
(.force true [2, 2, 3, 3, 4, 6, 7, 8]
(.force true [2, 3, 3, 3, 4, 6, 7, 8]
(.force true [2, 3, 3, 4, 4, 6, 7, 8]
(.force true [2, 3, 4, 4, 4, 6, 7, 8]
(.force true [2, 3, 3, 4, 6, 6, 7, 8]
(.force true [2, 3, 4, 6, 6, 6, 7, 8]
(.force true [2, 3, 4, 4, 6, 7, 7, 8]
(.force false [1, 1, 1, 5, 34, 35, 36, 37]
(.force false [1, 5, 5, 5, 38, 39, 42, 41]
(.leaf true [2, 2, 2, 3, 4, 6, 7, 150]))))))))))))))
(.fork 6
(.fork 7
(.fork 8
(.fork 9
(.fork 10
(.force false [1, 1, 1, 6, 7, 8, 9, 10]
(.force false [1, 1, 6, 6, 7, 8, 9, 10]
(.force false [1, 6, 7, 8, 8, 9, 9, 10]
(.force false [1, 6, 7, 8, 9, 9, 10, 10]
(.force true [2, 2, 2, 3, 4, 5, 43, 48]
(.force true [2, 3, 4, 5, 5, 5, 58, 60]
(.leaf false [1, 1, 1, 6, 7, 8, 9, 109])))))))
(.fork 11
(.force false [1, 1, 1, 6, 7, 8, 9, 11]
(.force false [1, 6, 7, 8, 8, 9, 11, 11]
(.force true [2, 2, 2, 3, 4, 5, 10, 44]
(.force true [2, 3, 4, 5, 10, 10, 10, 61]
(.leaf false [1, 1, 1, 6, 7, 8, 9, 72])))))
(.force true [2, 2, 2, 3, 4, 5, 10, 11]
(.force true [2, 3, 4, 5, 10, 10, 10, 11]
(.force false [1, 1, 1, 6, 7, 8, 9, 39]
(.force false [1, 6, 7, 7, 7, 8, 9, 55]
(.leaf true [2, 2, 2, 3, 4, 5, 10, 72])))))))
(.fork 10
(.fork 11
(.force false [1, 1, 1, 6, 7, 8, 10, 11]
(.force false [1, 6, 7, 8, 10, 11, 11, 11]
(.force true [2, 2, 2, 3, 4, 5, 9, 45]
(.force true [2, 3, 4, 5, 9, 9, 9, 65]
(.leaf false [1, 1, 1, 6, 7, 8, 10, 72])))))
(.force true [2, 2, 2, 3, 4, 5, 9, 11]
(.force true [2, 3, 4, 4, 5, 9, 9, 11]
(.force false [1, 1, 1, 6, 7, 8, 10, 38]
(.force false [1, 6, 7, 8, 10, 10, 10, 47]
(.leaf true [2, 2, 2, 3, 4, 5, 9, 72]))))))
(.force true [2, 2, 2, 3, 4, 5, 9, 10]
(.force true [2, 2, 3, 3, 4, 5, 9, 10]
(.force true [2, 3, 4, 5, 5, 5, 9, 10]
(.force true [2, 3, 3, 4, 5, 9, 9, 10]
(.force false [1, 1, 1, 6, 7, 8, 37, 38]
(.force false [1, 6, 7, 8, 8, 8, 43, 45]
(.leaf true [2, 2, 2, 3, 4, 5, 9, 99])))))))))
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 6, 7, 9, 10, 11]
(.force true [2, 2, 2, 3, 4, 5, 8, 46]
(.force true [2, 3, 3, 4, 5, 8, 46, 46]
(.leaf false [1, 6, 6, 6, 7, 9, 10, 72]))))
(.force true [2, 2, 2, 3, 4, 5, 8, 11]
(.force true [2, 3, 4, 4, 5, 8, 8, 11]
(.force false [1, 1, 1, 6, 7, 9, 10, 37]
(.force false [1, 6, 7, 9, 10, 10, 10, 45]
(.leaf true [2, 2, 2, 3, 4, 5, 8, 72]))))))
(.force true [2, 2, 2, 3, 4, 5, 8, 10]
(.force true [2, 2, 3, 3, 4, 5, 8, 10]
(.force true [2, 3, 4, 4, 5, 5, 8, 10]
(.force true [2, 3, 4, 5, 5, 5, 8, 10]
(.force false [1, 1, 1, 6, 7, 9, 36, 37]
(.force false [1, 6, 7, 9, 9, 9, 41, 42]
(.leaf true [2, 2, 2, 3, 4, 5, 8, 98]))))))))
(.force true [2, 2, 2, 3, 4, 5, 8, 9]
(.force true [2, 2, 3, 3, 4, 5, 8, 9]
(.force true [2, 3, 3, 3, 4, 5, 8, 9]
(.force true [2, 3, 4, 4, 4, 5, 8, 9]
(.force true [2, 3, 4, 5, 5, 5, 8, 9]
(.force true [2, 3, 3, 4, 5, 8, 8, 9]
(.force false [1, 1, 1, 6, 7, 35, 36, 37]
(.force false [1, 6, 7, 7, 7, 39, 41, 42]
(.leaf true [2, 2, 2, 3, 4, 5, 8, 124])))))))))))
(.fork 8
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 6, 8, 9, 10, 11]
(.force true [2, 2, 2, 3, 4, 5, 7, 47]
(.force true [2, 3, 3, 4, 5, 7, 47, 47]
(.leaf false [1, 6, 6, 6, 8, 9, 10, 72]))))
(.force true [2, 2, 2, 3, 4, 5, 7, 11]
(.force true [2, 3, 4, 4, 5, 7, 7, 11]
(.force false [1, 1, 1, 6, 8, 9, 10, 36]
(.force false [1, 6, 8, 9, 10, 10, 10, 43]
(.leaf true [2, 2, 2, 3, 4, 5, 7, 72]))))))
(.force true [2, 2, 2, 3, 4, 5, 7, 10]
(.force true [2, 2, 3, 3, 4, 5, 7, 10]
(.force true [2, 3, 4, 4, 4, 5, 7, 10]
(.force true [2, 3, 4, 5, 5, 5, 7, 10]
(.force false [1, 1, 1, 6, 8, 9, 35, 36]
(.force false [1, 6, 8, 9, 9, 9, 39, 41]
(.leaf true [2, 2, 2, 3, 4, 5, 7, 97]))))))))
(.force true [2, 2, 2, 3, 4, 5, 7, 9]
(.force true [2, 2, 3, 3, 4, 5, 7, 9]
(.force true [2, 3, 3, 3, 4, 5, 7, 9]
(.force true [2, 3, 3, 4, 4, 5, 7, 9]
(.force true [2, 3, 4, 4, 5, 5, 7, 9]
(.force true [2, 3, 4, 5, 5, 5, 7, 9]
(.force false [1, 1, 1, 6, 8, 34, 35, 36]
(.force false [1, 6, 8, 8, 8, 37, 39, 40]
(.leaf true [2, 2, 2, 3, 4, 5, 7, 122]))))))))))
(.force true [2, 2, 2, 3, 4, 5, 7, 8]
(.force true [2, 2, 3, 3, 4, 5, 7, 8]
(.force true [2, 3, 3, 3, 4, 5, 7, 8]
(.force true [2, 3, 3, 4, 4, 5, 7, 8]
(.force true [2, 3, 4, 4, 5, 5, 7, 8]
(.force true [2, 3, 4, 5, 5, 5, 7, 8]
(.force true [2, 3, 4, 4, 5, 7, 7, 8]
(.force false [1, 1, 1, 6, 33, 34, 35, 36]
(.force false [1, 6, 6, 6, 36, 38, 39, 40]
(.leaf true [2, 2, 2, 3, 4, 5, 7, 147]))))))))))))
(.fork 7
(.fork 8
(.fork 9
(.fork 10
(.fork 11
(.force false [1, 1, 1, 7, 8, 9, 10, 11]
(.force true [2, 2, 2, 3, 4, 5, 6, 48]
(.force true [2, 3, 4, 5, 5, 6, 48, 48]
(.leaf false [1, 7, 7, 7, 8, 9, 10, 72]))))
(.force true [2, 2, 2, 3, 4, 5, 6, 11]
(.force true [2, 3, 4, 5, 5, 5, 6, 11]
(.force false [1, 1, 1, 7, 8, 9, 10, 35]
(.force false [1, 7, 8, 9, 10, 10, 10, 41]
(.leaf true [2, 2, 2, 3, 4, 5, 6, 72]))))))
(.force true [2, 2, 2, 3, 4, 5, 6, 10]
(.force true [2, 2, 3, 3, 4, 5, 6, 10]
(.force true [2, 3, 4, 4, 4, 5, 6, 10]
(.force true [2, 3, 4, 4, 5, 5, 6, 10]
(.force false [1, 1, 1, 7, 8, 9, 34, 35]
(.force false [1, 7, 8, 9, 9, 9, 38, 39]
(.leaf true [2, 2, 2, 3, 4, 5, 6, 96]))))))))
(.force true [2, 2, 2, 3, 4, 5, 6, 9]
(.force true [2, 2, 3, 3, 4, 5, 6, 9]
(.force true [2, 3, 3, 3, 4, 5, 6, 9]
(.force true [2, 3, 3, 4, 4, 5, 6, 9]
(.force true [2, 3, 4, 4, 4, 5, 6, 9]
(.force true [2, 3, 4, 5, 5, 5, 6, 9]
(.force false [1, 1, 1, 7, 8, 33, 34, 35]
(.force false [1, 7, 8, 8, 8, 36, 37, 39]
(.leaf true [2, 2, 2, 3, 4, 5, 6, 120]))))))))))
(.force true [2, 2, 2, 3, 4, 5, 6, 8]
(.force true [2, 2, 3, 3, 4, 5, 6, 8]
(.force true [2, 3, 3, 3, 4, 5, 6, 8]
(.force true [2, 3, 3, 4, 4, 5, 6, 8]
(.force true [2, 3, 4, 4, 4, 5, 6, 8]
(.force true [2, 3, 4, 4, 5, 5, 6, 8]
(.force true [2, 3, 4, 5, 5, 5, 6, 8]
(.force false [1, 1, 1, 7, 32, 33, 34, 35]
(.force false [1, 7, 7, 7, 35, 36, 37, 38]
(.leaf true [2, 2, 2, 3, 4, 5, 6, 144])))))))))))
(.force true [2, 2, 2, 3, 4, 5, 6, 7]
(.force true [2, 2, 3, 3, 4, 5, 6, 7]
(.force true [2, 3, 3, 3, 4, 5, 6, 7]
(.force true [2, 3, 3, 4, 4, 5, 6, 7]
(.force true [2, 3, 4, 4, 4, 5, 6, 7]
(.force true [2, 3, 4, 5, 5, 5, 6, 7]
(.force true [2, 3, 4, 5, 5, 6, 6, 7]
(.force true [2, 3, 4, 5, 6, 6, 6, 7]
(.force true [2, 3, 4, 5, 6, 6, 7, 7]
(.force false [1, 1, 1, 31, 32, 33, 34, 35]
(.force false [1, 1, 1, 35, 37, 38, 39, 40]
(.leaf true [2, 2, 2, 3, 4, 5, 6, 168]))))))))))))))))))

theorem case68 : Forces false 8 6 (N 8 6) :=
  certified witness (by decide +kernel)
#print axioms case68
end Schur
