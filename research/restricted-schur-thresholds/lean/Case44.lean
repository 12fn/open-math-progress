import Checker
namespace Schur
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
private def witness : Tree :=
(.fork 2
(.fork 3
(.fork 4
(.force false [1, 2, 3, 4]
(.fork 5
(.force false [1, 2, 3, 5]
(.force false [1, 2, 4, 5]
(.force false [1, 3, 4, 5]
(.force false [2, 3, 4, 5]
(.force true [10, 11, 12, 13]
(.force false [1, 2, 3, 46]
(.fork 6
(.force false [2, 3, 4, 6]
(.leaf true [11, 12, 14, 15]))
(.force true [10, 11, 12, 6]
(.force true [12, 13, 14, 6]
(.leaf false [1, 2, 3, 39]))))))))))
(.fork 6
(.force false [1, 2, 3, 6]
(.force false [1, 2, 4, 6]
(.force false [1, 3, 4, 6]
(.force false [2, 3, 4, 6]
(.force true [10, 5, 12, 13]
(.force true [5, 12, 14, 15]
(.leaf false [1, 2, 3, 40])))))))
(.fork 7
(.force false [1, 2, 3, 7]
(.force false [1, 2, 4, 7]
(.force false [1, 3, 4, 7]
(.force true [10, 5, 6, 13]
(.force true [5, 6, 14, 15]
(.leaf false [1, 2, 3, 34]))))))
(.force true [10, 5, 6, 7]
(.force false [1, 2, 4, 28]
(.force false [1, 3, 4, 28]
(.fork 8
(.force false [1, 2, 3, 8]
(.leaf true [10, 5, 6, 14]))
(.force true [5, 6, 7, 8]
(.force false [1, 2, 3, 26]
(.fork 9
(.force false [1, 2, 3, 9]
(.leaf true [10, 5, 6, 15]))
(.leaf true [10, 6, 7, 9]))))))))))))
(.fork 5
(.force false [1, 2, 3, 5]
(.fork 6
(.force false [1, 2, 3, 6]
(.force false [1, 2, 5, 6]
(.force false [1, 3, 5, 6]
(.force false [2, 3, 5, 6]
(.force true [4, 11, 12, 14]
(.force true [4, 12, 15, 16]
(.leaf false [1, 2, 3, 41])))))))
(.fork 7
(.force false [1, 2, 3, 7]
(.force false [2, 3, 5, 7]
(.force true [4, 11, 6, 13]
(.force true [4, 6, 13, 17]
(.leaf false [1, 2, 3, 34])))))
(.force true [4, 11, 6, 7]
(.force false [1, 2, 5, 28]
(.fork 8
(.force false [1, 2, 3, 8]
(.leaf true [4, 11, 7, 14]))
(.force true [4, 6, 7, 8]
(.force true [11, 6, 7, 8]
(.force false [1, 2, 3, 25]
(.force true [4, 6, 7, 31]
(.fork 9
(.leaf false [2, 5, 32, 9])
(.leaf true [4, 11, 7, 9]))))))))))))
(.fork 6
(.force false [1, 2, 3, 6]
(.fork 7
(.force false [1, 2, 3, 7]
(.force false [2, 3, 6, 7]
(.force true [4, 5, 12, 13]
(.force true [4, 5, 13, 18]
(.leaf false [1, 2, 3, 34])))))
(.force true [4, 5, 12, 7]
(.force false [1, 2, 6, 28]
(.fork 8
(.force false [1, 2, 3, 8]
(.leaf true [4, 12, 7, 14]))
(.force true [4, 5, 12, 8]
(.force true [4, 5, 7, 8]
(.force false [1, 2, 3, 29]
(.force false [1, 2, 3, 24]
(.force true [4, 5, 8, 35]
(.force true [4, 5, 7, 30]
(.leaf false [1, 2, 3, 46]))))))))))))
(.fork 7
(.force false [1, 2, 3, 7]
(.force true [4, 5, 6, 13]
(.force false [1, 2, 7, 28]
(.fork 8
(.force false [1, 2, 3, 8]
(.leaf true [5, 6, 13, 14]))
(.force true [4, 5, 6, 8]
(.force true [5, 6, 13, 8]
(.force false [1, 2, 3, 23]
(.force false [2, 3, 7, 32]
(.leaf true [4, 5, 6, 29])))))))))
(.force true [4, 5, 6, 7]
(.force false [1, 2, 3, 22]
(.force true [4, 5, 6, 28]
(.force true [4, 6, 7, 28]
(.force false [1, 2, 3, 43]
(.force false [1, 2, 3, 45]
(.fork 8
(.force false [1, 2, 3, 8]
(.leaf true [4, 5, 28, 14]))
(.leaf true [6, 7, 28, 8]))))))))))))
(.fork 4
(.fork 5
(.force false [1, 2, 4, 5]
(.fork 6
(.force false [1, 2, 4, 6]
(.force false [1, 2, 5, 6]
(.force false [1, 4, 5, 6]
(.force false [2, 4, 5, 6]
(.force true [3, 12, 13, 14]
(.force true [3, 13, 16, 17]
(.leaf false [1, 2, 4, 42])))))))
(.fork 7
(.force false [1, 2, 4, 7]
(.force false [1, 2, 5, 7]
(.force false [2, 4, 5, 7]
(.force true [3, 12, 6, 14]
(.force true [3, 6, 15, 18]
(.leaf false [1, 2, 4, 35]))))))
(.force true [3, 12, 6, 7]
(.force false [1, 2, 5, 28]
(.fork 8
(.force false [1, 2, 4, 8]
(.leaf true [3, 12, 6, 15]))
(.force true [3, 12, 6, 8]
(.force true [3, 6, 7, 8]
(.force false [1, 2, 4, 24]
(.force true [3, 6, 7, 31]
(.fork 9
(.leaf false [4, 5, 29, 9])
(.leaf true [3, 12, 7, 9]))))))))))))
(.fork 6
(.force false [1, 2, 4, 6]
(.fork 7
(.force false [1, 2, 4, 7]
(.force false [1, 2, 6, 7]
(.force false [1, 4, 6, 7]
(.force true [3, 5, 13, 14]
(.force true [3, 5, 16, 18]
(.leaf false [1, 2, 4, 35]))))))
(.force true [3, 5, 13, 7]
(.force false [2, 4, 6, 28]
(.fork 8
(.force false [1, 2, 4, 8]
(.leaf true [5, 13, 7, 15]))
(.force true [3, 5, 7, 8]
(.force true [5, 13, 7, 8]
(.force false [1, 2, 4, 23]
(.force false [2, 4, 6, 33]
(.leaf true [3, 5, 7, 30]))))))))))
(.fork 7
(.force false [1, 2, 4, 7]
(.force true [3, 5, 6, 14]
(.force false [1, 2, 7, 28]
(.fork 8
(.force false [1, 2, 4, 8]
(.leaf true [3, 6, 14, 15]))
(.force true [3, 5, 6, 8]
(.force true [3, 5, 14, 8]
(.force false [1, 2, 4, 22]
(.force false [2, 4, 7, 30]
(.leaf true [3, 5, 6, 29])))))))))
(.force true [3, 5, 6, 7]
(.force false [1, 2, 4, 21]
(.force true [3, 5, 6, 28]
(.force true [3, 6, 7, 28]
(.force false [1, 2, 4, 42]
(.force false [1, 2, 4, 44]
(.fork 8
(.force false [1, 2, 4, 8]
(.leaf true [3, 5, 28, 15]))
(.leaf true [6, 7, 28, 8])))))))))))
(.fork 5
(.fork 6
(.force false [1, 2, 5, 6]
(.fork 7
(.force false [1, 2, 5, 7]
(.force false [1, 2, 6, 7]
(.force true [3, 4, 14, 15]
(.force true [3, 14, 15, 16]
(.leaf false [1, 5, 6, 36])))))
(.force true [3, 4, 14, 7]
(.force false [1, 2, 6, 28]
(.fork 8
(.force false [1, 2, 5, 8]
(.leaf true [3, 4, 14, 16]))
(.force true [3, 4, 7, 8]
(.force true [3, 14, 7, 8]
(.force false [1, 2, 5, 22]
(.force false [1, 5, 6, 32]
(.leaf true [3, 4, 7, 30]))))))))))
(.fork 7
(.force false [1, 2, 5, 7]
(.force true [3, 4, 6, 15]
(.force false [1, 2, 7, 28]
(.force false [2, 5, 7, 28]
(.fork 8
(.force false [1, 2, 5, 8]
(.leaf true [3, 4, 15, 16]))
(.force true [3, 4, 6, 8]
(.force false [1, 2, 5, 21]
(.leaf true [3, 4, 6, 29]))))))))
(.force true [3, 4, 6, 7]
(.force false [1, 2, 5, 20]
(.force true [3, 4, 6, 28]
(.force true [3, 4, 7, 28]
(.force false [1, 2, 5, 41]
(.force false [1, 2, 5, 42]
(.fork 8
(.force false [1, 5, 20, 8]
(.leaf true [3, 6, 7, 34]))
(.leaf true [6, 7, 28, 8]))))))))))
(.fork 6
(.fork 7
(.force false [1, 2, 6, 7]
(.force true [3, 4, 5, 16]
(.force false [1, 2, 6, 28]
(.force true [3, 4, 5, 37]
(.fork 8
(.leaf false [6, 7, 28, 8])
(.force true [3, 4, 5, 8]
(.force true [3, 4, 16, 8]
(.force false [1, 2, 6, 20]
(.force false [1, 2, 7, 31]
(.leaf true [3, 4, 5, 29]))))))))))
(.force true [3, 4, 5, 7]
(.force false [1, 2, 6, 19]
(.force true [3, 4, 7, 28]
(.force true [3, 5, 7, 28]
(.force false [1, 2, 6, 43]
(.fork 8
(.force false [1, 2, 6, 8]
(.leaf true [3, 4, 28, 17]))
(.force true [3, 4, 5, 8]
(.leaf false [1, 2, 19, 20])))))))))
(.force true [3, 4, 5, 6]
(.fork 7
(.force false [1, 2, 18, 7]
(.force true [3, 4, 6, 28]
(.fork 8
(.leaf false [1, 2, 7, 8])
(.force true [3, 4, 5, 8]
(.leaf false [1, 2, 18, 20])))))
(.force true [3, 4, 5, 7]
(.force true [3, 4, 6, 7]
(.force true [4, 5, 6, 7]
(.force false [1, 2, 18, 19]
(.force true [3, 4, 5, 40]
(.fork 8
(.leaf false [2, 20, 22, 8])
(.force true [4, 5, 7, 8]
(.force true [4, 6, 7, 8]
(.leaf false [1, 2, 24, 25])))))))))))))))
(.fork 3
(.fork 4
(.fork 5
(.force false [1, 3, 4, 5]
(.fork 6
(.force false [1, 3, 4, 6]
(.force false [1, 3, 5, 6]
(.force false [1, 4, 5, 6]
(.force false [3, 4, 5, 6]
(.force true [2, 13, 14, 15]
(.force false [1, 3, 4, 44]
(.fork 7
(.force false [1, 4, 5, 7]
(.leaf true [2, 15, 18, 17]))
(.leaf true [14, 15, 16, 7]))))))))
(.fork 7
(.force false [1, 3, 4, 7]
(.force false [1, 4, 5, 7]
(.force false [3, 4, 5, 7]
(.force true [2, 13, 6, 15]
(.force true [2, 6, 17, 19]
(.leaf false [1, 3, 4, 36]))))))
(.force true [2, 13, 6, 7]
(.force false [1, 3, 5, 28]
(.fork 8
(.force false [1, 3, 4, 8]
(.leaf true [2, 13, 6, 16]))
(.force true [2, 6, 7, 8]
(.force true [13, 6, 7, 8]
(.force false [1, 3, 4, 23]
(.force false [3, 4, 5, 34]
(.leaf true [2, 6, 7, 31])))))))))))
(.fork 6
(.force false [1, 3, 4, 6]
(.fork 7
(.force false [1, 3, 4, 7]
(.force false [1, 3, 6, 7]
(.force false [3, 4, 6, 7]
(.force true [2, 5, 14, 15]
(.force true [2, 5, 17, 20]
(.leaf false [1, 3, 4, 36]))))))
(.force true [2, 5, 14, 7]
(.force false [1, 4, 6, 28]
(.fork 8
(.force false [1, 3, 4, 8]
(.leaf true [2, 14, 7, 16]))
(.force true [2, 5, 7, 8]
(.force true [2, 14, 7, 8]
(.force false [1, 3, 4, 22]
(.force false [3, 4, 6, 31]
(.leaf true [2, 5, 7, 30]))))))))))
(.fork 7
(.force false [1, 3, 4, 7]
(.force true [2, 5, 6, 15]
(.force false [1, 3, 7, 28]
(.force false [3, 4, 7, 28]
(.fork 8
(.force false [1, 3, 4, 8]
(.leaf true [2, 6, 15, 16]))
(.force true [2, 5, 6, 8]
(.force false [1, 3, 4, 21]
(.leaf true [2, 5, 6, 29]))))))))
(.force true [2, 5, 6, 7]
(.force false [1, 3, 4, 20]
(.force true [2, 5, 6, 28]
(.force true [2, 6, 7, 28]
(.force false [1, 3, 4, 41]
(.force false [1, 3, 4, 43]
(.fork 8
(.force false [1, 3, 4, 8]
(.leaf true [2, 5, 28, 16]))
(.leaf true [6, 7, 28, 8])))))))))))
(.fork 5
(.fork 6
(.force false [1, 3, 5, 6]
(.fork 7
(.force false [1, 3, 5, 7]
(.force false [1, 5, 6, 7]
(.force false [3, 5, 6, 7]
(.force true [2, 4, 15, 16]
(.force true [2, 4, 19, 21]
(.leaf false [1, 3, 5, 37]))))))
(.force true [2, 4, 15, 7]
(.force false [1, 3, 6, 28]
(.fork 8
(.force false [1, 3, 5, 8]
(.leaf true [2, 4, 15, 17]))
(.force true [2, 4, 15, 8]
(.force true [2, 4, 7, 8]
(.force false [3, 5, 6, 29]
(.force false [1, 3, 5, 21]
(.leaf true [2, 4, 7, 30]))))))))))
(.fork 7
(.force false [1, 3, 5, 7]
(.force true [2, 4, 6, 16]
(.force false [1, 3, 5, 28]
(.force false [1, 3, 7, 28]
(.force true [2, 4, 6, 37]
(.fork 8
(.force false [1, 3, 5, 8]
(.leaf true [2, 4, 16, 17]))
(.force true [4, 6, 16, 8]
(.leaf false [3, 5, 7, 34]))))))))
(.force true [2, 4, 6, 7]
(.force false [1, 3, 5, 19]
(.force true [2, 4, 6, 28]
(.force true [2, 4, 7, 28]
(.force false [1, 3, 5, 40]
(.force false [1, 3, 5, 41]
(.fork 8
(.force false [1, 5, 19, 8]
(.leaf true [4, 6, 7, 33]))
(.leaf true [6, 7, 28, 8]))))))))))
(.fork 6
(.fork 7
(.force false [1, 3, 6, 7]
(.force true [2, 4, 5, 17]
(.force false [1, 3, 6, 28]
(.force false [1, 3, 7, 28]
(.force true [2, 4, 5, 38]
(.force true [2, 4, 5, 39]
(.fork 8
(.leaf false [6, 7, 28, 8])
(.force true [4, 5, 17, 8]
(.leaf false [3, 6, 7, 34])))))))))
(.force true [2, 4, 5, 7]
(.force false [1, 3, 6, 18]
(.force true [2, 4, 7, 28]
(.fork 8
(.leaf false [1, 3, 6, 8])
(.force true [2, 4, 5, 8]
(.leaf false [1, 3, 18, 19])))))))
(.force true [2, 4, 5, 6]
(.fork 7
(.force false [1, 3, 17, 7]
(.force true [2, 4, 5, 28]
(.force true [2, 4, 6, 28]
(.force false [1, 3, 7, 39]
(.fork 8
(.force false [3, 17, 7, 8]
(.leaf true [4, 5, 6, 35]))
(.force true [2, 4, 5, 8]
(.leaf false [1, 3, 17, 19])))))))
(.force true [2, 4, 5, 7]
(.force true [2, 4, 6, 7]
(.force true [2, 5, 6, 7]
(.force true [4, 5, 6, 7]
(.force false [1, 3, 17, 18]
(.force true [2, 4, 5, 39]
(.fork 8
(.leaf false [3, 19, 20, 8])
(.force true [4, 5, 7, 8]
(.leaf false [1, 3, 22, 24]))))))))))))))
(.fork 4
(.fork 5
(.fork 6
(.force false [1, 4, 5, 6]
(.fork 7
(.force false [1, 4, 5, 7]
(.force false [1, 4, 6, 7]
(.force false [1, 5, 6, 7]
(.force false [4, 5, 6, 7]
(.force true [2, 3, 16, 17]
(.force false [1, 4, 5, 38]
(.force false [1, 5, 6, 38]
(.fork 8
(.force false [4, 5, 6, 8]
(.leaf true [2, 3, 22, 23]))
(.leaf true [3, 18, 19, 8])))))))))
(.force true [2, 3, 16, 7]
(.force false [1, 4, 6, 28]
(.force false [4, 5, 6, 28]
(.fork 8
(.force false [1, 4, 5, 8]
(.leaf true [2, 3, 16, 18]))
(.force true [2, 3, 7, 8]
(.force false [1, 4, 5, 20]
(.leaf true [2, 3, 8, 30])))))))))
(.fork 7
(.force false [1, 4, 5, 7]
(.force true [2, 3, 6, 17]
(.force false [1, 4, 7, 28]
(.force false [1, 5, 7, 28]
(.force true [2, 3, 6, 41]
(.fork 8
(.force false [1, 4, 5, 8]
(.leaf true [2, 3, 17, 18]))
(.force true [2, 3, 6, 8]
(.leaf false [1, 4, 28, 19]))))))))
(.force true [2, 3, 6, 7]
(.force false [1, 4, 5, 18]
(.force true [2, 3, 6, 28]
(.force false [1, 4, 5, 39]
(.fork 8
(.leaf false [1, 4, 5, 8])
(.leaf true [6, 7, 28, 8]))))))))
(.fork 6
(.fork 7
(.force false [1, 4, 6, 7]
(.force true [2, 3, 5, 18]
(.force false [1, 4, 6, 28]
(.force true [2, 3, 5, 39]
(.fork 8
(.leaf false [6, 7, 28, 8])
(.leaf true [2, 3, 5, 8]))))))
(.force true [2, 3, 5, 7]
(.force false [1, 4, 6, 17]
(.force true [2, 3, 5, 28]
(.force true [2, 3, 7, 28]
(.force false [1, 4, 6, 38]
(.fork 8
(.force false [4, 6, 17, 8]
(.leaf true [2, 5, 7, 35]))
(.force true [2, 3, 5, 8]
(.leaf false [1, 4, 17, 18])))))))))
(.force true [2, 3, 5, 6]
(.fork 7
(.force false [1, 4, 16, 7]
(.force true [2, 3, 6, 28]
(.force true [3, 5, 6, 28]
(.fork 8
(.force false [1, 4, 7, 8]
(.force true [2, 3, 5, 20]
(.leaf false [1, 4, 7, 30])))
(.force true [2, 3, 5, 8]
(.leaf false [1, 4, 16, 18]))))))
(.force true [2, 3, 5, 7]
(.force true [2, 3, 6, 7]
(.force false [1, 4, 16, 17]
(.force false [1, 16, 17, 18]
(.leaf true [3, 5, 6, 38])))))))))
(.fork 5
(.fork 6
(.fork 7
(.force false [1, 5, 6, 7]
(.force true [2, 3, 4, 19]
(.force false [1, 5, 6, 28]
(.force false [1, 6, 7, 28]
(.force true [2, 3, 4, 40]
(.force true [2, 3, 4, 42]
(.fork 8
(.leaf false [6, 7, 28, 8])
(.force true [2, 3, 4, 8]
(.leaf false [1, 5, 28, 17])))))))))
(.force true [2, 3, 4, 7]
(.force false [1, 5, 6, 16]
(.force true [2, 3, 4, 28]
(.force true [2, 3, 7, 28]
(.force false [1, 5, 6, 37]
(.fork 8
(.force false [5, 6, 16, 8]
(.leaf true [3, 4, 7, 35]))
(.force true [2, 3, 4, 8]
(.leaf false [1, 6, 16, 17])))))))))
(.force true [2, 3, 4, 6]
(.fork 7
(.force false [1, 5, 15, 7]
(.force true [2, 4, 6, 28]
(.fork 8
(.force false [1, 5, 7, 8]
(.force false [1, 15, 7, 8]
(.force true [2, 3, 4, 21]
(.force true [2, 4, 6, 31]
(.leaf false [1, 5, 7, 30])))))
(.force true [2, 3, 4, 8]
(.leaf false [1, 15, 7, 17])))))
(.force true [2, 3, 4, 7]
(.force true [2, 3, 6, 7]
(.force false [1, 5, 15, 16]
(.force false [1, 15, 16, 18]
(.leaf true [3, 4, 6, 37]))))))))
(.force true [2, 3, 4, 5]
(.fork 6
(.fork 7
(.force false [1, 14, 6, 7]
(.force true [2, 3, 5, 28]
(.fork 8
(.force false [1, 6, 7, 8]
(.force false [14, 6, 7, 8]
(.force true [2, 3, 4, 22]
(.force true [2, 3, 5, 35]
(.leaf false [1, 6, 7, 31])))))
(.force true [2, 3, 4, 8]
(.leaf false [1, 14, 6, 17])))))
(.force true [2, 3, 4, 7]
(.force true [2, 3, 5, 7]
(.force false [1, 14, 6, 16]
(.force false [1, 14, 16, 17]
(.leaf true [2, 4, 5, 37]))))))
(.force true [2, 3, 4, 6]
(.force true [2, 3, 5, 6]
(.force true [2, 4, 5, 6]
(.force true [3, 4, 5, 6]
(.force false [1, 14, 15, 16]
(.force false [1, 15, 16, 17]
(.force false [1, 15, 16, 18]
(.force false [1, 15, 17, 18]
(.force false [1, 16, 17, 18]
(.fork 10
(.force false [1, 14, 15, 10]
(.leaf true [2, 3, 4, 40]))
(.fork 11
(.force false [1, 14, 15, 11]
(.leaf true [2, 3, 4, 41]))
(.fork 12
(.force false [1, 14, 15, 12]
(.leaf true [2, 3, 4, 42]))
(.fork 13
(.force false [1, 14, 15, 13]
(.leaf true [2, 3, 4, 43]))
(.leaf true [10, 11, 12, 13]))))))))))))))))))))

theorem case44 : Forces false 4 4 (N 4 4) :=
  certified witness (by decide +kernel)
#print axioms case44
end Schur
