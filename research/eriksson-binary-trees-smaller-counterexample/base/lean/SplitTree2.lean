import SplitTree1
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
noncomputable section
namespace Nine.Split
def t2 : Tree :=
 (.fork x17 [(x6, x1, x30), (x7, x2, x30), (x8, x3, x30), (x9, x4, x30), (x11, x5, x31), (x15, x5, x35), (x16, x5, x36), (x22, x9, x30), (x25, x7, x35), (x30, x12, x35), (x35, x1, x54), (x37, x3, x54), (x38, x4, x54), (x45, x26, x35), (x48, x31, x35), (x50, x33, x35), (x51, x35, x36), (x54, x35, x40), (x55, x2, x62), (x58, x31, x48), (x59, x36, x48), (x60, x35, x52), (x61, x35, x55), (x62, x40, x54)]
 (.fork x22 [(x0, x6, x8), (x1, x6, x9), (x2, x6, x10), (x3, x6, x11), (x4, x7, x11), (x5, x8, x11), (x15, x11, x26), (x16, x11, x27), (x30, x8, x45), (x35, x8, x48), (x37, x4, x58), (x38, x5, x58), (x40, x14, x48), (x48, x8, x58), (x50, x10, x58), (x51, x27, x48), (x54, x32, x48), (x55, x33, x48), (x59, x27, x58), (x60, x32, x58), (x61, x37, x58), (x62, x37, x59), (x63, x37, x60)]
 (.fork x9 [(x0, x3, x6), (x1, x4, x6), (x2, x5, x6), (x3, x5, x7), (x4, x5, x8), (x7, x6, x10), (x8, x6, x11), (x15, x5, x27), (x16, x5, x28), (x35, x3, x48), (x37, x5, x48), (x38, x5, x49), (x40, x4, x51), (x50, x5, x58), (x51, x14, x48), (x54, x33, x35), (x55, x4, x60), (x59, x28, x48), (x60, x33, x48), (x61, x38, x48), (x62, x38, x51), (x63, x38, x54)]
 (.fork x45 [(x0, x6, x30), (x1, x7, x30), (x2, x8, x30), (x3, x9, x30), (x15, x4, x58), (x16, x5, x58), (x25, x6, x58), (x30, x25, x48), (x35, x30, x48), (x37, x32, x48), (x38, x33, x48), (x40, x36, x48), (x50, x32, x58), (x51, x48, x48), (x54, x48, x51), (x55, x48, x52), (x59, x48, x58), (x60, x48, x59), (x61, x48, x60), (x62, x48, x61), (x63, x51, x61)]
 (.fork x7 [(x0, x1, x6), (x1, x2, x6), (x2, x3, x6), (x3, x4, x6), (x4, x5, x6), (x8, x6, x9), (x15, x5, x25), (x16, x5, x26), (x37, x3, x48), (x38, x4, x48), (x40, x2, x51), (x50, x9, x48), (x51, x26, x35), (x54, x31, x35), (x55, x30, x37), (x59, x26, x48), (x60, x31, x48), (x61, x36, x48), (x62, x35, x52), (x63, x35, x55)]
 (.fork x8 [(x0, x2, x6), (x1, x3, x6), (x2, x4, x6), (x3, x5, x6), (x4, x5, x7), (x15, x5, x26), (x16, x5, x27), (x37, x4, x48), (x38, x5, x48), (x40, x3, x51), (x50, x4, x58), (x51, x27, x35), (x54, x30, x37), (x55, x33, x35), (x59, x27, x48), (x60, x32, x48), (x61, x37, x48), (x62, x37, x51), (x63, x37, x54)]
 (.fork x50 [(x0, x8, x35), (x1, x3, x48), (x2, x4, x48), (x3, x5, x48), (x4, x5, x49), (x5, x11, x37), (x6, x8, x48), (x15, x11, x52), (x25, x27, x48), (x30, x32, x48), (x35, x37, x48), (x37, x15, x60), (x38, x11, x61), (x40, x38, x51), (x48, x37, x58), (x51, x37, x59), (x54, x37, x60), (x55, x38, x60)]
 (.fork x15 [(x0, x3, x12), (x1, x4, x12), (x2, x5, x12), (x3, x5, x13), (x4, x5, x14), (x6, x4, x25), (x25, x4, x45), (x30, x4, x48), (x35, x4, x51), (x37, x5, x52), (x38, x16, x37), (x40, x5, x54), (x48, x4, x59), (x51, x4, x60), (x54, x4, x61), (x55, x5, x61)]
 (.fork x16 [(x0, x4, x12), (x1, x5, x12), (x2, x5, x13), (x3, x5, x14), (x4, x5, x15), (x6, x5, x25), (x25, x5, x45), (x30, x5, x48), (x35, x5, x51), (x40, x5, x55), (x48, x5, x59), (x51, x5, x60), (x54, x5, x61), (x58, x11, x59), (x59, x11, x60), (x60, x11, x61)]
 (.fork x40 [(x6, x12, x35), (x11, x5, x52), (x25, x31, x35), (x30, x35, x36), (x37, x3, x62), (x38, x4, x62), (x48, x35, x52), (x51, x35, x55), (x55, x13, x63), (x58, x48, x52), (x59, x48, x55), (x60, x51, x55), (x61, x54, x55), (x62, x36, x63)]
 t1
 (.fork x0 [(x2, x1, x1), (x3, x1, x2), (x4, x1, x3), (x5, x1, x4)]
 (.fork x2 [(x3, x1, x4), (x4, x1, x5)]
 (.fork x3 [(x4, x2, x5)]
 (.leaf c21 [(x4, x3, x5), (x40, x2, x63), (x54, x35, x62)])
 (.leaf c16 [(x3, x1, x5), (x40, x2, x63), (x54, x35, x62)]))
 (.leaf c11 [(x2, x1, x3), (x40, x2, x63), (x54, x35, x62)]))
 (.leaf c4 [(x40, x2, x63), (x54, x35, x62)])))
 (.fork x11 [(x62, x16, x61), (x63, x16, x62)]
 (.fork x37 [(x38, x5, x61), (x55, x38, x54)]
 (.fork x38 [(x55, x15, x62)]
 (.leaf c85 [(x55, x37, x62), (x62, x61, x63)])
 (.leaf c83 [(x38, x16, x55), (x62, x61, x63)]))
 (.leaf c82 [(x37, x4, x61), (x62, x61, x63)]))
 (.fork x37 [(x38, x5, x61), (x55, x38, x54)]
 (.fork x38 [(x55, x15, x62)]
 (.leaf c61 [(x55, x37, x62)])
 (.leaf c60 [(x38, x16, x55)]))
 (.leaf c59 [(x37, x4, x61)]))))
 (.fork x58 [(x16, x11, x59), (x60, x59, x59), (x61, x59, x60), (x62, x59, x61), (x63, x60, x61)]
 (.fork x59 [(x16, x11, x60), (x62, x60, x61), (x63, x61, x61)]
 (.fork x60 [(x16, x11, x61), (x62, x61, x61), (x63, x61, x62)]
 (.fork x11 [(x62, x16, x61), (x63, x16, x62)]
 (.leaf c79 [(x15, x5, x33), (x62, x61, x63)])
 (.leaf c56 [(x15, x5, x33)]))
 (.leaf c58 [(x15, x5, x33), (x60, x59, x61)]))
 (.leaf c58 [(x15, x5, x33), (x60, x59, x61)]))
 (.leaf c57 [(x15, x5, x33)])))
 (.fork x58 [(x16, x11, x59), (x60, x59, x59), (x61, x59, x60), (x62, x59, x61), (x63, x60, x61)]
 (.fork x59 [(x16, x11, x60), (x62, x60, x61), (x63, x61, x61)]
 (.fork x60 [(x16, x11, x61), (x62, x61, x61), (x63, x61, x62)]
 (.fork x11 [(x62, x16, x61), (x63, x16, x62)]
 (.leaf c143 [(x50, x29, x60), (x62, x61, x63)])
 (.leaf c131 [(x50, x29, x60)]))
 (.leaf c139 [(x50, x29, x60), (x60, x59, x61)]))
 (.leaf c139 [(x50, x29, x60), (x60, x59, x61)]))
 (.leaf c138 [(x50, x29, x60)])))
 (.fork x11 [(x30, x5, x45), (x35, x5, x48), (x48, x5, x58)]
 (.fork x30 [(x25, x6, x48), (x58, x45, x48)]
 (.fork x35 [(x58, x48, x48)]
 (.leaf c46 [(x8, x6, x10), (x25, x6, x45)])
 (.leaf c45 [(x8, x6, x10), (x25, x6, x45)]))
 (.leaf c47 [(x8, x6, x10), (x30, x25, x35)]))
 (.leaf c43 [(x8, x6, x10), (x25, x6, x45)])))
 (.fork x11 [(x30, x5, x45), (x35, x5, x48), (x48, x5, x58)]
 (.fork x30 [(x25, x6, x48), (x58, x45, x48)]
 (.fork x35 [(x58, x48, x48)]
 (.leaf c40 [(x7, x6, x8), (x25, x6, x45)])
 (.leaf c39 [(x7, x6, x8), (x25, x6, x45)]))
 (.leaf c41 [(x7, x6, x8), (x30, x25, x35)]))
 (.leaf c37 [(x7, x6, x8), (x25, x6, x45)])))
 (.fork x4 [(x7, x5, x6), (x8, x5, x7), (x11, x5, x10)]
 (.fork x7 [(x8, x6, x9)]
 (.fork x11 [(x48, x5, x58)]
 (.leaf c48 [(x8, x6, x10), (x45, x25, x58)])
 (.leaf c44 [(x8, x6, x10), (x45, x25, x58)]))
 (.fork x11 [(x48, x5, x58)]
 (.leaf c42 [(x7, x6, x8), (x45, x25, x58)])
 (.leaf c38 [(x7, x6, x8), (x45, x25, x58)])))
 (.leaf c31 [(x4, x3, x5), (x45, x25, x58)])))
 (.fork x30 [(x11, x5, x45), (x25, x6, x48), (x45, x25, x48), (x58, x45, x48)]
 (.fork x11 [(x48, x5, x58)]
 (.fork x25 [(x45, x6, x58)]
 (.leaf c53 [(x9, x7, x11), (x45, x25, x58)])
 (.leaf c51 [(x9, x7, x11), (x25, x6, x45)]))
 (.fork x25 [(x45, x6, x58)]
 (.leaf c50 [(x9, x7, x11), (x45, x25, x58)])
 (.leaf c49 [(x9, x7, x11), (x25, x6, x45)])))
 (.leaf c52 [(x9, x7, x11), (x30, x25, x35)])))
 (.fork x7 [(x8, x6, x9), (x9, x6, x10)]
 (.fork x8 [(x9, x6, x11)]
 (.fork x25 [(x45, x6, x58)]
 (.leaf c126 [(x9, x7, x11), (x45, x25, x58)])
 (.leaf c125 [(x9, x7, x11), (x25, x6, x45)]))
 (.fork x25 [(x45, x6, x58)]
 (.leaf c124 [(x8, x6, x10), (x45, x25, x58)])
 (.leaf c123 [(x8, x6, x10), (x25, x6, x45)])))
 (.fork x25 [(x45, x6, x58)]
 (.leaf c122 [(x7, x6, x8), (x45, x25, x58)])
 (.leaf c121 [(x7, x6, x8), (x25, x6, x45)]))))
 (.fork x0 [(x2, x1, x1), (x3, x1, x2), (x4, x1, x3), (x5, x1, x4)]
 (.fork x2 [(x3, x1, x4), (x4, x1, x5)]
 (.fork x3 [(x4, x2, x5)]
 (.leaf c20 [(x4, x3, x5), (x17, x1, x40), (x40, x2, x63)])
 (.leaf c15 [(x3, x1, x5), (x17, x1, x40), (x40, x2, x63)]))
 (.leaf c10 [(x2, x1, x3), (x17, x1, x40), (x40, x2, x63)]))
 (.leaf c3 [(x17, x1, x40), (x40, x2, x63)])))
theorem l2 : checkedLeaves config t2 :=
  And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (l1) (And.intro (And.intro (And.intro (ok21) (ok16)) (ok11)) (ok4))) (And.intro (And.intro (And.intro (ok85) (ok83)) (ok82)) (And.intro (And.intro (ok61) (ok60)) (ok59)))) (And.intro (And.intro (And.intro (And.intro (ok79) (ok56)) (ok58)) (ok58)) (ok57))) (And.intro (And.intro (And.intro (And.intro (ok143) (ok131)) (ok139)) (ok139)) (ok138))) (And.intro (And.intro (And.intro (ok46) (ok45)) (ok47)) (ok43))) (And.intro (And.intro (And.intro (ok40) (ok39)) (ok41)) (ok37))) (And.intro (And.intro (And.intro (ok48) (ok44)) (And.intro (ok42) (ok38))) (ok31))) (And.intro (And.intro (And.intro (ok53) (ok51)) (And.intro (ok50) (ok49))) (ok52))) (And.intro (And.intro (And.intro (ok126) (ok125)) (And.intro (ok124) (ok123))) (And.intro (ok122) (ok121)))) (And.intro (And.intro (And.intro (ok20) (ok15)) (ok10)) (ok3))
end Nine.Split
