import SplitData3
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
noncomputable section
namespace Nine.Split
def t1 : Tree :=
 (.fork x0 [(x2, x1, x1), (x3, x1, x2), (x4, x1, x3), (x5, x1, x4), (x11, x5, x6), (x37, x2, x35), (x38, x3, x35), (x48, x6, x35), (x55, x1, x54), (x58, x6, x48), (x59, x25, x35), (x60, x30, x35), (x61, x35, x35)]
 (.fork x30 [(x11, x5, x45), (x25, x6, x48), (x38, x33, x35), (x51, x35, x48), (x54, x35, x51), (x55, x35, x52), (x58, x45, x48), (x59, x48, x48), (x60, x48, x51), (x61, x35, x60), (x62, x35, x61), (x63, x35, x62)]
 (.fork x1 [(x11, x5, x7), (x37, x3, x35), (x38, x4, x35), (x48, x7, x35), (x51, x12, x35), (x55, x2, x54), (x58, x7, x48), (x59, x26, x35), (x60, x31, x35), (x61, x35, x36), (x62, x35, x40)]
 (.fork x2 [(x3, x1, x4), (x4, x1, x5), (x11, x5, x8), (x37, x4, x35), (x38, x5, x35), (x48, x8, x35), (x55, x3, x54), (x58, x8, x48), (x59, x27, x35), (x60, x30, x37), (x61, x35, x37)]
 (.fork x6 [(x37, x8, x35), (x38, x3, x48), (x51, x25, x35), (x54, x30, x35), (x55, x31, x35), (x59, x25, x48), (x60, x30, x48), (x61, x35, x48), (x62, x35, x51), (x63, x35, x54)]
 (.fork x25 [(x37, x27, x35), (x38, x14, x48), (x51, x30, x48), (x54, x35, x48), (x55, x36, x48), (x59, x45, x48), (x60, x48, x48), (x61, x48, x51), (x62, x35, x60), (x63, x35, x61)]
 (.fork x3 [(x4, x2, x5), (x11, x5, x9), (x37, x5, x35), (x38, x5, x36), (x55, x4, x54), (x58, x9, x48), (x59, x14, x48), (x60, x33, x35), (x61, x35, x38)]
 (.fork x11 [(x4, x5, x10), (x35, x5, x48), (x48, x5, x58), (x51, x5, x59), (x54, x5, x60), (x62, x16, x61), (x63, x16, x62)]
 (.fork x58 [(x35, x48, x48), (x51, x48, x59), (x54, x48, x60), (x60, x59, x59), (x61, x59, x60), (x62, x59, x61), (x63, x60, x61)]
 (.fork x51 [(x54, x35, x61), (x59, x48, x60), (x60, x48, x61), (x62, x54, x61), (x63, x54, x62)]
 (.fork x59 [(x35, x48, x51), (x54, x48, x61), (x62, x60, x61), (x63, x61, x61)]
 (.fork x4 [(x37, x5, x36), (x38, x5, x37), (x55, x5, x54)]
 (.fork x48 [(x54, x35, x60), (x62, x51, x61), (x63, x54, x61)]
 (.fork x60 [(x54, x51, x61), (x62, x61, x61), (x63, x61, x62)]
 (.fork x37 [(x38, x5, x61), (x55, x38, x54)]
 (.fork x38 [(x55, x15, x62)]
 (.leaf c112 [(x54, x35, x62), (x55, x37, x62), (x62, x61, x63)])
 (.leaf c108 [(x38, x16, x55), (x54, x35, x62), (x62, x61, x63)]))
 (.leaf c105 [(x37, x4, x61), (x54, x35, x62), (x62, x61, x63)]))
 (.fork x37 [(x38, x5, x61), (x55, x38, x54)]
 (.fork x38 [(x55, x15, x62)]
 (.leaf c111 [(x55, x37, x62), (x60, x59, x61)])
 (.leaf c107 [(x38, x16, x55), (x60, x59, x61)]))
 (.leaf c104 [(x37, x4, x61), (x60, x59, x61)])))
 (.fork x37 [(x38, x5, x61), (x55, x38, x54)]
 (.fork x38 [(x55, x15, x62)]
 (.leaf c111 [(x55, x37, x62), (x60, x59, x61)])
 (.leaf c107 [(x38, x16, x55), (x60, x59, x61)]))
 (.leaf c104 [(x37, x4, x61), (x60, x59, x61)])))
 (.fork x48 [(x54, x35, x60), (x62, x51, x61), (x63, x54, x61)]
 (.fork x60 [(x54, x51, x61), (x62, x61, x61), (x63, x61, x62)]
 (.leaf c34 [(x4, x3, x5), (x54, x35, x62), (x62, x61, x63)])
 (.leaf c33 [(x4, x3, x5), (x60, x59, x61)]))
 (.leaf c33 [(x4, x3, x5), (x60, x59, x61)])))
 (.fork x4 [(x37, x5, x36), (x38, x5, x37), (x55, x5, x54)]
 (.fork x37 [(x38, x5, x61), (x55, x38, x54)]
 (.fork x38 [(x55, x15, x62)]
 (.leaf c120 [(x55, x37, x62), (x60, x59, x61)])
 (.leaf c116 [(x38, x16, x55), (x60, x59, x61)]))
 (.leaf c114 [(x37, x4, x61), (x60, x59, x61)]))
 (.leaf c36 [(x4, x3, x5), (x60, x59, x61)])))
 (.fork x4 [(x37, x5, x36), (x38, x5, x37), (x55, x5, x54)]
 (.fork x37 [(x38, x5, x61), (x55, x38, x54)]
 (.fork x38 [(x55, x15, x62)]
 (.leaf c109 [(x51, x35, x60), (x55, x37, x62)])
 (.leaf c106 [(x38, x16, x55), (x51, x35, x60)]))
 (.leaf c103 [(x37, x4, x61), (x51, x35, x60)]))
 (.leaf c32 [(x4, x3, x5), (x51, x35, x60)])))
 (.fork x4 [(x37, x5, x36), (x38, x5, x37), (x55, x5, x54)]
 (.fork x37 [(x38, x5, x61), (x55, x38, x54)]
 (.fork x38 [(x55, x15, x62)]
 (.leaf c119 [(x55, x37, x62)])
 (.leaf c115 [(x38, x16, x55)]))
 (.leaf c113 [(x37, x4, x61)]))
 (.leaf c35 [(x4, x3, x5)])))
 (.fork x37 [(x38, x5, x61), (x55, x38, x54)]
 (.fork x58 [(x60, x59, x59), (x61, x59, x60)]
 (.fork x38 [(x55, x15, x62)]
 (.leaf c75 [(x55, x37, x62), (x60, x59, x61)])
 (.leaf c71 [(x38, x16, x55), (x60, x59, x61)]))
 (.fork x38 [(x55, x15, x62)]
 (.leaf c74 [(x55, x37, x62)])
 (.leaf c70 [(x38, x16, x55)])))
 (.fork x58 [(x60, x59, x59), (x61, x59, x60)]
 (.leaf c69 [(x37, x4, x61), (x60, x59, x61)])
 (.leaf c68 [(x37, x4, x61)]))))
 (.fork x48 [(x54, x35, x60), (x62, x51, x61), (x63, x54, x61)]
 (.fork x51 [(x54, x35, x61), (x62, x54, x61), (x63, x54, x62)]
 (.leaf c27 [(x3, x1, x5), (x54, x35, x62), (x62, x61, x63)])
 (.leaf c26 [(x3, x1, x5), (x51, x35, x60)]))
 (.leaf c26 [(x3, x1, x5), (x51, x35, x60)])))
 (.fork x11 [(x3, x5, x9), (x4, x5, x10), (x35, x5, x48), (x48, x5, x58)]
 (.fork x3 [(x4, x2, x5), (x58, x9, x48)]
 (.fork x35 [(x58, x48, x48)]
 (.leaf c29 [(x4, x3, x5), (x25, x6, x45)])
 (.leaf c28 [(x4, x3, x5), (x25, x6, x45)]))
 (.leaf c24 [(x3, x1, x5), (x25, x6, x45)]))
 (.leaf c37 [(x7, x6, x8), (x25, x6, x45)])))
 (.fork x11 [(x3, x5, x9), (x4, x5, x10), (x35, x5, x48), (x48, x5, x58)]
 (.fork x3 [(x4, x2, x5), (x58, x9, x48)]
 (.fork x35 [(x58, x48, x48)]
 (.leaf c29 [(x4, x3, x5), (x25, x6, x45)])
 (.leaf c28 [(x4, x3, x5), (x25, x6, x45)]))
 (.leaf c24 [(x3, x1, x5), (x25, x6, x45)]))
 (.leaf c37 [(x7, x6, x8), (x25, x6, x45)])))
 (.fork x51 [(x6, x25, x35), (x25, x30, x48), (x54, x35, x61), (x62, x54, x61), (x63, x54, x62)]
 (.fork x6 [(x54, x30, x35), (x62, x35, x51), (x63, x35, x54)]
 (.fork x25 [(x54, x35, x48), (x62, x35, x60), (x63, x35, x61)]
 (.leaf c23 [(x2, x1, x3), (x54, x35, x62), (x62, x61, x63)])
 (.leaf c7 [(x2, x1, x3), (x25, x6, x45)]))
 (.leaf c7 [(x2, x1, x3), (x25, x6, x45)]))
 (.leaf c22 [(x2, x1, x3), (x51, x35, x60)])))
 (.fork x2 [(x3, x1, x4), (x4, x1, x5)]
 (.fork x6 [(x54, x30, x35), (x63, x35, x54)]
 (.fork x25 [(x54, x35, x48), (x63, x35, x61)]
 (.fork x3 [(x4, x2, x5)]
 (.leaf c21 [(x4, x3, x5), (x40, x2, x63), (x54, x35, x62)])
 (.leaf c16 [(x3, x1, x5), (x40, x2, x63), (x54, x35, x62)]))
 (.fork x3 [(x4, x2, x5)]
 (.leaf c17 [(x4, x3, x5), (x25, x6, x45)])
 (.leaf c12 [(x3, x1, x5), (x25, x6, x45)])))
 (.fork x3 [(x4, x2, x5)]
 (.leaf c17 [(x4, x3, x5), (x25, x6, x45)])
 (.leaf c12 [(x3, x1, x5), (x25, x6, x45)])))
 (.fork x6 [(x54, x30, x35), (x63, x35, x54)]
 (.fork x25 [(x54, x35, x48), (x63, x35, x61)]
 (.leaf c11 [(x2, x1, x3), (x40, x2, x63), (x54, x35, x62)])
 (.leaf c7 [(x2, x1, x3), (x25, x6, x45)]))
 (.leaf c7 [(x2, x1, x3), (x25, x6, x45)]))))
 (.fork x37 [(x1, x3, x35), (x2, x4, x35), (x3, x5, x35), (x4, x5, x36), (x6, x8, x35)]
 (.fork x2 [(x3, x1, x4), (x4, x1, x5), (x48, x8, x35)]
 (.fork x1 [(x48, x7, x35)]
 (.fork x3 [(x4, x2, x5)]
 (.leaf c30 [(x4, x3, x5), (x30, x25, x35)])
 (.leaf c25 [(x3, x1, x5), (x30, x25, x35)]))
 (.fork x3 [(x4, x2, x5)]
 (.leaf c18 [(x4, x3, x5), (x30, x25, x35)])
 (.leaf c13 [(x3, x1, x5), (x30, x25, x35)])))
 (.leaf c8 [(x2, x1, x3), (x30, x25, x35)]))
 (.leaf c95 [(x30, x25, x35), (x37, x4, x61)])))
 (.fork x51 [(x1, x12, x35), (x6, x25, x35), (x25, x30, x48), (x30, x35, x48), (x54, x35, x61), (x62, x54, x61), (x63, x54, x62)]
 (.fork x25 [(x30, x6, x48), (x54, x35, x48), (x62, x35, x60), (x63, x35, x61)]
 (.fork x6 [(x54, x30, x35), (x62, x35, x51), (x63, x35, x54)]
 (.fork x30 [(x54, x35, x51), (x62, x35, x61), (x63, x35, x62)]
 (.fork x1 [(x62, x35, x40)]
 (.leaf c6 [(x54, x35, x62), (x62, x61, x63)])
 (.leaf c4 [(x40, x2, x63), (x54, x35, x62)]))
 (.leaf c1 [(x30, x25, x35)]))
 (.leaf c1 [(x30, x25, x35)]))
 (.leaf c0 [(x25, x6, x45)]))
 (.leaf c5 [(x51, x35, x60)])))
theorem l1 : checkedLeaves config t1 :=
  And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (ok112) (ok108)) (ok105)) (And.intro (And.intro (ok111) (ok107)) (ok104))) (And.intro (And.intro (ok111) (ok107)) (ok104))) (And.intro (And.intro (ok34) (ok33)) (ok33))) (And.intro (And.intro (And.intro (ok120) (ok116)) (ok114)) (ok36))) (And.intro (And.intro (And.intro (ok109) (ok106)) (ok103)) (ok32))) (And.intro (And.intro (And.intro (ok119) (ok115)) (ok113)) (ok35))) (And.intro (And.intro (And.intro (ok75) (ok71)) (And.intro (ok74) (ok70))) (And.intro (ok69) (ok68)))) (And.intro (And.intro (ok27) (ok26)) (ok26))) (And.intro (And.intro (And.intro (ok29) (ok28)) (ok24)) (ok37))) (And.intro (And.intro (And.intro (ok29) (ok28)) (ok24)) (ok37))) (And.intro (And.intro (And.intro (ok23) (ok7)) (ok7)) (ok22))) (And.intro (And.intro (And.intro (And.intro (ok21) (ok16)) (And.intro (ok17) (ok12))) (And.intro (ok17) (ok12))) (And.intro (And.intro (ok11) (ok7)) (ok7)))) (And.intro (And.intro (And.intro (And.intro (ok30) (ok25)) (And.intro (ok18) (ok13))) (ok8)) (ok95))) (And.intro (And.intro (And.intro (And.intro (And.intro (ok6) (ok4)) (ok1)) (ok1)) (ok0)) (ok5))
end Nine.Split
