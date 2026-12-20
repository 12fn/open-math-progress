import CombData3
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
noncomputable section
namespace Nine.Comb
def t1 : Tree :=
 (.fork x14 [(x0, x1, x13), (x12, x13, x13), (x31, x13, x32), (x36, x18, x32), (x37, x18, x33), (x38, x19, x33), (x39, x20, x33), (x41, x18, x38), (x42, x19, x38), (x43, x20, x38), (x51, x15, x50), (x53, x19, x50), (x56, x19, x53), (x57, x20, x53), (x58, x37, x42), (x61, x32, x50), (x62, x37, x50), (x63, x37, x53), (x64, x37, x56), (x65, x41, x56)]
 (.fork x13 [(x19, x14, x18), (x20, x14, x19), (x36, x18, x31), (x37, x18, x32), (x38, x18, x33), (x39, x19, x33), (x41, x18, x37), (x42, x18, x38), (x43, x19, x38), (x51, x14, x50), (x53, x18, x50), (x56, x18, x53), (x57, x19, x53), (x58, x36, x42), (x61, x31, x50), (x62, x36, x50), (x63, x36, x53), (x64, x36, x56), (x65, x36, x58)]
 (.fork x33 [(x0, x13, x13), (x12, x13, x32), (x31, x13, x50), (x36, x18, x50), (x37, x19, x50), (x38, x20, x50), (x39, x20, x51), (x41, x19, x53), (x42, x20, x53), (x43, x38, x39), (x53, x38, x50), (x56, x38, x53), (x57, x42, x51), (x58, x42, x53), (x61, x50, x50), (x62, x50, x53), (x63, x53, x53), (x64, x42, x62), (x65, x56, x56)]
 (.fork x12 [(x19, x13, x18), (x20, x14, x18), (x37, x18, x31), (x38, x18, x32), (x39, x18, x33), (x41, x18, x36), (x42, x18, x37), (x43, x18, x38), (x50, x31, x32), (x51, x13, x50), (x53, x32, x36), (x56, x36, x37), (x57, x18, x53), (x58, x36, x41), (x61, x31, x49), (x62, x36, x49), (x63, x36, x52)]
 (.fork x31 [(x19, x18, x32), (x20, x18, x33), (x37, x32, x36), (x38, x18, x50), (x39, x19, x50), (x41, x36, x37), (x42, x18, x53), (x43, x19, x53), (x51, x32, x50), (x53, x36, x50), (x56, x36, x53), (x57, x37, x53), (x58, x36, x56), (x62, x36, x61), (x63, x36, x62), (x64, x36, x63), (x65, x36, x64)]
 (.fork x61 [(x0, x31, x31), (x18, x36, x50), (x19, x37, x50), (x20, x38, x50), (x38, x50, x53), (x39, x51, x53), (x41, x37, x62), (x42, x53, x53), (x43, x39, x62), (x53, x50, x62), (x56, x53, x62), (x57, x54, x62), (x58, x56, x62), (x63, x62, x62), (x64, x62, x63), (x65, x63, x63)]
 (.fork x0 [(x19, x1, x18), (x20, x2, x18), (x37, x12, x18), (x38, x13, x18), (x39, x14, x18), (x42, x18, x18), (x43, x18, x19), (x50, x13, x31), (x51, x13, x32), (x53, x18, x31), (x56, x18, x36), (x57, x18, x37), (x62, x31, x36), (x63, x36, x36)]
 (.fork x64 [(x18, x36, x58), (x19, x41, x56), (x20, x42, x56), (x37, x41, x63), (x38, x56, x56), (x39, x56, x57), (x41, x37, x65), (x42, x56, x58), (x43, x57, x58), (x50, x56, x62), (x51, x54, x63), (x53, x56, x63), (x58, x56, x65), (x62, x63, x63)]
 (.fork x41 [(x19, x18, x42), (x20, x19, x42), (x37, x36, x42), (x38, x37, x42), (x39, x38, x42), (x43, x42, x42), (x50, x37, x53), (x51, x38, x53), (x53, x37, x56), (x57, x42, x56), (x58, x19, x65), (x62, x37, x63)]
 (.fork x57 [(x18, x37, x42), (x19, x38, x42), (x20, x39, x42), (x36, x37, x56), (x37, x42, x53), (x38, x39, x56), (x42, x43, x56), (x50, x39, x62), (x51, x54, x54), (x53, x54, x56), (x62, x54, x63)]
 (.fork x63 [(x18, x36, x56), (x19, x37, x56), (x20, x42, x53), (x38, x42, x62), (x39, x54, x56), (x42, x56, x56), (x43, x56, x57), (x50, x53, x62), (x51, x54, x62), (x53, x56, x62), (x58, x56, x64)]
 (.fork x43 [(x18, x19, x42), (x19, x20, x42), (x36, x37, x42), (x37, x38, x42), (x38, x39, x42), (x50, x42, x51), (x51, x39, x54), (x53, x39, x56), (x62, x54, x56)]
 (.fork x58 [(x19, x41, x42), (x20, x42, x42), (x37, x41, x56), (x38, x42, x56), (x39, x43, x56), (x50, x42, x62), (x51, x54, x56), (x53, x56, x56), (x62, x56, x63)]
 (.fork x39 [(x18, x19, x38), (x19, x20, x38), (x36, x19, x53), (x37, x20, x53), (x50, x38, x51), (x53, x42, x51), (x65, x57, x58)]
 (.fork x56 [(x18, x36, x42), (x19, x37, x42), (x20, x38, x42), (x38, x42, x53), (x50, x53, x53), (x51, x39, x62), (x53, x42, x62)]
 (.fork x65 [(x20, x42, x58), (x38, x56, x58), (x50, x56, x63), (x51, x57, x63), (x53, x56, x64), (x62, x63, x64)]
 (.fork x19 [(x36, x18, x37), (x37, x18, x38), (x51, x20, x50), (x62, x37, x53)]
 (.fork x20 [(x36, x18, x38), (x37, x19, x38), (x62, x38, x53)]
 (.fork x38 [(x36, x18, x53), (x37, x19, x53), (x62, x53, x53)]
 (.fork x51 [(x18, x19, x50), (x36, x37, x50), (x37, x38, x50)]
 (.fork x18 [(x62, x36, x53)]
 (.fork x42 [(x50, x38, x53)]
 (.leaf c123 [(x37, x18, x53)])
 (.leaf c120 [(x37, x18, x53)]))
 (.fork x42 [(x50, x38, x53)]
 (.leaf c89 [(x37, x18, x53)])
 (.leaf c87 [(x37, x18, x53)])))
 (.fork x42 [(x50, x38, x53)]
 (.leaf c149 [])
 (.leaf c144 [])))
 (.fork x18 [(x51, x19, x50)]
 (.fork x42 [(x50, x38, x53)]
 (.leaf c95 [(x38, x20, x53)])
 (.leaf c94 [(x38, x20, x53)]))
 (.fork x42 [(x50, x38, x53)]
 (.leaf c84 [(x19, x18, x20), (x38, x20, x53)])
 (.leaf c83 [(x19, x18, x20), (x38, x20, x53)]))))
 (.fork x18 [(x51, x19, x50)]
 (.fork x42 [(x50, x38, x53)]
 (.leaf c95 [(x38, x20, x53)])
 (.leaf c94 [(x38, x20, x53)]))
 (.fork x42 [(x50, x38, x53)]
 (.leaf c84 [(x19, x18, x20), (x38, x20, x53)])
 (.leaf c83 [(x19, x18, x20), (x38, x20, x53)]))))
 (.fork x42 [(x50, x38, x53)]
 (.leaf c84 [(x19, x18, x20), (x38, x20, x53)])
 (.leaf c83 [(x19, x18, x20), (x38, x20, x53)])))
 (.fork x19 [(x36, x18, x37), (x37, x18, x38)]
 (.leaf c88 [(x37, x18, x53)])
 (.leaf c85 [(x19, x18, x20)])))
 (.fork x62 [(x65, x63, x64)]
 (.leaf c122 [(x37, x18, x53)])
 (.leaf c121 [(x37, x18, x53)])))
 (.fork x56 [(x20, x38, x42), (x38, x42, x53), (x51, x39, x62)]
 (.fork x62 [(x20, x38, x53), (x38, x53, x53)]
 (.leaf c93 [(x38, x20, x53)])
 (.leaf c135 []))
 (.leaf c136 [])))
 (.fork x18 [(x56, x36, x42)]
 (.leaf c129 [(x58, x42, x65)])
 (.leaf c91 [(x58, x42, x65)])))
 (.fork x20 [(x56, x38, x42), (x58, x42, x42), (x65, x42, x58)]
 (.fork x39 [(x58, x43, x56), (x65, x57, x58)]
 (.leaf c143 [(x58, x42, x65)])
 (.leaf c134 []))
 (.leaf c96 [])))
 (.fork x62 [(x65, x63, x64)]
 (.leaf c126 [(x37, x18, x53)])
 (.leaf c125 [(x37, x18, x53)])))
 (.fork x39 [(x58, x43, x56), (x63, x54, x56), (x65, x57, x58)]
 (.fork x63 [(x43, x56, x57), (x58, x56, x64)]
 (.leaf c145 [(x58, x42, x65)])
 (.leaf c153 [(x64, x63, x65)]))
 (.leaf c137 [])))
 (.fork x18 [(x56, x36, x42), (x63, x36, x56)]
 (.fork x42 [(x63, x56, x56)]
 (.leaf c128 [(x41, x18, x58)])
 (.leaf c127 [(x41, x18, x58)]))
 (.leaf c90 [(x41, x18, x58)])))
 (.fork x36 [(x57, x37, x56)]
 (.leaf c153 [(x64, x63, x65)])
 (.leaf c133 [(x64, x63, x65)])))
 (.fork x64 [(x18, x36, x58), (x41, x37, x65), (x58, x56, x65)]
 (.fork x41 [(x58, x19, x65)]
 (.leaf c11 [(x58, x42, x65)])
 (.leaf c10 [(x41, x18, x58)]))
 (.leaf c9 [(x12, x0, x31), (x64, x63, x65)])))
 (.fork x51 [(x36, x37, x50), (x37, x38, x50)]
 (.leaf c124 [(x37, x18, x53)])
 (.leaf c150 [])))
 (.fork x0 [(x50, x13, x31), (x61, x31, x31)]
 (.fork x18 [(x61, x36, x50)]
 (.leaf c111 [(x32, x13, x50)])
 (.leaf c86 [(x32, x13, x50)]))
 (.leaf c7 [(x12, x0, x31)])))
 (.fork x31 [(x64, x36, x63), (x65, x36, x64)]
 (.fork x18 [(x64, x36, x58)]
 (.leaf c9 [(x12, x0, x31), (x64, x63, x65)])
 (.leaf c8 [(x12, x0, x31)]))
 (.leaf c7 [(x12, x0, x31)])))
 (.fork x51 [(x18, x19, x50), (x19, x20, x50)]
 (.leaf c64 [(x19, x18, x20), (x33, x15, x50)])
 (.leaf c67 [(x33, x15, x50)])))
 (.fork x33 [(x0, x13, x13), (x12, x13, x32), (x31, x13, x50)]
 (.fork x50 [(x0, x13, x31), (x12, x31, x32)]
 (.leaf c6 [(x12, x0, x31)])
 (.leaf c60 [(x32, x13, x50)]))
 (.leaf c58 [(x33, x15, x50)])))
 (.fork x13 [(x19, x14, x18), (x20, x14, x19)]
 (.leaf c64 [(x19, x18, x20), (x33, x15, x50)])
 (.leaf c58 [(x33, x15, x50)])))
theorem l1 : checkedLeaves config t1 :=
  And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (ok123) (ok120)) (And.intro (ok89) (ok87))) (And.intro (ok149) (ok144))) (And.intro (And.intro (ok95) (ok94)) (And.intro (ok84) (ok83)))) (And.intro (And.intro (ok95) (ok94)) (And.intro (ok84) (ok83)))) (And.intro (ok84) (ok83))) (And.intro (ok88) (ok85))) (And.intro (ok122) (ok121))) (And.intro (And.intro (ok93) (ok135)) (ok136))) (And.intro (ok129) (ok91))) (And.intro (And.intro (ok143) (ok134)) (ok96))) (And.intro (ok126) (ok125))) (And.intro (And.intro (ok145) (ok153)) (ok137))) (And.intro (And.intro (ok128) (ok127)) (ok90))) (And.intro (ok153) (ok133))) (And.intro (And.intro (ok11) (ok10)) (ok9))) (And.intro (ok124) (ok150))) (And.intro (And.intro (ok111) (ok86)) (ok7))) (And.intro (And.intro (ok9) (ok8)) (ok7))) (And.intro (ok64) (ok67))) (And.intro (And.intro (ok6) (ok60)) (ok58))) (And.intro (ok64) (ok58))
end Nine.Comb
