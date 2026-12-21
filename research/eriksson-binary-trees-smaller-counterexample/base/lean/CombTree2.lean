import CombTree1
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
noncomputable section
namespace Nine.Comb
def t2 : Tree :=
 (.fork x54 [(x0, x18, x32), (x2, x19, x33), (x7, x14, x50), (x8, x15, x50), (x12, x18, x50), (x13, x19, x50), (x14, x20, x50), (x15, x20, x51), (x18, x19, x53), (x19, x20, x53), (x20, x38, x39), (x23, x33, x48), (x26, x32, x50), (x27, x33, x50), (x28, x33, x51), (x31, x37, x50), (x33, x38, x51), (x36, x37, x53), (x37, x38, x53), (x38, x42, x51), (x41, x42, x53), (x42, x39, x56), (x43, x39, x57), (x47, x50, x51), (x48, x51, x51), (x50, x51, x53), (x53, x39, x62), (x58, x56, x57), (x61, x51, x62), (x64, x57, x63), (x65, x57, x64)]
 (.fork x23 [(x0, x7, x7), (x2, x8, x8), (x12, x7, x27), (x13, x8, x27), (x14, x8, x28), (x15, x8, x29), (x18, x13, x28), (x19, x14, x28), (x20, x15, x28), (x31, x7, x47), (x33, x8, x48), (x36, x13, x47), (x37, x14, x47), (x38, x15, x47), (x39, x15, x48), (x41, x14, x50), (x42, x15, x50), (x43, x15, x51), (x50, x28, x47), (x51, x28, x48), (x53, x28, x50), (x56, x33, x50), (x57, x33, x51), (x58, x38, x50), (x61, x47, x47), (x62, x47, x50), (x63, x50, x50), (x64, x50, x53), (x65, x53, x53)]
 (.fork x26 [(x2, x7, x13), (x8, x7, x27), (x13, x7, x31), (x14, x13, x27), (x15, x13, x28), (x18, x13, x31), (x19, x13, x32), (x20, x13, x33), (x28, x7, x47), (x33, x13, x47), (x36, x31, x31), (x37, x31, x32), (x38, x13, x50), (x39, x14, x50), (x41, x32, x36), (x42, x18, x50), (x43, x19, x50), (x48, x27, x47), (x50, x31, x47), (x51, x27, x50), (x53, x31, x50), (x56, x36, x50), (x57, x37, x50), (x58, x36, x53), (x61, x31, x60), (x62, x31, x61), (x63, x36, x61), (x64, x36, x62), (x65, x36, x63)]
 (.fork x27 [(x0, x7, x12), (x2, x8, x13), (x12, x7, x31), (x14, x13, x28), (x15, x14, x28), (x18, x13, x32), (x19, x13, x33), (x20, x14, x33), (x28, x8, x47), (x33, x14, x47), (x36, x31, x32), (x37, x13, x50), (x38, x14, x50), (x39, x15, x50), (x41, x18, x50), (x42, x19, x50), (x43, x20, x50), (x48, x28, x47), (x51, x28, x50), (x53, x32, x50), (x56, x37, x50), (x57, x38, x50), (x58, x37, x53), (x62, x32, x61), (x63, x37, x61), (x64, x37, x62), (x65, x37, x63)]
 (.fork x7 [(x14, x8, x13), (x15, x8, x14), (x18, x13, x13), (x19, x13, x14), (x20, x14, x14), (x28, x8, x27), (x33, x13, x28), (x36, x13, x31), (x37, x13, x32), (x38, x13, x33), (x39, x14, x33), (x41, x18, x32), (x42, x18, x33), (x43, x19, x33), (x48, x8, x47), (x50, x13, x47), (x51, x14, x47), (x53, x13, x50), (x56, x18, x50), (x57, x19, x50), (x58, x18, x53), (x61, x31, x47), (x62, x31, x50), (x63, x36, x50), (x64, x36, x53), (x65, x36, x56)]
 (.fork x8 [(x0, x1, x7), (x12, x7, x13), (x18, x13, x14), (x19, x14, x14), (x20, x14, x15), (x31, x13, x27), (x33, x14, x28), (x36, x13, x32), (x37, x13, x33), (x38, x14, x33), (x39, x15, x33), (x41, x18, x33), (x42, x19, x33), (x43, x20, x33), (x50, x14, x47), (x51, x15, x47), (x53, x14, x50), (x56, x19, x50), (x57, x20, x50), (x58, x19, x53), (x61, x27, x50), (x62, x32, x50), (x63, x37, x50), (x64, x37, x53), (x65, x37, x56)]
 (.fork x28 [(x0, x7, x13), (x2, x8, x14), (x12, x13, x27), (x18, x13, x33), (x19, x14, x33), (x20, x15, x33), (x31, x13, x47), (x33, x15, x47), (x36, x13, x50), (x37, x14, x50), (x38, x15, x50), (x39, x15, x51), (x41, x19, x50), (x42, x20, x50), (x43, x20, x51), (x51, x33, x48), (x53, x33, x50), (x56, x38, x50), (x57, x38, x51), (x58, x38, x53), (x61, x47, x50), (x62, x50, x50), (x63, x50, x53), (x64, x53, x53), (x65, x42, x62)]
 (.fork x48 [(x0, x13, x27), (x2, x14, x28), (x12, x13, x47), (x13, x14, x47), (x14, x15, x47), (x18, x14, x50), (x19, x15, x50), (x20, x15, x51), (x31, x27, x50), (x36, x32, x50), (x37, x33, x50), (x38, x33, x51), (x39, x34, x51), (x41, x38, x50), (x42, x38, x51), (x43, x39, x51), (x53, x50, x51), (x56, x51, x53), (x57, x51, x54), (x58, x39, x62), (x62, x51, x61), (x63, x51, x62), (x64, x54, x62), (x65, x54, x63)]
 (.fork x47 [(x0, x7, x31), (x2, x13, x28), (x12, x27, x31), (x18, x13, x50), (x19, x14, x50), (x20, x15, x50), (x33, x28, x50), (x36, x31, x50), (x37, x32, x50), (x38, x33, x50), (x39, x33, x51), (x41, x37, x50), (x42, x38, x50), (x43, x38, x51), (x51, x48, x50), (x53, x50, x50), (x56, x50, x53), (x57, x51, x53), (x58, x53, x53), (x62, x50, x61), (x63, x50, x62), (x64, x53, x62), (x65, x56, x62)]
 (.fork x15 [(x0, x2, x13), (x12, x13, x14), (x13, x14, x14), (x18, x14, x19), (x19, x14, x20), (x31, x13, x33), (x36, x18, x33), (x37, x19, x33), (x38, x20, x33), (x39, x20, x34), (x41, x19, x38), (x42, x20, x38), (x43, x20, x39), (x53, x20, x50), (x56, x20, x53), (x57, x38, x39), (x58, x38, x42), (x61, x33, x50), (x62, x38, x50), (x63, x38, x53), (x64, x42, x53), (x65, x42, x56)]
 (.fork x2 [(x12, x1, x13), (x31, x13, x13), (x33, x14, x14), (x36, x13, x18), (x37, x14, x18), (x38, x14, x19), (x39, x14, x20), (x41, x18, x19), (x42, x18, x20), (x43, x19, x20), (x50, x13, x33), (x51, x14, x33), (x53, x18, x33), (x56, x18, x38), (x57, x19, x38), (x58, x18, x42), (x61, x13, x50), (x62, x18, x50), (x63, x18, x53), (x64, x36, x42), (x65, x18, x58)]
 t1
 (.fork x0 [(x14, x1, x13), (x19, x1, x18), (x20, x2, x18)]
 (.fork x13 [(x19, x14, x18), (x20, x14, x19)]
 (.leaf c20 [(x19, x18, x20)])
 (.leaf c18 []))
 (.leaf c1 [(x1, x0, x2)])))
 (.fork x2 [(x33, x14, x14), (x50, x13, x33), (x51, x14, x33)]
 (.fork x14 [(x51, x15, x50)]
 (.leaf c67 [(x33, x15, x50)])
 (.leaf c62 [(x33, x15, x50)]))
 (.leaf c19 [])))
 (.fork x15 [(x13, x14, x14), (x31, x13, x33), (x61, x33, x50)]
 (.fork x14 [(x31, x13, x32), (x61, x32, x50)]
 (.fork x13 [(x61, x31, x50)]
 (.leaf c109 [(x27, x7, x47)])
 (.leaf c61 [(x27, x7, x47)]))
 (.leaf c59 [(x28, x8, x48)]))
 (.leaf c63 [(x28, x8, x48)])))
 (.fork x33 [(x47, x28, x50), (x61, x50, x50)]
 (.fork x15 [(x61, x33, x50)]
 (.fork x47 [(x51, x48, x50)]
 (.leaf c148 [])
 (.leaf c146 []))
 (.fork x47 [(x51, x48, x50)]
 (.leaf c71 [(x33, x15, x50)])
 (.leaf c69 [(x28, x8, x48)])))
 (.leaf c71 [(x33, x15, x50)])))
 (.fork x13 [(x15, x14, x14), (x48, x14, x47)]
 (.fork x14 [(x48, x15, x47)]
 (.leaf c69 [(x28, x8, x48)])
 (.leaf c63 [(x28, x8, x48)]))
 (.leaf c59 [(x28, x8, x48)])))
 (.fork x2 [(x28, x8, x14), (x47, x13, x28), (x48, x14, x28)]
 (.fork x13 [(x15, x14, x14), (x48, x14, x47)]
 (.fork x14 [(x48, x15, x47)]
 (.leaf c46 [(x28, x8, x48)])
 (.leaf c44 [(x28, x8, x48)]))
 (.leaf c43 [(x28, x8, x48)]))
 (.fork x13 [(x15, x14, x14)]
 (.leaf c17 [])
 (.leaf c16 []))))
 (.fork x2 [(x12, x1, x13), (x31, x13, x13), (x47, x13, x28)]
 (.fork x8 [(x0, x1, x7), (x12, x7, x13), (x31, x13, x27)]
 (.fork x47 [(x0, x7, x31), (x12, x27, x31)]
 (.leaf c4 [(x12, x0, x31)])
 (.leaf c38 [(x27, x7, x47)]))
 (.leaf c36 [(x27, x7, x47)]))
 (.fork x0 [(x8, x1, x7)]
 (.leaf c15 [])
 (.leaf c0 [(x1, x0, x2)]))))
 (.fork x8 [(x31, x13, x27), (x50, x14, x47), (x61, x27, x50)]
 (.fork x7 [(x50, x13, x47), (x61, x31, x47)]
 (.fork x13 [(x61, x31, x50)]
 (.leaf c109 [(x27, x7, x47)])
 (.leaf c61 [(x27, x7, x47)]))
 (.leaf c38 [(x27, x7, x47)]))
 (.leaf c36 [(x27, x7, x47)])))
 (.fork x0 [(x27, x7, x12), (x47, x7, x31)]
 (.fork x12 [(x27, x7, x31), (x47, x27, x31)]
 (.leaf c40 [(x27, x7, x47)])
 (.leaf c5 [(x12, x0, x31)]))
 (.leaf c5 [(x12, x0, x31)])))
 (.fork x26 [(x8, x7, x27), (x28, x7, x47), (x48, x27, x47)]
 (.fork x7 [(x28, x8, x27), (x48, x8, x47)]
 (.fork x27 [(x28, x8, x47), (x48, x28, x47)]
 (.leaf c48 [(x28, x8, x48)])
 (.leaf c37 [(x27, x7, x47)]))
 (.leaf c37 [(x27, x7, x47)]))
 (.leaf c39 [(x27, x7, x47)])))
 (.fork x51 [(x56, x39, x62), (x57, x54, x54), (x63, x54, x62)]
 (.fork x39 [(x63, x54, x56)]
 (.fork x57 [(x62, x54, x63)]
 (.leaf c152 [])
 (.leaf c151 []))
 (.fork x57 [(x62, x54, x63)]
 (.leaf c140 [])
 (.leaf c139 [])))
 (.leaf c138 [])))
theorem l2 : checkedLeaves config t2 :=
  And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (l1) (And.intro (And.intro (ok20) (ok18)) (ok1))) (And.intro (And.intro (ok67) (ok62)) (ok19))) (And.intro (And.intro (And.intro (ok109) (ok61)) (ok59)) (ok63))) (And.intro (And.intro (And.intro (ok148) (ok146)) (And.intro (ok71) (ok69))) (ok71))) (And.intro (And.intro (ok69) (ok63)) (ok59))) (And.intro (And.intro (And.intro (ok46) (ok44)) (ok43)) (And.intro (ok17) (ok16)))) (And.intro (And.intro (And.intro (ok4) (ok38)) (ok36)) (And.intro (ok15) (ok0)))) (And.intro (And.intro (And.intro (ok109) (ok61)) (ok38)) (ok36))) (And.intro (And.intro (ok40) (ok5)) (ok5))) (And.intro (And.intro (And.intro (ok48) (ok37)) (ok37)) (ok39))) (And.intro (And.intro (And.intro (ok152) (ok151)) (And.intro (ok140) (ok139))) (ok138))
end Nine.Comb
