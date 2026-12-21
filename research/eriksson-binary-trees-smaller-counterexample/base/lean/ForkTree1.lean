import ForkData2
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
noncomputable section
namespace Nine.Fork
def t1 : Tree :=
 (.fork x21 [(x0, x1, x20), (x6, x2, x32), (x13, x14, x20), (x14, x15, x20), (x23, x16, x28), (x25, x15, x32), (x26, x16, x32), (x30, x20, x31), (x41, x27, x29), (x42, x28, x33), (x43, x32, x32), (x45, x33, x33), (x46, x32, x36), (x47, x32, x37), (x49, x36, x36), (x52, x36, x39), (x58, x32, x51)]
 (.fork x28 [(x0, x7, x15), (x6, x7, x27), (x13, x7, x32), (x14, x8, x32), (x25, x26, x27), (x26, x27, x27), (x30, x26, x32), (x32, x27, x33), (x36, x32, x33), (x39, x32, x37), (x43, x26, x45), (x46, x32, x44), (x47, x32, x45), (x49, x32, x47), (x51, x33, x48), (x52, x36, x47), (x58, x44, x48)]
 (.fork x29 [(x0, x8, x15), (x6, x8, x27), (x13, x8, x32), (x14, x16, x27), (x25, x27, x27), (x26, x27, x28), (x30, x27, x32), (x32, x28, x33), (x36, x33, x33), (x39, x21, x48), (x43, x27, x45), (x46, x32, x45), (x47, x33, x45), (x49, x32, x48), (x51, x34, x48), (x52, x32, x51), (x58, x45, x48)]
 (.fork x8 [(x13, x6, x15), (x14, x7, x15), (x25, x6, x27), (x26, x7, x27), (x30, x6, x32), (x36, x15, x32), (x39, x20, x31), (x42, x23, x27), (x43, x25, x27), (x45, x27, x27), (x46, x25, x32), (x47, x26, x32), (x49, x30, x32), (x51, x32, x32), (x52, x30, x36), (x58, x32, x43)]
 (.fork x23 [(x0, x6, x8), (x13, x6, x27), (x14, x7, x27), (x30, x25, x27), (x32, x27, x27), (x36, x27, x32), (x39, x32, x32), (x42, x27, x41), (x45, x27, x42), (x46, x27, x43), (x47, x26, x45), (x49, x32, x43), (x51, x32, x45), (x52, x32, x46), (x58, x43, x45)]
 (.fork x42 [(x0, x6, x27), (x6, x23, x25), (x13, x25, x27), (x14, x26, x27), (x25, x23, x43), (x30, x27, x43), (x32, x27, x45), (x36, x32, x45), (x39, x32, x48), (x46, x43, x45), (x47, x44, x45), (x49, x43, x48), (x51, x45, x48), (x52, x43, x51)]
 (.fork x45 [(x0, x6, x32), (x6, x25, x27), (x13, x25, x32), (x14, x26, x32), (x25, x27, x43), (x30, x32, x43), (x36, x32, x48), (x39, x32, x51), (x46, x43, x48), (x47, x44, x48), (x49, x43, x51), (x51, x48, x48), (x52, x46, x51)]
 (.fork x26 [(x0, x6, x14), (x13, x14, x25), (x14, x6, x32), (x30, x14, x43), (x36, x31, x32), (x39, x31, x36), (x46, x31, x43), (x47, x32, x43), (x49, x31, x46), (x51, x32, x47), (x52, x35, x46), (x58, x43, x47)]
 (.fork x27 [(x0, x6, x15), (x13, x6, x32), (x14, x7, x32), (x30, x25, x32), (x36, x32, x32), (x39, x32, x36), (x46, x32, x43), (x47, x32, x44), (x49, x32, x46), (x51, x32, x48), (x52, x36, x46), (x58, x43, x48)]
 (.fork x41 [(x0, x6, x23), (x13, x23, x25), (x14, x23, x26), (x30, x23, x43), (x32, x27, x42), (x36, x27, x45), (x39, x32, x45), (x46, x42, x43), (x47, x42, x44), (x49, x43, x45), (x51, x45, x45), (x52, x43, x48)]
 (.fork x6 [(x13, x0, x25), (x30, x0, x43), (x36, x13, x32), (x39, x13, x36), (x43, x25, x25), (x46, x13, x43), (x47, x14, x43), (x49, x30, x30), (x51, x30, x32), (x52, x13, x49), (x58, x30, x43)]
 (.fork x25 [(x13, x0, x43), (x30, x13, x43), (x36, x30, x32), (x39, x30, x36), (x46, x30, x43), (x47, x31, x43), (x49, x30, x46), (x51, x32, x46), (x52, x30, x49), (x58, x43, x46)]
 (.fork x58 [(x0, x30, x30), (x13, x30, x46), (x14, x31, x46), (x30, x46, x46), (x32, x43, x51), (x36, x46, x51), (x39, x49, x51)]
 (.fork x14 [(x46, x30, x31), (x47, x30, x32), (x49, x30, x35), (x51, x31, x36), (x52, x18, x49)]
 (.fork x43 [(x36, x32, x46), (x39, x36, x46), (x49, x46, x46), (x52, x46, x49)]
 (.fork x0 [(x46, x13, x30), (x47, x14, x30), (x51, x13, x36)]
 (.fork x13 [(x46, x30, x30), (x47, x30, x31), (x51, x30, x36)]
 (.fork x32 [(x39, x36, x36), (x49, x36, x46), (x52, x39, x46)]
 (.fork x30 [(x47, x31, x46), (x51, x36, x46)]
 (.fork x36 [(x49, x39, x46), (x52, x39, x49)]
 (.leaf c93 [(x47, x43, x51), (x49, x46, x52)])
 (.leaf c91 [(x47, x43, x51)]))
 (.fork x36 [(x49, x39, x46), (x52, x39, x49)]
 (.leaf c83 [(x35, x30, x39), (x49, x46, x52)])
 (.leaf c82 [(x31, x30, x32)])))
 (.fork x30 [(x47, x31, x46), (x51, x36, x46)]
 (.leaf c85 [(x47, x43, x51)])
 (.leaf c80 [(x31, x30, x32)])))
 (.fork x32 [(x39, x36, x36), (x49, x36, x46), (x52, x39, x46)]
 (.fork x36 [(x49, x39, x46), (x52, x39, x49)]
 (.leaf c12 [(x13, x0, x30), (x49, x46, x52)])
 (.leaf c11 [(x13, x0, x30), (x14, x0, x32)]))
 (.leaf c9 [(x13, x0, x30), (x14, x0, x32)])))
 (.fork x32 [(x39, x36, x36), (x49, x36, x46), (x52, x39, x46)]
 (.fork x36 [(x49, x39, x46), (x52, x39, x49)]
 (.leaf c12 [(x13, x0, x30), (x49, x46, x52)])
 (.leaf c11 [(x13, x0, x30), (x14, x0, x32)]))
 (.leaf c9 [(x13, x0, x30), (x14, x0, x32)])))
 (.fork x0 [(x46, x13, x30), (x47, x14, x30), (x51, x13, x36)]
 (.fork x13 [(x46, x30, x30), (x47, x30, x31), (x51, x30, x36)]
 (.fork x30 [(x47, x31, x46), (x51, x36, x46)]
 (.leaf c87 [(x47, x43, x51)])
 (.leaf c81 [(x31, x30, x32)]))
 (.leaf c10 [(x13, x0, x30), (x14, x0, x32)]))
 (.leaf c10 [(x13, x0, x30), (x14, x0, x32)])))
 (.fork x39 [(x32, x36, x36), (x43, x36, x46)]
 (.fork x36 [(x43, x32, x46)]
 (.leaf c10 [(x13, x0, x30), (x14, x0, x32)])
 (.leaf c9 [(x13, x0, x30), (x14, x0, x32)]))
 (.leaf c11 [(x13, x0, x30), (x14, x0, x32)])))
 (.fork x43 [(x49, x46, x46), (x52, x46, x49)]
 (.leaf c104 [(x47, x43, x51), (x49, x46, x52)])
 (.leaf c102 [(x47, x43, x51)])))
 (.leaf c14 [(x14, x0, x32)]))
 (.leaf c6 [(x14, x0, x32)]))
 (.fork x6 [(x43, x25, x25), (x58, x30, x43)]
 (.fork x25 [(x58, x43, x46)]
 (.leaf c99 [(x42, x41, x45), (x44, x43, x45)])
 (.leaf c70 [(x22, x6, x41)]))
 (.leaf c36 [(x22, x6, x41)])))
 (.fork x6 [(x43, x25, x25)]
 (.fork x32 [(x41, x27, x42)]
 (.leaf c72 [(x23, x8, x41), (x26, x25, x27)])
 (.leaf c73 [(x26, x25, x27)]))
 (.fork x32 [(x41, x27, x42)]
 (.leaf c37 [(x23, x8, x41), (x26, x25, x27)])
 (.leaf c38 [(x26, x25, x27)]))))
 (.fork x6 [(x43, x25, x25)]
 (.fork x32 [(x41, x27, x42)]
 (.leaf c72 [(x23, x8, x41), (x26, x25, x27)])
 (.leaf c73 [(x26, x25, x27)]))
 (.fork x32 [(x41, x27, x42)]
 (.leaf c37 [(x23, x8, x41), (x26, x25, x27)])
 (.leaf c38 [(x26, x25, x27)]))))
 (.fork x58 [(x26, x43, x47), (x27, x43, x48), (x32, x43, x51)]
 (.fork x32 [(x41, x27, x42)]
 (.leaf c75 [(x26, x25, x27), (x42, x41, x45)])
 (.leaf c74 [(x26, x25, x27)]))
 (.leaf c99 [(x42, x41, x45), (x44, x43, x45)])))
 (.fork x58 [(x26, x43, x47), (x27, x43, x48)]
 (.leaf c75 [(x26, x25, x27), (x42, x41, x45)])
 (.leaf c99 [(x42, x41, x45), (x44, x43, x45)])))
 (.fork x6 [(x43, x25, x25)]
 (.leaf c72 [(x23, x8, x41), (x26, x25, x27)])
 (.leaf c37 [(x23, x8, x41), (x26, x25, x27)])))
 (.fork x0 [(x23, x6, x8), (x27, x6, x15), (x41, x6, x23)]
 (.fork x32 [(x23, x27, x27), (x41, x27, x42)]
 (.leaf c34 [(x7, x6, x8), (x23, x8, x41)])
 (.leaf c35 [(x7, x6, x8)]))
 (.leaf c5 [(x7, x6, x8), (x15, x2, x32)])))
 (.fork x8 [(x42, x23, x27), (x45, x27, x27)]
 (.fork x23 [(x42, x27, x41), (x45, x27, x42)]
 (.leaf c77 [(x28, x27, x29), (x42, x41, x45)])
 (.leaf c44 [(x23, x8, x41), (x28, x27, x29)]))
 (.leaf c44 [(x23, x8, x41), (x28, x27, x29)])))
 (.fork x8 [(x42, x23, x27), (x45, x27, x27)]
 (.fork x23 [(x42, x27, x41), (x45, x27, x42)]
 (.leaf c77 [(x28, x27, x29), (x42, x41, x45)])
 (.leaf c44 [(x23, x8, x41), (x28, x27, x29)]))
 (.leaf c44 [(x23, x8, x41), (x28, x27, x29)])))
 (.fork x39 [(x8, x20, x31), (x27, x32, x36), (x28, x32, x37), (x29, x21, x48), (x32, x36, x36)]
 (.fork x36 [(x8, x15, x32), (x27, x32, x32), (x28, x32, x33), (x29, x33, x33)]
 (.fork x51 [(x8, x32, x32), (x27, x32, x48), (x28, x33, x48), (x29, x34, x48)]
 (.fork x32 [(x28, x27, x33), (x29, x28, x33)]
 (.leaf c42 [(x16, x8, x21), (x28, x27, x29)])
 (.leaf c43 [(x16, x8, x21)]))
 (.leaf c61 [(x37, x21, x51)]))
 (.leaf c61 [(x37, x21, x51)]))
 (.leaf c67 [(x37, x21, x51)])))
theorem l1 : checkedLeaves config t1 :=
  And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (ok93) (ok91)) (And.intro (ok83) (ok82))) (And.intro (ok85) (ok80))) (And.intro (And.intro (ok12) (ok11)) (ok9))) (And.intro (And.intro (ok12) (ok11)) (ok9))) (And.intro (And.intro (And.intro (ok87) (ok81)) (ok10)) (ok10))) (And.intro (And.intro (ok10) (ok9)) (ok11))) (And.intro (ok104) (ok102))) (ok14)) (ok6)) (And.intro (And.intro (ok99) (ok70)) (ok36))) (And.intro (And.intro (ok72) (ok73)) (And.intro (ok37) (ok38)))) (And.intro (And.intro (ok72) (ok73)) (And.intro (ok37) (ok38)))) (And.intro (And.intro (ok75) (ok74)) (ok99))) (And.intro (ok75) (ok99))) (And.intro (ok72) (ok37))) (And.intro (And.intro (ok34) (ok35)) (ok5))) (And.intro (And.intro (ok77) (ok44)) (ok44))) (And.intro (And.intro (ok77) (ok44)) (ok44))) (And.intro (And.intro (And.intro (And.intro (ok42) (ok43)) (ok61)) (ok61)) (ok67))
end Nine.Fork
