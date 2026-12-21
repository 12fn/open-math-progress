import ForkTree1
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
noncomputable section
namespace Nine.Fork
def t2 : Tree :=
 (.fork x7 [(x10, x8, x9), (x12, x9, x10), (x13, x6, x14), (x14, x6, x15), (x16, x8, x15), (x20, x2, x32), (x21, x15, x16), (x25, x6, x26), (x26, x6, x27), (x28, x8, x27), (x29, x8, x28), (x30, x14, x25), (x33, x8, x32), (x34, x16, x27), (x36, x14, x32), (x37, x15, x32), (x39, x14, x36), (x42, x23, x26), (x43, x25, x26), (x45, x26, x27), (x46, x14, x43), (x47, x25, x32), (x48, x26, x32), (x49, x30, x31), (x51, x31, x32), (x52, x30, x35), (x58, x31, x43)]
 (.fork x15 [(x10, x9, x16), (x12, x10, x17), (x13, x0, x32), (x14, x1, x32), (x23, x8, x27), (x25, x6, x32), (x26, x7, x32), (x27, x8, x32), (x28, x16, x27), (x29, x16, x28), (x30, x13, x32), (x33, x16, x32), (x34, x21, x27), (x36, x20, x31), (x37, x20, x32), (x39, x20, x35), (x41, x23, x27), (x42, x27, x27), (x43, x25, x32), (x45, x27, x32), (x46, x30, x32), (x47, x31, x32), (x48, x32, x32), (x49, x30, x36), (x51, x32, x36), (x52, x30, x39), (x58, x32, x46)]
 (.fork x16 [(x0, x1, x15), (x6, x7, x15), (x12, x11, x17), (x13, x1, x32), (x14, x2, x32), (x20, x15, x21), (x23, x8, x28), (x25, x7, x32), (x26, x8, x32), (x30, x14, x32), (x33, x21, x27), (x34, x21, x28), (x36, x20, x32), (x37, x21, x32), (x39, x20, x36), (x41, x23, x28), (x42, x27, x28), (x43, x26, x32), (x45, x27, x33), (x46, x31, x32), (x47, x32, x32), (x48, x32, x33), (x49, x31, x36), (x51, x32, x37), (x52, x31, x39), (x58, x32, x47)]
 (.fork x10 [(x0, x2, x8), (x6, x8, x8), (x13, x8, x15), (x14, x8, x16), (x20, x9, x21), (x25, x8, x27), (x26, x8, x28), (x27, x8, x29), (x30, x8, x32), (x32, x16, x28), (x33, x16, x29), (x34, x17, x29), (x36, x21, x27), (x37, x21, x28), (x39, x21, x32), (x42, x23, x29), (x43, x27, x27), (x45, x27, x29), (x46, x27, x32), (x47, x27, x33), (x48, x28, x33), (x49, x32, x32), (x51, x33, x33), (x52, x32, x36), (x58, x32, x45)]
 (.fork x12 [(x0, x2, x10), (x6, x8, x10), (x8, x10, x10), (x13, x9, x16), (x14, x10, x16), (x20, x11, x21), (x25, x8, x29), (x26, x10, x28), (x27, x10, x29), (x28, x11, x29), (x30, x16, x28), (x32, x17, x29), (x33, x11, x34), (x36, x21, x29), (x39, x21, x34), (x43, x27, x29), (x45, x29, x29), (x46, x28, x33), (x47, x29, x33), (x48, x29, x34), (x49, x33, x33), (x51, x34, x34), (x52, x21, x48), (x58, x34, x45)]
 (.fork x20 [(x6, x1, x32), (x8, x15, x16), (x23, x16, x27), (x25, x14, x32), (x26, x15, x32), (x27, x16, x32), (x28, x21, x27), (x29, x21, x28), (x30, x14, x36), (x33, x21, x32), (x34, x21, x33), (x37, x21, x36), (x41, x27, x28), (x42, x27, x33), (x43, x31, x32), (x45, x32, x33), (x46, x31, x36), (x47, x32, x36), (x48, x32, x37), (x49, x31, x39), (x51, x36, x37), (x52, x35, x39), (x58, x36, x47)]
 (.fork x34 [(x0, x2, x32), (x6, x8, x32), (x8, x16, x28), (x13, x15, x32), (x14, x16, x32), (x23, x27, x29), (x25, x27, x32), (x26, x27, x33), (x27, x28, x33), (x28, x29, x33), (x30, x32, x32), (x32, x33, x33), (x36, x21, x48), (x39, x21, x51), (x41, x29, x42), (x42, x29, x45), (x43, x32, x45), (x46, x32, x48), (x47, x33, x48), (x49, x32, x51), (x52, x36, x51), (x58, x48, x48)]
 (.fork x37 [(x0, x13, x20), (x6, x14, x32), (x8, x16, x32), (x13, x14, x36), (x14, x20, x31), (x23, x27, x33), (x25, x31, x32), (x26, x32, x32), (x27, x32, x33), (x28, x33, x33), (x29, x33, x34), (x30, x31, x36), (x33, x21, x48), (x41, x28, x45), (x42, x33, x45), (x43, x32, x47), (x45, x33, x48), (x46, x36, x47), (x47, x32, x51), (x49, x39, x47), (x52, x39, x50), (x58, x47, x51)]
 (.fork x33 [(x0, x1, x32), (x6, x7, x32), (x8, x16, x27), (x13, x14, x32), (x14, x15, x32), (x23, x27, x28), (x25, x26, x32), (x26, x27, x32), (x30, x31, x32), (x36, x32, x37), (x39, x36, x37), (x41, x28, x42), (x42, x28, x45), (x43, x32, x44), (x46, x32, x47), (x47, x32, x48), (x49, x36, x47), (x51, x37, x48), (x52, x39, x47), (x58, x47, x48)]
 (.fork x48 [(x0, x13, x32), (x6, x25, x32), (x8, x27, x32), (x13, x30, x32), (x14, x31, x32), (x23, x27, x45), (x25, x32, x43), (x26, x32, x44), (x27, x32, x45), (x28, x33, x45), (x29, x34, x45), (x30, x32, x46), (x36, x32, x51), (x39, x36, x51), (x41, x42, x45), (x42, x45, x45), (x46, x43, x51), (x49, x46, x51), (x52, x49, x51)]
 t1
 (.fork x21 [(x43, x32, x32), (x45, x33, x33), (x47, x32, x37), (x58, x32, x51)]
 (.fork x45 [(x47, x44, x48), (x51, x48, x48)]
 (.fork x32 [(x58, x43, x51)]
 (.leaf c103 [(x47, x43, x51)])
 (.leaf c88 [(x47, x43, x51)]))
 (.fork x32 [(x58, x43, x51)]
 (.leaf c101 [(x44, x43, x45)])
 (.leaf c86 [(x44, x43, x45)])))
 (.leaf c62 [(x37, x21, x51)])))
 (.fork x48 [(x27, x32, x45), (x28, x33, x45), (x29, x34, x45)]
 (.fork x32 [(x28, x27, x33), (x29, x28, x33)]
 (.fork x21 [(x45, x33, x33)]
 (.leaf c76 [(x28, x27, x29)])
 (.leaf c57 [(x28, x27, x29)]))
 (.fork x21 [(x45, x33, x33)]
 (.leaf c78 [])
 (.leaf c58 [])))
 (.fork x21 [(x45, x33, x33)]
 (.leaf c84 [])
 (.leaf c60 []))))
 (.fork x39 [(x32, x36, x36), (x48, x36, x51)]
 (.fork x36 [(x48, x32, x51)]
 (.leaf c62 [(x37, x21, x51)])
 (.leaf c61 [(x37, x21, x51)]))
 (.leaf c67 [(x37, x21, x51)])))
 (.fork x29 [(x37, x33, x34), (x48, x34, x45), (x51, x34, x48)]
 (.fork x45 [(x21, x33, x33), (x37, x33, x48), (x51, x48, x48)]
 (.fork x33 [(x37, x21, x48), (x51, x37, x48)]
 (.leaf c64 [(x37, x21, x51)])
 (.leaf c63 []))
 (.leaf c89 []))
 (.fork x21 [(x45, x33, x33)]
 (.leaf c79 [])
 (.leaf c59 []))))
 (.fork x21 [(x0, x1, x20), (x13, x14, x20), (x14, x15, x20)]
 (.fork x32 [(x39, x36, x36)]
 (.leaf c8 [(x13, x0, x30), (x14, x0, x32)])
 (.leaf c7 [(x13, x0, x30), (x14, x0, x32)]))
 (.fork x32 [(x39, x36, x36)]
 (.leaf c54 [])
 (.leaf c53 []))))
 (.fork x23 [(x21, x16, x28), (x34, x27, x29), (x37, x27, x33), (x42, x27, x41)]
 (.fork x37 [(x29, x33, x34), (x41, x28, x45), (x42, x33, x45)]
 (.fork x21 [(x41, x27, x29), (x42, x28, x33)]
 (.fork x34 [(x41, x29, x42), (x42, x29, x45)]
 (.leaf c51 [(x42, x41, x45)])
 (.leaf c47 [(x11, x10, x12)]))
 (.leaf c47 [(x11, x10, x12)]))
 (.leaf c48 [(x37, x21, x51)]))
 (.leaf c46 [(x11, x10, x12), (x23, x8, x41)])))
 (.fork x12 [(x8, x10, x10), (x28, x11, x29)]
 (.fork x21 [(x23, x16, x28), (x41, x27, x29)]
 (.leaf c41 [(x23, x8, x41), (x28, x27, x29)])
 (.leaf c40 [(x16, x8, x21), (x28, x27, x29)]))
 (.fork x21 [(x23, x16, x28), (x41, x27, x29)]
 (.leaf c46 [(x11, x10, x12), (x23, x8, x41)])
 (.leaf c45 [(x11, x10, x12), (x17, x10, x21)]))))
 (.fork x32 [(x10, x16, x28), (x28, x27, x33), (x29, x28, x33)]
 (.fork x10 [(x27, x8, x29)]
 (.leaf c42 [(x16, x8, x21), (x28, x27, x29)])
 (.leaf c40 [(x16, x8, x21), (x28, x27, x29)]))
 (.leaf c43 [(x16, x8, x21)])))
 (.fork x6 [(x16, x7, x15), (x20, x1, x32), (x21, x2, x32)]
 (.fork x0 [(x16, x1, x15), (x21, x1, x20)]
 (.fork x20 [(x8, x15, x16), (x16, x15, x21)]
 (.leaf c29 [(x15, x2, x32), (x16, x8, x21)])
 (.leaf c30 [(x15, x2, x32)]))
 (.fork x8 [(x20, x15, x16)]
 (.leaf c1 [(x1, x0, x2), (x15, x2, x32)])
 (.leaf c0 [(x1, x0, x2), (x15, x2, x32)])))
 (.leaf c5 [(x7, x6, x8), (x15, x2, x32)])))
 (.fork x0 [(x23, x6, x8), (x27, x6, x15), (x41, x6, x23)]
 (.fork x15 [(x23, x8, x27), (x27, x8, x32), (x41, x23, x27)]
 (.fork x32 [(x23, x27, x27), (x41, x27, x42)]
 (.leaf c34 [(x7, x6, x8), (x23, x8, x41)])
 (.leaf c35 [(x7, x6, x8)]))
 (.leaf c5 [(x7, x6, x8), (x15, x2, x32)]))
 (.leaf c5 [(x7, x6, x8), (x15, x2, x32)])))
theorem l2 : checkedLeaves config t2 :=
  And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (l1) (And.intro (And.intro (And.intro (ok103) (ok88)) (And.intro (ok101) (ok86))) (ok62))) (And.intro (And.intro (And.intro (ok76) (ok57)) (And.intro (ok78) (ok58))) (And.intro (ok84) (ok60)))) (And.intro (And.intro (ok62) (ok61)) (ok67))) (And.intro (And.intro (And.intro (ok64) (ok63)) (ok89)) (And.intro (ok79) (ok59)))) (And.intro (And.intro (ok8) (ok7)) (And.intro (ok54) (ok53)))) (And.intro (And.intro (And.intro (And.intro (ok51) (ok47)) (ok47)) (ok48)) (ok46))) (And.intro (And.intro (ok41) (ok40)) (And.intro (ok46) (ok45)))) (And.intro (And.intro (ok42) (ok40)) (ok43))) (And.intro (And.intro (And.intro (ok29) (ok30)) (And.intro (ok1) (ok0))) (ok5))) (And.intro (And.intro (And.intro (ok34) (ok35)) (ok5)) (ok5))
end Nine.Fork
