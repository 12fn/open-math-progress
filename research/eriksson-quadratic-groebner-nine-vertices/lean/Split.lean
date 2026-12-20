import SplitTree5
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
noncomputable section
namespace Nine.Split
def tree : Tree :=
 (.fork x13 [(x0, x1, x12), (x1, x2, x12), (x2, x3, x12), (x3, x4, x12), (x4, x5, x12), (x6, x2, x25), (x7, x3, x25), (x8, x4, x25), (x9, x5, x25), (x10, x5, x26), (x11, x5, x27), (x12, x3, x30), (x14, x5, x30), (x15, x5, x31), (x16, x5, x32), (x17, x3, x35), (x18, x4, x35), (x19, x5, x35), (x20, x5, x36), (x21, x9, x25), (x22, x10, x25), (x23, x11, x25), (x24, x11, x26), (x25, x8, x30), (x26, x9, x30), (x27, x4, x45), (x28, x5, x45), (x29, x11, x31), (x30, x8, x35), (x31, x3, x48), (x32, x4, x48), (x33, x5, x48), (x34, x5, x49), (x35, x2, x51), (x36, x3, x51), (x37, x4, x51), (x38, x5, x51), (x39, x5, x52), (x40, x3, x54), (x41, x4, x54), (x42, x5, x54), (x43, x9, x45), (x44, x10, x45), (x45, x8, x48), (x46, x9, x48), (x47, x4, x58), (x48, x27, x35), (x49, x14, x48), (x50, x4, x59), (x51, x30, x37), (x52, x33, x35), (x53, x4, x60), (x54, x35, x37), (x55, x35, x38), (x56, x4, x61), (x57, x4, x62), (x58, x27, x48), (x59, x32, x48), (x60, x37, x48), (x61, x37, x51), (x62, x37, x54)]
 (.fork x46 [(x0, x7, x30), (x1, x8, x30), (x2, x9, x30), (x3, x4, x45), (x4, x5, x45), (x5, x11, x31), (x6, x7, x45), (x7, x8, x45), (x8, x9, x45), (x9, x10, x45), (x10, x11, x45), (x12, x8, x48), (x14, x4, x58), (x15, x5, x58), (x16, x11, x49), (x17, x27, x35), (x18, x14, x48), (x19, x4, x59), (x20, x5, x59), (x21, x22, x45), (x22, x23, x45), (x23, x24, x45), (x24, x23, x47), (x25, x7, x58), (x26, x8, x58), (x27, x9, x58), (x28, x10, x58), (x29, x11, x58), (x30, x26, x48), (x31, x27, x48), (x32, x28, x48), (x33, x15, x58), (x34, x11, x59), (x35, x31, x48), (x36, x32, x48), (x37, x33, x48), (x38, x15, x59), (x39, x11, x60), (x40, x37, x48), (x41, x38, x48), (x42, x15, x60), (x43, x22, x58), (x44, x23, x58), (x45, x26, x58), (x47, x28, x58), (x48, x31, x58), (x49, x32, x58), (x50, x33, x58), (x51, x48, x49), (x52, x37, x58), (x53, x38, x58), (x54, x48, x52), (x55, x37, x59), (x56, x38, x59), (x57, x38, x60), (x59, x49, x58), (x60, x52, x58), (x61, x55, x58), (x62, x55, x59), (x63, x55, x60)]
 (.fork x14 [(x0, x2, x12), (x1, x3, x12), (x2, x4, x12), (x3, x5, x12), (x4, x5, x13), (x6, x3, x25), (x7, x4, x25), (x8, x5, x25), (x9, x5, x26), (x10, x5, x27), (x11, x5, x28), (x12, x4, x30), (x15, x5, x32), (x16, x5, x33), (x17, x4, x35), (x18, x5, x35), (x19, x5, x36), (x20, x5, x37), (x21, x10, x25), (x22, x11, x25), (x23, x11, x26), (x24, x11, x27), (x25, x9, x30), (x26, x4, x45), (x27, x5, x45), (x28, x11, x31), (x29, x11, x32), (x30, x3, x48), (x31, x4, x48), (x32, x5, x48), (x33, x5, x49), (x34, x11, x37), (x35, x3, x51), (x36, x4, x51), (x37, x5, x51), (x38, x5, x52), (x39, x16, x37), (x40, x4, x54), (x41, x5, x54), (x42, x5, x55), (x43, x10, x45), (x44, x11, x45), (x45, x9, x48), (x47, x5, x58), (x49, x4, x59), (x50, x5, x59), (x51, x33, x35), (x52, x4, x60), (x53, x5, x60), (x54, x35, x38), (x55, x4, x61), (x56, x5, x61), (x57, x5, x62), (x58, x28, x48), (x59, x33, x48), (x60, x38, x48), (x61, x38, x51), (x62, x38, x54)]
 (.fork x18 [(x0, x1, x17), (x1, x2, x17), (x2, x3, x17), (x3, x4, x17), (x4, x5, x17), (x6, x2, x30), (x7, x3, x30), (x8, x4, x30), (x9, x5, x30), (x10, x5, x31), (x11, x5, x32), (x12, x3, x35), (x15, x5, x36), (x16, x5, x37), (x17, x2, x40), (x19, x4, x40), (x20, x5, x40), (x21, x9, x30), (x22, x4, x45), (x23, x5, x45), (x24, x11, x31), (x25, x8, x35), (x26, x3, x48), (x27, x4, x48), (x28, x5, x48), (x29, x5, x49), (x30, x2, x51), (x31, x3, x51), (x32, x4, x51), (x33, x5, x51), (x34, x5, x52), (x35, x2, x54), (x36, x3, x54), (x37, x4, x54), (x38, x5, x54), (x39, x5, x55), (x41, x19, x40), (x42, x20, x40), (x43, x9, x48), (x44, x4, x58), (x45, x27, x35), (x47, x4, x59), (x48, x30, x37), (x49, x33, x35), (x50, x4, x60), (x51, x35, x37), (x52, x35, x38), (x53, x4, x61), (x54, x2, x62), (x55, x3, x62), (x56, x4, x62), (x57, x4, x63), (x58, x32, x48), (x59, x37, x48), (x60, x37, x51), (x61, x37, x54), (x62, x13, x63)]
 t5
 (.leaf c86 [(x18, x3, x40), (x40, x2, x63)]))
 (.fork x48 [(x63, x54, x61)]
 (.leaf c78 [(x14, x5, x31)])
 (.leaf c77 [(x14, x5, x31)])))
 (.leaf c140 [(x46, x27, x58)]))
 (.leaf c76 [(x13, x4, x30)]))
theorem leaves : checkedLeaves config tree :=
  And.intro (And.intro (And.intro (And.intro (l5) (ok86)) (And.intro (ok78) (ok77))) (ok140)) (ok76)
theorem tree_ok : covers config config tree = true := by decide +kernel
theorem normal_min {s : M} (h : within s config) (hn : Normal config s) :
    Minimum config s := cover_sound leaves tree_ok h hn
#print axioms normal_min
end Nine.Split
