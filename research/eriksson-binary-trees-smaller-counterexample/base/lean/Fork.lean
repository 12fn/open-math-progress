import ForkTree5
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
noncomputable section
namespace Nine.Fork
def tree : Tree :=
 (.fork x24 [(x0, x7, x8), (x1, x8, x8), (x2, x8, x9), (x3, x8, x10), (x4, x9, x10), (x5, x10, x10), (x6, x7, x23), (x7, x8, x23), (x8, x9, x23), (x9, x10, x23), (x10, x11, x23), (x11, x12, x23), (x13, x7, x27), (x14, x8, x27), (x15, x8, x28), (x16, x8, x29), (x17, x10, x28), (x18, x8, x32), (x19, x16, x27), (x20, x16, x28), (x21, x16, x29), (x22, x8, x41), (x23, x9, x41), (x25, x23, x26), (x26, x23, x27), (x27, x23, x28), (x28, x23, x29), (x30, x26, x27), (x31, x27, x27), (x32, x27, x28), (x33, x27, x29), (x34, x28, x29), (x35, x27, x32), (x36, x27, x33), (x37, x28, x33), (x38, x29, x33), (x39, x32, x33), (x40, x33, x33), (x42, x28, x41), (x43, x26, x42), (x44, x27, x42), (x45, x28, x42), (x46, x26, x45), (x47, x27, x45), (x48, x28, x45), (x49, x32, x44), (x50, x32, x45), (x51, x33, x45), (x52, x32, x47), (x53, x32, x48), (x54, x33, x48), (x55, x32, x51), (x56, x37, x48), (x57, x42, x44), (x58, x44, x45), (x59, x44, x48), (x60, x47, x48), (x61, x47, x51), (x62, x50, x51)]
 (.fork x3 [(x0, x1, x2), (x1, x2, x2), (x5, x4, x4), (x6, x1, x8), (x7, x2, x8), (x8, x2, x9), (x9, x2, x10), (x11, x4, x10), (x12, x4, x11), (x13, x1, x15), (x14, x2, x15), (x15, x2, x16), (x16, x2, x17), (x17, x4, x16), (x18, x1, x20), (x19, x2, x20), (x20, x2, x21), (x22, x8, x8), (x23, x8, x9), (x25, x7, x15), (x26, x8, x15), (x27, x8, x16), (x28, x9, x16), (x29, x10, x16), (x30, x1, x32), (x31, x2, x32), (x32, x15, x16), (x33, x8, x21), (x34, x9, x21), (x35, x14, x20), (x36, x15, x20), (x37, x15, x21), (x38, x16, x21), (x39, x19, x20), (x40, x20, x20), (x41, x9, x23), (x42, x8, x28), (x43, x7, x32), (x44, x8, x32), (x45, x16, x27), (x46, x14, x32), (x47, x15, x32), (x48, x16, x32), (x49, x14, x36), (x50, x20, x31), (x51, x20, x32), (x52, x14, x39), (x53, x20, x35), (x54, x20, x36), (x55, x19, x39), (x56, x20, x39), (x57, x26, x32), (x58, x31, x32), (x59, x31, x36), (x60, x31, x39), (x61, x35, x39), (x62, x19, x55)]
 t5
 (.leaf c25 [(x3, x2, x4)]))
 (.leaf c50 [(x24, x10, x41)]))
theorem leaves : checkedLeaves config tree :=
  And.intro (And.intro (l5) (ok25)) (ok50)
theorem tree_ok : covers config config tree = true := by decide +kernel
theorem normal_min {s : M} (h : within s config) (hn : Normal config s) :
    Minimum config s := cover_sound leaves tree_ok h hn
#print axioms normal_min
end Nine.Fork
