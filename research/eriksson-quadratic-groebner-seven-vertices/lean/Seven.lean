import Cover
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace Seven.Comb
def x0 : L := ((0, 0, 0, 6), 28)
def x1 : L := ((0, 0, 1, 5), 14)
def x2 : L := ((0, 0, 2, 4), 1)
def x3 : L := ((0, 0, 3, 3), 17)
def x4 : L := ((0, 0, 4, 2), 16)
def x5 : L := ((0, 2, 0, 4), 31)
def x6 : L := ((0, 2, 1, 3), 15)
def x7 : L := ((0, 2, 2, 2), 13)
def x8 : L := ((0, 2, 3, 1), 25)
def x9 : L := ((0, 2, 4, 0), 29)
def x10 : L := ((1, 1, 0, 4), 23)
def x11 : L := ((1, 1, 1, 3), 6)
def x12 : L := ((1, 1, 2, 2), 6)
def x13 : L := ((1, 1, 3, 1), 12)
def x14 : L := ((1, 1, 4, 0), 26)
def x15 : L := ((2, 0, 1, 3), 21)
def x16 : L := ((2, 0, 2, 2), 11)
def x17 : L := ((2, 0, 3, 1), 31)
def x18 : L := ((0, 4, 1, 1), 37)
def x19 : L := ((0, 4, 2, 0), 17)
def x20 : L := ((1, 3, 0, 2), 8)
def x21 : L := ((1, 3, 1, 1), 15)
def x22 : L := ((1, 3, 2, 0), 11)
def x23 : L := ((2, 2, 0, 2), 4)
def x24 : L := ((2, 2, 1, 1), 6)
def x25 : L := ((2, 2, 2, 0), 3)
def x26 : L := ((3, 1, 0, 2), 28)
def x27 : L := ((3, 1, 1, 1), 12)
def x28 : L := ((3, 1, 2, 0), 12)
def x29 : L := ((4, 0, 1, 1), 24)
def x30 : L := ((4, 0, 2, 0), 15)
def x31 : L := ((2, 4, 0, 0), 25)
def x32 : L := ((3, 3, 0, 0), 12)
def x33 : L := ((4, 2, 0, 0), 13)
def x34 : L := ((5, 1, 0, 0), 10)
def x35 : L := ((6, 0, 0, 0), 35)
def config : List L := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35]
def c0 : Chart := ⟨[x0, x1, x6, x20], [], ⟨(101, -31, 56, -28), 6⟩, [⟨(-5, 1, -5, 1), 6⟩, ⟨(3, -1, 2, 0), 2⟩, ⟨(-3, 1, 0, 0), 2⟩, ⟨(1, 0, 0, 0), 1⟩]⟩
theorem ok0 : valid config c0 = true := by decide +kernel
def c1 : Chart := ⟨[x0, x1, x20, x23], [x11], ⟨(10, -2, 28, -14), 3⟩, [⟨(-1, -1, -10, 2), 12⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(3, -1, 0, 0), 4⟩]⟩
theorem ok1 : valid config c1 = true := by decide +kernel
def c2 : Chart := ⟨[x0, x1, x23, x34], [x11], ⟨(-19, 35, 56, -28), 6⟩, [⟨(1, -5, -20, 4), 24⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(-1, 5, 0, 0), 8⟩, ⟨(1, -1, 0, 0), 4⟩]⟩
theorem ok2 : valid config c2 = true := by decide +kernel
def c3 : Chart := ⟨[x0, x1, x23, x34], [x15], ⟨(-19, 35, 56, -28), 6⟩, [⟨(1, -5, -20, 4), 24⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(-1, 5, 0, 0), 8⟩, ⟨(1, -1, 0, 0), 4⟩]⟩
theorem ok3 : valid config c3 = true := by decide +kernel
def c4 : Chart := ⟨[x0, x1, x34, x35], [x15], ⟨(-35, 115, 56, -28), 6⟩, [⟨(0, 0, -5, 1), 6⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -5, 0, 0), 6⟩]⟩
theorem ok4 : valid config c4 = true := by decide +kernel
def c5 : Chart := ⟨[x0, x1, x23, x34], [x27], ⟨(-19, 35, 56, -28), 6⟩, [⟨(1, -5, -20, 4), 24⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(-1, 5, 0, 0), 8⟩, ⟨(1, -1, 0, 0), 4⟩]⟩
theorem ok5 : valid config c5 = true := by decide +kernel
def c6 : Chart := ⟨[x0, x1, x34, x35], [x29], ⟨(-35, 115, 56, -28), 6⟩, [⟨(0, 0, -5, 1), 6⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -5, 0, 0), 6⟩]⟩
theorem ok6 : valid config c6 = true := by decide +kernel
def c7 : Chart := ⟨[x0, x5, x6, x20], [], ⟨(119, -37, 68, -28), 6⟩, [⟨(-4, 2, -1, -1), 6⟩, ⟨(3, -1, 2, 0), 2⟩, ⟨(0, 0, -1, 0), 1⟩, ⟨(-1, 0, 0, 0), 1⟩]⟩
theorem ok7 : valid config c7 = true := by decide +kernel
def c8 : Chart := ⟨[x0, x20, x23], [x10], ⟨(10, -2, 79, -14), 3⟩, [⟨(-1, -1, 0, 2), 12⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(3, -1, 0, 0), 4⟩, ⟨(0, 0, 1, 0), 0⟩]⟩
theorem ok8 : valid config c8 = true := by decide +kernel
def c9 : Chart := ⟨[x0, x23, x34], [x10], ⟨(-19, 35, 158, -28), 6⟩, [⟨(1, -5, 0, 4), 24⟩, ⟨(-1, 5, 0, 0), 8⟩, ⟨(1, -1, 0, 0), 4⟩, ⟨(0, 0, 1, 0), 0⟩]⟩
theorem ok9 : valid config c9 = true := by decide +kernel
def c10 : Chart := ⟨[x0, x34, x35], [x10], ⟨(-35, 115, 90, -28), 6⟩, [⟨(0, 0, 0, 1), 6⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -5, 0, 0), 6⟩, ⟨(0, 0, 1, 0), 0⟩]⟩
theorem ok10 : valid config c10 = true := by decide +kernel
def c11 : Chart := ⟨[x0, x23, x34], [x26], ⟨(-19, 35, 158, -28), 6⟩, [⟨(1, -5, 0, 4), 24⟩, ⟨(-1, 5, 0, 0), 8⟩, ⟨(1, -1, 0, 0), 4⟩, ⟨(0, 0, 1, 0), 0⟩]⟩
theorem ok11 : valid config c11 = true := by decide +kernel
def c12 : Chart := ⟨[x0, x23, x34], [x33], ⟨(-19, 35, 158, -28), 6⟩, [⟨(1, -5, 0, 4), 24⟩, ⟨(-1, 5, 0, 0), 8⟩, ⟨(1, -1, 0, 0), 4⟩, ⟨(0, 0, 1, 0), 0⟩]⟩
theorem ok12 : valid config c12 = true := by decide +kernel
def c13 : Chart := ⟨[x0, x34, x35], [x26], ⟨(-35, 115, 90, -28), 6⟩, [⟨(0, 0, 0, 1), 6⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -5, 0, 0), 6⟩, ⟨(0, 0, 1, 0), 0⟩]⟩
theorem ok13 : valid config c13 = true := by decide +kernel
def c14 : Chart := ⟨[x1, x2, x6, x20], [], ⟨(32, -10, 17, -9), 2⟩, [⟨(-1, -1, -4, 2), 6⟩, ⟨(5, -1, 5, -1), 6⟩, ⟨(-3, 1, 0, 0), 2⟩, ⟨(1, 0, 0, 0), 1⟩]⟩
theorem ok14 : valid config c14 = true := by decide +kernel
def c15 : Chart := ⟨[x1, x2, x20, x23], [x11], ⟨(13, -3, 34, -18), 4⟩, [⟨(-1, -1, -4, 2), 6⟩, ⟨(1, 1, 10, -2), 12⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(3, -1, 0, 0), 4⟩]⟩
theorem ok15 : valid config c15 = true := by decide +kernel
def c16 : Chart := ⟨[x1, x2, x23, x34], [x11], ⟨(-25, 45, 68, -36), 8⟩, [⟨(1, -5, -8, 4), 12⟩, ⟨(-1, 5, 20, -4), 24⟩, ⟨(-1, 5, 0, 0), 8⟩, ⟨(1, -1, 0, 0), 4⟩]⟩
theorem ok16 : valid config c16 = true := by decide +kernel
def c17 : Chart := ⟨[x1, x2, x23, x34], [x15], ⟨(-25, 45, 68, -36), 8⟩, [⟨(1, -5, -8, 4), 12⟩, ⟨(-1, 5, 20, -4), 24⟩, ⟨(-1, 5, 0, 0), 8⟩, ⟨(1, -1, 0, 0), 4⟩]⟩
theorem ok17 : valid config c17 = true := by decide +kernel
def c18 : Chart := ⟨[x1, x2, x34, x35], [x15], ⟨(-35, 115, 51, -27), 6⟩, [⟨(0, 0, -2, 1), 3⟩, ⟨(0, 0, 5, -1), 6⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -5, 0, 0), 6⟩]⟩
theorem ok18 : valid config c18 = true := by decide +kernel
def c19 : Chart := ⟨[x1, x2, x23, x34], [x27], ⟨(-25, 45, 68, -36), 8⟩, [⟨(1, -5, -8, 4), 12⟩, ⟨(-1, 5, 20, -4), 24⟩, ⟨(-1, 5, 0, 0), 8⟩, ⟨(1, -1, 0, 0), 4⟩]⟩
theorem ok19 : valid config c19 = true := by decide +kernel
def c20 : Chart := ⟨[x1, x2, x34, x35], [x29], ⟨(-35, 115, 51, -27), 6⟩, [⟨(0, 0, -2, 1), 3⟩, ⟨(0, 0, 5, -1), 6⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -5, 0, 0), 6⟩]⟩
theorem ok20 : valid config c20 = true := by decide +kernel
def c21 : Chart := ⟨[x2, x4, x30], [x16, x3], ⟨(-7, 80, -31, 14), 6⟩, [⟨(-1, 0, 2, -4), 12⟩, ⟨(1, 0, -2, 1), 6⟩, ⟨(-1, 0, 0, 0), 4⟩, ⟨(0, -1, 0, 0), 0⟩]⟩
theorem ok21 : valid config c21 = true := by decide +kernel
def c22 : Chart := ⟨[x2, x4, x19], [x3], ⟨(83, -10, -31, 14), 6⟩, [⟨(0, 1, -2, 4), 12⟩, ⟨(0, -1, 2, -1), 6⟩, ⟨(0, 1, 0, 0), 4⟩, ⟨(1, 0, 0, 0), 0⟩]⟩
theorem ok22 : valid config c22 = true := by decide +kernel
def c23 : Chart := ⟨[x2, x4, x19, x25], [x13, x7], ⟨(32, -10, -31, 14), 6⟩, [⟨(1, 1, -2, 4), 12⟩, ⟨(-1, -1, 2, -1), 6⟩, ⟨(-1, 1, 0, 0), 4⟩, ⟨(1, 0, 0, 0), 2⟩]⟩
theorem ok23 : valid config c23 = true := by decide +kernel
def c24 : Chart := ⟨[x2, x4, x19], [x8], ⟨(83, -10, -31, 14), 6⟩, [⟨(0, 1, -2, 4), 12⟩, ⟨(0, -1, 2, -1), 6⟩, ⟨(0, 1, 0, 0), 4⟩, ⟨(1, 0, 0, 0), 0⟩]⟩
theorem ok24 : valid config c24 = true := by decide +kernel
def c25 : Chart := ⟨[x2, x4, x19, x25], [x13, x12], ⟨(32, -10, -31, 14), 6⟩, [⟨(1, 1, -2, 4), 12⟩, ⟨(-1, -1, 2, -1), 6⟩, ⟨(-1, 1, 0, 0), 4⟩, ⟨(1, 0, 0, 0), 2⟩]⟩
theorem ok25 : valid config c25 = true := by decide +kernel
def c26 : Chart := ⟨[x2, x4, x25, x30], [x13, x12], ⟨(-7, 29, -31, 14), 6⟩, [⟨(1, 1, -2, 4), 12⟩, ⟨(-1, -1, 2, -1), 6⟩, ⟨(0, 1, 0, 0), 2⟩, ⟨(1, -1, 0, 0), 4⟩]⟩
theorem ok26 : valid config c26 = true := by decide +kernel
def c27 : Chart := ⟨[x2, x4, x25, x30], [x16, x13], ⟨(-7, 29, -31, 14), 6⟩, [⟨(1, 1, -2, 4), 12⟩, ⟨(-1, -1, 2, -1), 6⟩, ⟨(0, 1, 0, 0), 2⟩, ⟨(1, -1, 0, 0), 4⟩]⟩
theorem ok27 : valid config c27 = true := by decide +kernel
def c28 : Chart := ⟨[x2, x4, x19, x25], [x22, x13], ⟨(32, -10, -31, 14), 6⟩, [⟨(1, 1, -2, 4), 12⟩, ⟨(-1, -1, 2, -1), 6⟩, ⟨(-1, 1, 0, 0), 4⟩, ⟨(1, 0, 0, 0), 2⟩]⟩
theorem ok28 : valid config c28 = true := by decide +kernel
def c29 : Chart := ⟨[x2, x4, x25, x30], [x28, x13], ⟨(-7, 29, -31, 14), 6⟩, [⟨(1, 1, -2, 4), 12⟩, ⟨(-1, -1, 2, -1), 6⟩, ⟨(0, 1, 0, 0), 2⟩, ⟨(1, -1, 0, 0), 4⟩]⟩
theorem ok29 : valid config c29 = true := by decide +kernel
def c30 : Chart := ⟨[x2, x6, x19, x20], [x7], ⟨(89, -37, 23, -13), 6⟩, [⟨(-3, 1, -2, 0), 4⟩, ⟨(5, -1, 2, -1), 3⟩, ⟨(-1, -1, -4, 2), 12⟩, ⟨(-1, 0, 0, 0), 1⟩]⟩
theorem ok30 : valid config c30 = true := by decide +kernel
def c31 : Chart := ⟨[x2, x19, x20, x25], [x7], ⟨(19, -23, -5, 1), 6⟩, [⟨(-1, -1, 2, 2), 12⟩, ⟨(-4, 2, 2, -1), 12⟩, ⟨(1, 1, -2, 1), 6⟩, ⟨(5, -1, 2, -1), 12⟩]⟩
theorem ok31 : valid config c31 = true := by decide +kernel
def c32 : Chart := ⟨[x2, x19, x20, x25], [x22, x11], ⟨(19, -23, -5, 1), 6⟩, [⟨(-1, -1, 2, 2), 12⟩, ⟨(-4, 2, 2, -1), 12⟩, ⟨(1, 1, -2, 1), 6⟩, ⟨(5, -1, 2, -1), 12⟩]⟩
theorem ok32 : valid config c32 = true := by decide +kernel
def c33 : Chart := ⟨[x2, x20, x23, x25], [x11], ⟨(7, -17, 1, -2), 6⟩, [⟨(-1, -1, 2, 2), 12⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(4, -2, -2, 1), 6⟩, ⟨(1, 1, 4, -2), 12⟩]⟩
theorem ok33 : valid config c33 = true := by decide +kernel
def c34 : Chart := ⟨[x2, x23, x25, x34], [x11], ⟨(-25, 5, 2, -4), 12⟩, [⟨(-1, 5, -4, -4), 24⟩, ⟨(1, -5, 4, -2), 12⟩, ⟨(1, -5, -8, 4), 24⟩, ⟨(-1, 1, 0, 0), 4⟩]⟩
theorem ok34 : valid config c34 = true := by decide +kernel
def c35 : Chart := ⟨[x2, x25, x30, x34], [x11], ⟨(-16, 20, -13, 5), 6⟩, [⟨(0, 0, 0, -1), 4⟩, ⟨(1, -5, -2, 1), 12⟩, ⟨(-1, 5, -4, 2), 12⟩, ⟨(-1, -1, 2, -1), 6⟩]⟩
theorem ok35 : valid config c35 = true := by decide +kernel
def c36 : Chart := ⟨[x2, x19, x20, x25], [x12], ⟨(19, -23, -5, 1), 6⟩, [⟨(-1, -1, 2, 2), 12⟩, ⟨(-4, 2, 2, -1), 12⟩, ⟨(1, 1, -2, 1), 6⟩, ⟨(5, -1, 2, -1), 12⟩]⟩
theorem ok36 : valid config c36 = true := by decide +kernel
def c37 : Chart := ⟨[x2, x20, x23, x25], [x12], ⟨(7, -17, 1, -2), 6⟩, [⟨(-1, -1, 2, 2), 12⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(4, -2, -2, 1), 6⟩, ⟨(1, 1, 4, -2), 12⟩]⟩
theorem ok37 : valid config c37 = true := by decide +kernel
def c38 : Chart := ⟨[x2, x23, x25, x34], [x12], ⟨(-25, 5, 2, -4), 12⟩, [⟨(-1, 5, -4, -4), 24⟩, ⟨(1, -5, 4, -2), 12⟩, ⟨(1, -5, -8, 4), 24⟩, ⟨(-1, 1, 0, 0), 4⟩]⟩
theorem ok38 : valid config c38 = true := by decide +kernel
def c39 : Chart := ⟨[x2, x25, x30, x34], [x12], ⟨(-16, 20, -13, 5), 6⟩, [⟨(0, 0, 0, -1), 4⟩, ⟨(1, -5, -2, 1), 12⟩, ⟨(-1, 5, -4, 2), 12⟩, ⟨(-1, -1, 2, -1), 6⟩]⟩
theorem ok39 : valid config c39 = true := by decide +kernel
def c40 : Chart := ⟨[x2, x25, x30, x34], [x24, x16], ⟨(-16, 20, -13, 5), 6⟩, [⟨(0, 0, 0, -1), 4⟩, ⟨(1, -5, -2, 1), 12⟩, ⟨(-1, 5, -4, 2), 12⟩, ⟨(-1, -1, 2, -1), 6⟩]⟩
theorem ok40 : valid config c40 = true := by decide +kernel
def c41 : Chart := ⟨[x2, x30, x34, x35], [x29, x16], ⟨(-35, 115, 25, -14), 6⟩, [⟨(0, 0, 0, 1), 4⟩, ⟨(0, 0, 2, -1), 4⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -5, -2, 1), 6⟩]⟩
theorem ok41 : valid config c41 = true := by decide +kernel
def c42 : Chart := ⟨[x2, x19, x20], [x21], ⟨(18, -10, 3, -2), 2⟩, [⟨(0, -2, 4, 3), 20⟩, ⟨(0, 2, 6, -3), 20⟩, ⟨(0, 1, -2, 1), 5⟩, ⟨(5, -1, 2, -1), 0⟩]⟩
theorem ok42 : valid config c42 = true := by decide +kernel
def c43 : Chart := ⟨[x2, x19, x20, x25], [x24, x22], ⟨(19, -23, -5, 1), 6⟩, [⟨(-1, -1, 2, 2), 12⟩, ⟨(-4, 2, 2, -1), 12⟩, ⟨(1, 1, -2, 1), 6⟩, ⟨(5, -1, 2, -1), 12⟩]⟩
theorem ok43 : valid config c43 = true := by decide +kernel
def c44 : Chart := ⟨[x2, x20, x23, x25], [x24], ⟨(7, -17, 1, -2), 6⟩, [⟨(-1, -1, 2, 2), 12⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(4, -2, -2, 1), 6⟩, ⟨(1, 1, 4, -2), 12⟩]⟩
theorem ok44 : valid config c44 = true := by decide +kernel
def c45 : Chart := ⟨[x2, x23, x25, x34], [x33, x24], ⟨(-25, 5, 2, -4), 12⟩, [⟨(-1, 5, -4, -4), 24⟩, ⟨(1, -5, 4, -2), 12⟩, ⟨(1, -5, -8, 4), 24⟩, ⟨(-1, 1, 0, 0), 4⟩]⟩
theorem ok45 : valid config c45 = true := by decide +kernel
def c46 : Chart := ⟨[x2, x23, x25, x34], [x27], ⟨(-25, 5, 2, -4), 12⟩, [⟨(-1, 5, -4, -4), 24⟩, ⟨(1, -5, 4, -2), 12⟩, ⟨(1, -5, -8, 4), 24⟩, ⟨(-1, 1, 0, 0), 4⟩]⟩
theorem ok46 : valid config c46 = true := by decide +kernel
def c47 : Chart := ⟨[x2, x23, x25, x34], [x28], ⟨(-25, 5, 2, -4), 12⟩, [⟨(-1, 5, -4, -4), 24⟩, ⟨(1, -5, 4, -2), 12⟩, ⟨(1, -5, -8, 4), 24⟩, ⟨(-1, 1, 0, 0), 4⟩]⟩
theorem ok47 : valid config c47 = true := by decide +kernel
def c48 : Chart := ⟨[x2, x25, x30, x34], [x27], ⟨(-16, 20, -13, 5), 6⟩, [⟨(0, 0, 0, -1), 4⟩, ⟨(1, -5, -2, 1), 12⟩, ⟨(-1, 5, -4, 2), 12⟩, ⟨(-1, -1, 2, -1), 6⟩]⟩
theorem ok48 : valid config c48 = true := by decide +kernel
def c49 : Chart := ⟨[x2, x25, x30, x34], [x28], ⟨(-16, 20, -13, 5), 6⟩, [⟨(0, 0, 0, -1), 4⟩, ⟨(1, -5, -2, 1), 12⟩, ⟨(-1, 5, -4, 2), 12⟩, ⟨(-1, -1, 2, -1), 6⟩]⟩
theorem ok49 : valid config c49 = true := by decide +kernel
def c50 : Chart := ⟨[x4, x9, x19], [x8], ⟨(88, -5, -41, 34), 6⟩, [⟨(0, 0, 0, 1), 2⟩, ⟨(0, -1, 2, -4), 6⟩, ⟨(0, 2, -1, 2), 6⟩, ⟨(1, 0, 0, 0), 0⟩]⟩
theorem ok50 : valid config c50 = true := by decide +kernel
def c51 : Chart := ⟨[x4, x9, x14, x25], [x13], ⟨(29, 11, -49, 50), 6⟩, [⟨(0, 0, 0, -1), 2⟩, ⟨(1, -1, 0, 0), 2⟩, ⟨(-1, 2, -1, 2), 3⟩, ⟨(-2, -2, 1, -2), 6⟩]⟩
theorem ok51 : valid config c51 = true := by decide +kernel
def c52 : Chart := ⟨[x4, x9, x19, x25], [x22, x13], ⟨(37, -5, -41, 34), 6⟩, [⟨(0, 0, 0, 1), 2⟩, ⟨(-1, -1, 2, -4), 6⟩, ⟨(-1, 2, -1, 2), 6⟩, ⟨(1, 0, 0, 0), 2⟩]⟩
theorem ok52 : valid config c52 = true := by decide +kernel
def c53 : Chart := ⟨[x4, x14, x25, x30], [x28, x13], ⟨(2, 38, -49, 50), 6⟩, [⟨(0, 0, 0, 1), 2⟩, ⟨(-1, -1, 2, -4), 6⟩, ⟨(1, 7, -2, 4), 12⟩, ⟨(1, -1, 0, 0), 4⟩]⟩
theorem ok53 : valid config c53 = true := by decide +kernel
def c54 : Chart := ⟨[x4, x14, x30], [x17], ⟨(7, 65, -44, 56), 4⟩, [⟨(0, 0, 0, -1), 2⟩, ⟨(0, -1, 0, 0), 1⟩, ⟨(0, 4, -1, 2), 2⟩, ⟨(-1, -7, 2, -4), 0⟩]⟩
theorem ok54 : valid config c54 = true := by decide +kernel
def c55 : Chart := ⟨[x5, x6, x19, x20], [], ⟨(179, -67, 83, -13), 6⟩, [⟨(-3, 1, -2, 0), 2⟩, ⟨(4, -2, 4, 1), 3⟩, ⟨(-4, 2, -1, -1), 6⟩, ⟨(1, 0, 0, 0), 1⟩]⟩
theorem ok55 : valid config c55 = true := by decide +kernel
def c56 : Chart := ⟨[x5, x18, x19, x20], [], ⟨(211, -83, 115, -5), 6⟩, [⟨(1, 1, -2, -2), 6⟩, ⟨(4, -2, 4, 1), 3⟩, ⟨(-4, 2, -7, -1), 6⟩, ⟨(-1, 0, 0, 0), 1⟩]⟩
theorem ok56 : valid config c56 = true := by decide +kernel
def c57 : Chart := ⟨[x18, x19, x20, x31], [], ⟨(57, -41, 65, 25), 2⟩, [⟨(4, -2, 4, 1), 3⟩, ⟨(-4, 2, -7, -1), 6⟩, ⟨(-2, 1, -2, -2), 3⟩, ⟨(-1, -1, 2, 2), 6⟩]⟩
theorem ok57 : valid config c57 = true := by decide +kernel
def c58 : Chart := ⟨[x19, x20, x31, x32], [x21], ⟨(9, -17, 17, 13), 2⟩, [⟨(0, 0, -1, 0), 2⟩, ⟨(0, 0, 0, -1), 2⟩, ⟨(1, -1, 2, 1), 2⟩, ⟨(-4, 2, -4, -1), 6⟩]⟩
theorem ok58 : valid config c58 = true := by decide +kernel
def c59 : Chart := ⟨[x19, x20, x25, x32], [x24, x22], ⟨(3, -11, 5, 7), 2⟩, [⟨(-1, 1, 0, -1), 4⟩, ⟨(0, 0, 0, 1), 2⟩, ⟨(1, -1, 2, 1), 4⟩, ⟨(1, 1, -2, -2), 6⟩]⟩
theorem ok59 : valid config c59 = true := by decide +kernel
def c60 : Chart := ⟨[x20, x23, x25, x32], [x24], ⟨(0, -8, 5, 4), 2⟩, [⟨(-1, 1, 0, 0), 2⟩, ⟨(1, -1, 0, 1), 2⟩, ⟨(0, 0, 1, 0), 2⟩, ⟨(1, 1, -2, -2), 6⟩]⟩
theorem ok60 : valid config c60 = true := by decide +kernel
def c61 : Chart := ⟨[x23, x25, x32, x34], [x33, x24], ⟨(-3, -5, 5, 4), 2⟩, [⟨(0, 0, 0, 1), 2⟩, ⟨(0, 0, 1, 0), 2⟩, ⟨(-1, 5, -4, -4), 12⟩, ⟨(1, -1, 0, 0), 4⟩]⟩
theorem ok61 : valid config c61 = true := by decide +kernel
def tree : Tree :=
 (.fork x17 [(x0, x2, x15), (x1, x2, x16), (x2, x3, x16), (x3, x4, x16), (x5, x2, x24), (x6, x2, x25), (x7, x12, x13), (x8, x4, x25), (x9, x13, x14), (x10, x2, x27), (x11, x2, x28), (x12, x13, x16), (x13, x4, x28), (x15, x2, x30), (x16, x3, x30), (x18, x7, x25), (x19, x13, x22), (x20, x11, x25), (x21, x12, x25), (x22, x13, x25), (x23, x16, x24), (x24, x16, x25), (x25, x13, x28), (x26, x11, x30), (x27, x12, x30), (x28, x13, x30), (x29, x16, x30), (x31, x24, x25), (x32, x25, x27), (x33, x24, x30), (x34, x27, x30), (x35, x29, x30)]
 (.fork x8 [(x0, x2, x6), (x1, x2, x7), (x3, x4, x7), (x5, x6, x7), (x6, x2, x19), (x7, x3, x19), (x10, x2, x21), (x11, x2, x22), (x12, x7, x13), (x13, x4, x22), (x14, x9, x13), (x15, x2, x25), (x16, x12, x13), (x18, x7, x19), (x20, x11, x19), (x21, x12, x19), (x22, x13, x19), (x23, x11, x22), (x24, x7, x25), (x25, x13, x22), (x26, x11, x25), (x27, x12, x25), (x28, x13, x25), (x29, x16, x25), (x30, x13, x28), (x31, x19, x24), (x32, x22, x24), (x33, x24, x25), (x34, x25, x27), (x35, x24, x30)]
 (.fork x18 [(x0, x5, x6), (x1, x6, x6), (x2, x6, x7), (x3, x2, x19), (x4, x3, x19), (x6, x5, x19), (x7, x6, x19), (x9, x8, x19), (x10, x6, x20), (x11, x7, x20), (x12, x11, x19), (x13, x12, x19), (x14, x13, x19), (x15, x12, x20), (x16, x11, x22), (x21, x19, x20), (x22, x19, x21), (x23, x20, x21), (x24, x20, x22), (x25, x19, x24), (x26, x20, x24), (x27, x20, x25), (x28, x22, x24), (x29, x23, x25), (x30, x24, x25), (x32, x21, x31), (x33, x21, x32), (x34, x24, x32), (x35, x24, x33)]
 (.fork x5 [(x1, x0, x6), (x2, x1, x6), (x3, x2, x6), (x4, x2, x7), (x7, x6, x6), (x9, x2, x19), (x10, x0, x20), (x11, x1, x20), (x12, x2, x20), (x13, x2, x21), (x14, x2, x22), (x15, x1, x23), (x16, x2, x23), (x21, x6, x20), (x22, x7, x20), (x23, x10, x20), (x24, x11, x20), (x25, x12, x20), (x26, x10, x23), (x27, x11, x23), (x28, x12, x23), (x29, x15, x23), (x30, x2, x33), (x31, x20, x20), (x32, x20, x23), (x33, x23, x23), (x34, x23, x26), (x35, x10, x34)]
 (.fork x26 [(x1, x0, x27), (x2, x1, x27), (x3, x2, x27), (x4, x2, x28), (x6, x11, x23), (x7, x12, x23), (x9, x12, x25), (x10, x0, x33), (x11, x15, x23), (x12, x2, x33), (x13, x16, x24), (x14, x16, x25), (x15, x1, x34), (x16, x2, x34), (x19, x20, x25), (x20, x23, x23), (x21, x23, x24), (x22, x23, x25), (x24, x23, x27), (x25, x23, x28), (x27, x11, x34), (x28, x12, x34), (x29, x15, x34), (x30, x16, x34), (x31, x23, x32), (x32, x23, x33), (x33, x23, x34)]
 (.fork x31 [(x0, x10, x20), (x1, x11, x20), (x2, x12, x20), (x3, x11, x22), (x4, x7, x25), (x6, x20, x21), (x7, x20, x22), (x9, x19, x25), (x10, x20, x23), (x11, x20, x24), (x12, x20, x25), (x13, x22, x24), (x14, x22, x25), (x15, x23, x24), (x16, x23, x25), (x22, x19, x32), (x23, x20, x32), (x24, x21, x32), (x25, x22, x32), (x27, x24, x32), (x28, x25, x32), (x29, x24, x33), (x30, x25, x33), (x33, x32, x32), (x34, x32, x33), (x35, x32, x34)]
 (.fork x21 [(x0, x1, x20), (x1, x2, x20), (x3, x2, x22), (x4, x7, x13), (x6, x7, x20), (x7, x11, x19), (x9, x13, x19), (x10, x11, x20), (x11, x12, x20), (x12, x11, x22), (x13, x7, x25), (x14, x13, x22), (x15, x12, x23), (x16, x11, x25), (x22, x19, x24), (x23, x20, x24), (x24, x20, x25), (x25, x22, x24), (x27, x23, x25), (x28, x24, x25), (x29, x23, x28), (x30, x25, x27), (x33, x24, x32), (x34, x24, x33), (x35, x24, x34)]
 (.fork x3 [(x0, x1, x2), (x1, x2, x2), (x6, x2, x7), (x7, x2, x8), (x9, x4, x8), (x10, x2, x11), (x11, x2, x12), (x12, x2, x13), (x13, x4, x12), (x14, x4, x13), (x15, x2, x16), (x20, x2, x21), (x22, x7, x13), (x23, x2, x24), (x24, x2, x25), (x25, x12, x13), (x27, x2, x28), (x28, x13, x16), (x29, x2, x30), (x32, x11, x25), (x33, x16, x24), (x34, x11, x30), (x35, x16, x29)]
 (.fork x10 [(x1, x0, x11), (x2, x1, x11), (x4, x2, x12), (x6, x1, x20), (x7, x2, x20), (x9, x2, x22), (x11, x1, x23), (x12, x2, x23), (x13, x2, x24), (x14, x2, x25), (x15, x0, x27), (x16, x1, x27), (x19, x7, x20), (x22, x12, x20), (x24, x11, x23), (x25, x12, x23), (x27, x15, x23), (x28, x2, x33), (x29, x1, x34), (x30, x2, x34), (x32, x23, x23), (x33, x23, x26)]
 (.fork x6 [(x4, x2, x8), (x9, x3, x19), (x11, x2, x20), (x12, x2, x21), (x13, x2, x22), (x14, x7, x13), (x15, x2, x23), (x16, x2, x24), (x22, x11, x19), (x23, x11, x20), (x24, x12, x20), (x25, x11, x22), (x27, x12, x23), (x28, x11, x25), (x29, x2, x33), (x30, x16, x24), (x32, x20, x24), (x33, x23, x24), (x34, x23, x27), (x35, x11, x34)]
 (.fork x7 [(x0, x1, x6), (x1, x2, x6), (x9, x4, x19), (x11, x2, x21), (x12, x2, x22), (x14, x4, x22), (x15, x2, x24), (x16, x2, x25), (x22, x12, x19), (x23, x12, x20), (x24, x11, x22), (x27, x11, x25), (x28, x12, x25), (x29, x16, x24), (x30, x16, x25), (x32, x20, x25), (x33, x23, x25), (x34, x23, x28), (x35, x12, x34)]
 (.fork x9 [(x0, x2, x7), (x1, x2, x8), (x2, x4, x7), (x11, x7, x13), (x12, x4, x22), (x15, x12, x13), (x16, x4, x25), (x20, x12, x19), (x23, x7, x25), (x24, x13, x22), (x27, x13, x25), (x28, x14, x25), (x29, x13, x28), (x30, x14, x28), (x32, x22, x25), (x33, x25, x25), (x34, x25, x28), (x35, x25, x30)]
 (.fork x14 [(x0, x2, x12), (x1, x2, x13), (x2, x4, x12), (x11, x12, x13), (x12, x4, x25), (x15, x13, x16), (x16, x4, x28), (x19, x9, x22), (x20, x7, x25), (x22, x9, x25), (x23, x12, x25), (x24, x13, x25), (x27, x13, x28), (x29, x13, x30), (x32, x25, x25), (x33, x25, x28), (x34, x25, x30), (x35, x28, x30)]
 (.fork x15 [(x4, x3, x16), (x11, x1, x27), (x12, x2, x27), (x13, x2, x28), (x16, x2, x29), (x19, x11, x22), (x20, x11, x23), (x22, x11, x25), (x24, x2, x33), (x25, x16, x24), (x27, x2, x34), (x28, x11, x30), (x29, x2, x35), (x30, x16, x29), (x32, x23, x27), (x33, x11, x34)]
 (.fork x27 [(x4, x13, x16), (x11, x2, x33), (x12, x16, x24), (x13, x16, x25), (x16, x11, x30), (x19, x22, x24), (x20, x23, x24), (x22, x24, x25), (x24, x23, x28), (x28, x24, x30), (x29, x16, x34), (x32, x24, x33), (x33, x24, x34), (x35, x29, x34)]
 (.fork x28 [(x0, x1, x27), (x1, x2, x27), (x11, x16, x24), (x12, x16, x25), (x16, x12, x30), (x19, x22, x25), (x20, x23, x25), (x22, x25, x25), (x24, x25, x27), (x29, x27, x30), (x32, x25, x33), (x33, x25, x34), (x35, x30, x34)]
 (.fork x29 [(x4, x3, x30), (x11, x2, x34), (x12, x11, x30), (x13, x12, x30), (x19, x24, x25), (x20, x23, x27), (x22, x25, x27), (x23, x11, x34), (x24, x12, x34), (x25, x24, x30), (x32, x24, x34), (x33, x27, x34)]
 (.fork x35 [(x4, x16, x30), (x11, x15, x34), (x12, x16, x34), (x13, x27, x30), (x19, x25, x33), (x20, x23, x34), (x22, x25, x34), (x23, x26, x34), (x24, x27, x34), (x25, x28, x34), (x32, x33, x34), (x33, x34, x34)]
 (.fork x0 [(x2, x1, x1), (x4, x2, x2), (x12, x1, x11), (x13, x2, x11), (x16, x1, x15), (x19, x6, x6), (x22, x2, x20), (x24, x1, x23), (x25, x2, x23), (x30, x1, x29), (x32, x10, x23)]
 (.fork x1 [(x4, x2, x3), (x12, x2, x11), (x13, x2, x12), (x16, x2, x15), (x19, x6, x7), (x22, x2, x21), (x24, x2, x23), (x25, x2, x24), (x30, x2, x29), (x32, x11, x23), (x33, x15, x23)]
 (.fork x33 [(x4, x16, x25), (x11, x23, x27), (x12, x23, x28), (x13, x25, x27), (x16, x12, x34), (x19, x22, x32), (x20, x23, x32), (x22, x25, x32), (x30, x28, x34)]
 (.fork x16 [(x11, x2, x27), (x12, x2, x28), (x19, x7, x25), (x20, x12, x23), (x22, x12, x25), (x23, x2, x33), (x32, x23, x28)]
 (.fork x4 [(x11, x2, x13), (x20, x2, x22), (x23, x2, x25), (x24, x12, x13), (x32, x12, x25), (x34, x12, x30)]
 (.fork x13 [(x11, x2, x25), (x20, x11, x22), (x23, x11, x25), (x24, x12, x25), (x32, x24, x25), (x34, x24, x30)]
 (.fork x30 [(x19, x25, x25), (x20, x23, x28), (x22, x25, x28), (x23, x12, x34), (x32, x25, x34)]
 (.fork x12 [(x11, x2, x24), (x22, x7, x25), (x24, x11, x25), (x32, x23, x25)]
 (.fork x34 [(x19, x25, x32), (x20, x23, x33), (x22, x25, x33)]
 (.fork x11 [(x24, x12, x23), (x32, x23, x24)]
 (.fork x23 [(x19, x20, x22), (x22, x20, x25)]
 (.fork x2 [(x32, x12, x23)]
 (.leaf c59 [(x22, x19, x25), (x24, x23, x25)])
 (.leaf c43 [(x22, x19, x25), (x24, x23, x25)]))
 (.fork x2 [(x32, x12, x23)]
 (.leaf c60 [(x24, x23, x25)])
 (.leaf c44 [(x24, x23, x25)])))
 (.fork x23 [(x19, x20, x22), (x22, x20, x25)]
 (.leaf c32 [(x11, x2, x23), (x22, x19, x25)])
 (.leaf c33 [(x11, x2, x23)])))
 (.fork x11 [(x24, x12, x23), (x32, x23, x24)]
 (.fork x2 [(x32, x12, x23)]
 (.leaf c61 [(x24, x23, x25), (x33, x32, x34)])
 (.leaf c45 [(x24, x23, x25), (x33, x32, x34)]))
 (.leaf c34 [(x11, x2, x23)])))
 (.fork x19 [(x23, x20, x22), (x34, x25, x32)]
 (.fork x20 [(x34, x23, x33)]
 (.leaf c38 [(x12, x2, x25)])
 (.leaf c37 [(x12, x2, x25)]))
 (.leaf c36 [(x12, x2, x25)])))
 (.fork x11 [(x12, x2, x24), (x24, x12, x23)]
 (.fork x12 [(x24, x11, x25)]
 (.leaf c40 [(x16, x2, x30), (x24, x23, x25)])
 (.leaf c39 [(x12, x2, x25)]))
 (.leaf c35 [(x11, x2, x23)])))
 (.fork x22 [(x12, x7, x25), (x30, x25, x28)]
 (.fork x19 [(x30, x25, x25)]
 (.leaf c26 [(x12, x2, x25), (x13, x4, x25)])
 (.leaf c25 [(x12, x2, x25), (x13, x4, x25)]))
 (.leaf c28 [(x13, x4, x25), (x22, x19, x25)])))
 (.fork x22 [(x12, x7, x25), (x30, x25, x28)]
 (.fork x19 [(x30, x25, x25)]
 (.leaf c26 [(x12, x2, x25), (x13, x4, x25)])
 (.leaf c25 [(x12, x2, x25), (x13, x4, x25)]))
 (.leaf c28 [(x13, x4, x25), (x22, x19, x25)])))
 (.fork x4 [(x24, x12, x13), (x34, x12, x30)]
 (.fork x13 [(x24, x12, x25), (x34, x24, x30)]
 (.leaf c40 [(x16, x2, x30), (x24, x23, x25)])
 (.leaf c27 [(x13, x4, x25), (x16, x2, x30)]))
 (.leaf c27 [(x13, x4, x25), (x16, x2, x30)])))
 (.fork x2 [(x32, x12, x23)]
 (.leaf c61 [(x24, x23, x25), (x33, x32, x34)])
 (.leaf c45 [(x24, x23, x25), (x33, x32, x34)])))
 (.fork x20 [(x34, x23, x33)]
 (.leaf c16 [(x11, x2, x23)])
 (.leaf c15 [(x11, x2, x23)])))
 (.fork x33 [(x1, x15, x23), (x11, x23, x27), (x20, x23, x32)]
 (.fork x20 [(x34, x23, x33)]
 (.leaf c2 [(x11, x2, x23)])
 (.leaf c1 [(x11, x2, x23)]))
 (.leaf c12 [(x33, x32, x34)])))
 (.fork x0 [(x2, x1, x1), (x16, x1, x15), (x30, x1, x29)]
 (.fork x1 [(x16, x2, x15), (x30, x2, x29)]
 (.leaf c41 [(x16, x2, x30), (x29, x16, x35)])
 (.leaf c18 [(x15, x1, x29)]))
 (.leaf c4 [(x15, x1, x29)])))
 (.fork x0 [(x2, x1, x1), (x16, x1, x15), (x30, x1, x29)]
 (.fork x1 [(x16, x2, x15), (x30, x2, x29)]
 (.leaf c41 [(x16, x2, x30), (x29, x16, x35)])
 (.leaf c20 [(x29, x16, x35)]))
 (.leaf c6 [(x29, x16, x35)])))
 (.fork x23 [(x4, x2, x25), (x13, x11, x25), (x30, x12, x34)]
 (.fork x34 [(x4, x12, x30), (x13, x24, x30)]
 (.leaf c29 [(x13, x4, x25), (x28, x25, x30)])
 (.leaf c49 [(x28, x25, x30)]))
 (.leaf c47 [(x28, x25, x30)])))
 (.fork x0 [(x2, x1, x1), (x25, x2, x23), (x30, x1, x29)]
 (.fork x1 [(x25, x2, x24), (x30, x2, x29)]
 (.fork x23 [(x30, x12, x34)]
 (.leaf c48 [(x27, x12, x34)])
 (.leaf c46 [(x27, x12, x34)]))
 (.leaf c19 [(x27, x12, x34)]))
 (.leaf c5 [(x27, x12, x34)])))
 (.fork x0 [(x2, x1, x1)]
 (.fork x23 [(x35, x26, x34)]
 (.leaf c18 [(x15, x1, x29)])
 (.leaf c17 [(x15, x1, x29)]))
 (.fork x23 [(x35, x26, x34)]
 (.leaf c4 [(x15, x1, x29)])
 (.leaf c3 [(x15, x1, x29)]))))
 (.leaf c53 [(x13, x4, x25), (x28, x25, x30)]))
 (.fork x14 [(x19, x9, x22), (x22, x9, x25)]
 (.leaf c52 [(x13, x4, x25), (x22, x19, x25)])
 (.leaf c51 [(x13, x4, x25)])))
 (.fork x20 [(x4, x2, x22), (x13, x11, x22)]
 (.leaf c23 [(x7, x2, x19), (x13, x4, x25)])
 (.leaf c31 [(x7, x2, x19)])))
 (.fork x0 [(x2, x1, x1), (x7, x1, x6), (x19, x6, x6)]
 (.fork x1 [(x7, x2, x6), (x19, x6, x7)]
 (.leaf c30 [(x7, x2, x19)])
 (.leaf c14 []))
 (.leaf c0 [])))
 (.fork x20 [(x34, x23, x33), (x35, x23, x34)]
 (.fork x23 [(x35, x26, x34)]
 (.leaf c10 [(x10, x0, x23)])
 (.leaf c9 [(x10, x0, x23)]))
 (.leaf c8 [(x10, x0, x23)])))
 (.fork x19 [(x16, x7, x25), (x30, x25, x25)]
 (.leaf c21 [(x3, x2, x4), (x16, x2, x30)])
 (.leaf c22 [(x3, x2, x4)])))
 (.fork x2 [(x32, x12, x23)]
 (.leaf c58 [(x21, x20, x22)])
 (.leaf c42 [(x21, x20, x22)])))
 (.leaf c58 [(x21, x20, x22)]))
 (.fork x23 [(x35, x26, x34)]
 (.leaf c13 [(x26, x10, x34)])
 (.leaf c11 [(x26, x10, x34)])))
 (.fork x0 [(x19, x6, x6)]
 (.leaf c55 [])
 (.leaf c7 [])))
 (.fork x5 [(x31, x20, x20)]
 (.leaf c57 [])
 (.leaf c56 [])))
 (.fork x2 [(x9, x4, x7)]
 (.leaf c50 [(x8, x4, x19)])
 (.leaf c24 [(x8, x4, x19)])))
 (.leaf c54 [(x17, x4, x30)]))
theorem leaves : checkedLeaves config tree :=
  And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (ok59) (ok43)) (And.intro (ok60) (ok44))) (And.intro (ok32) (ok33))) (And.intro (And.intro (ok61) (ok45)) (ok34))) (And.intro (And.intro (ok38) (ok37)) (ok36))) (And.intro (And.intro (ok40) (ok39)) (ok35))) (And.intro (And.intro (ok26) (ok25)) (ok28))) (And.intro (And.intro (ok26) (ok25)) (ok28))) (And.intro (And.intro (ok40) (ok27)) (ok27))) (And.intro (ok61) (ok45))) (And.intro (ok16) (ok15))) (And.intro (And.intro (ok2) (ok1)) (ok12))) (And.intro (And.intro (ok41) (ok18)) (ok4))) (And.intro (And.intro (ok41) (ok20)) (ok6))) (And.intro (And.intro (ok29) (ok49)) (ok47))) (And.intro (And.intro (And.intro (ok48) (ok46)) (ok19)) (ok5))) (And.intro (And.intro (ok18) (ok17)) (And.intro (ok4) (ok3)))) (ok53)) (And.intro (ok52) (ok51))) (And.intro (ok23) (ok31))) (And.intro (And.intro (ok30) (ok14)) (ok0))) (And.intro (And.intro (ok10) (ok9)) (ok8))) (And.intro (ok21) (ok22))) (And.intro (ok58) (ok42))) (ok58)) (And.intro (ok13) (ok11))) (And.intro (ok55) (ok7))) (And.intro (ok57) (ok56))) (And.intro (ok50) (ok24))) (ok54)
theorem tree_ok : covers config config tree = true := by decide +kernel
theorem normal_min {s : M} (h : within s config) (hn : Normal config s) :
    Minimum config s := cover_sound leaves tree_ok h hn
#print axioms normal_min
end Seven.Comb
namespace Seven.Balanced
def x0 : L := ((0, 0, 0, 6), 41)
def x1 : L := ((0, 0, 1, 5), 43)
def x2 : L := ((0, 0, 2, 4), 44)
def x3 : L := ((0, 0, 3, 3), 44)
def x4 : L := ((0, 0, 4, 2), 43)
def x5 : L := ((0, 2, 0, 4), 1)
def x6 : L := ((0, 2, 1, 3), 14)
def x7 : L := ((0, 2, 2, 2), 18)
def x8 : L := ((0, 2, 3, 1), 33)
def x9 : L := ((0, 2, 4, 0), 36)
def x10 : L := ((1, 1, 1, 3), 36)
def x11 : L := ((1, 1, 2, 2), 21)
def x12 : L := ((1, 1, 3, 1), 37)
def x13 : L := ((2, 0, 1, 3), 19)
def x14 : L := ((2, 0, 2, 2), 27)
def x15 : L := ((2, 0, 3, 1), 25)
def x16 : L := ((0, 4, 2, 0), 32)
def x17 : L := ((1, 3, 0, 2), 24)
def x18 : L := ((1, 3, 1, 1), 29)
def x19 : L := ((1, 3, 2, 0), 29)
def x20 : L := ((2, 2, 0, 2), 43)
def x21 : L := ((2, 2, 1, 1), 23)
def x22 : L := ((2, 2, 2, 0), 20)
def x23 : L := ((3, 1, 0, 2), 16)
def x24 : L := ((3, 1, 1, 1), 19)
def x25 : L := ((3, 1, 2, 0), 20)
def x26 : L := ((4, 0, 2, 0), 6)
def x27 : L := ((2, 4, 0, 0), 41)
def x28 : L := ((3, 3, 0, 0), 53)
def x29 : L := ((4, 2, 0, 0), 37)
def x30 : L := ((5, 1, 0, 0), 54)
def x31 : L := ((6, 0, 0, 0), 32)
def config : List L := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31]
def c0 : Chart := ⟨[x0, x4, x5, x13], [x11, x1], ⟨(53, 158, -88, -82), 12⟩, [⟨(-5, -8, -2, 4), 24⟩, ⟨(-1, 0, 2, 0), 8⟩, ⟨(0, 1, 0, 0), 2⟩, ⟨(1, 0, 0, 0), 2⟩]⟩
theorem ok0 : valid config c0 = true := by decide +kernel
def c1 : Chart := ⟨[x0, x5, x13, x23], [x1], ⟨(-31, 79, 71, -41), 6⟩, [⟨(0, 2, 3, -1), 6⟩, ⟨(1, -3, -2, 0), 6⟩, ⟨(0, 0, -1, 0), 1⟩, ⟨(-1, 0, 2, 0), 3⟩]⟩
theorem ok1 : valid config c1 = true := by decide +kernel
def c2 : Chart := ⟨[x0, x13, x23, x31], [x1], ⟨(-32, 82, 73, -41), 6⟩, [⟨(0, -2, -3, 1), 6⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -3, -2, 0), 6⟩]⟩
theorem ok2 : valid config c2 = true := by decide +kernel
def c3 : Chart := ⟨[x0, x4, x5, x13], [x11, x2], ⟨(53, 158, -88, -82), 12⟩, [⟨(-5, -8, -2, 4), 24⟩, ⟨(-1, 0, 2, 0), 8⟩, ⟨(0, 1, 0, 0), 2⟩, ⟨(1, 0, 0, 0), 2⟩]⟩
theorem ok3 : valid config c3 = true := by decide +kernel
def c4 : Chart := ⟨[x0, x13, x31], [x2], ⟨(-32, 184, 73, -41), 6⟩, [⟨(0, 0, 3, -1), 6⟩, ⟨(0, 0, -1, 0), 1⟩, ⟨(-1, 0, 2, 0), 6⟩, ⟨(0, -1, 0, 0), 0⟩]⟩
theorem ok4 : valid config c4 = true := by decide +kernel
def c5 : Chart := ⟨[x0, x4, x5, x13], [x11, x3], ⟨(53, 158, -88, -82), 12⟩, [⟨(-5, -8, -2, 4), 24⟩, ⟨(-1, 0, 2, 0), 8⟩, ⟨(0, 1, 0, 0), 2⟩, ⟨(1, 0, 0, 0), 2⟩]⟩
theorem ok5 : valid config c5 = true := by decide +kernel
def c6 : Chart := ⟨[x0, x5, x13, x23], [x10], ⟨(-31, 79, 71, -41), 6⟩, [⟨(0, 2, 3, -1), 6⟩, ⟨(1, -3, -2, 0), 6⟩, ⟨(0, 0, -1, 0), 1⟩, ⟨(-1, 0, 2, 0), 3⟩]⟩
theorem ok6 : valid config c6 = true := by decide +kernel
def c7 : Chart := ⟨[x0, x5], [x17], ⟨(115, 553, 139, -287), 42⟩, [⟨(0, -2, 0, 1), 6⟩, ⟨(0, 1, 0, 0), 2⟩, ⟨(1, 0, 0, 0), 0⟩, ⟨(0, 0, 1, 0), 0⟩]⟩
theorem ok7 : valid config c7 = true := by decide +kernel
def c8 : Chart := ⟨[x0, x5], [x20], ⟨(115, 553, 139, -287), 42⟩, [⟨(0, -2, 0, 1), 6⟩, ⟨(0, 1, 0, 0), 2⟩, ⟨(1, 0, 0, 0), 0⟩, ⟨(0, 0, 1, 0), 0⟩]⟩
theorem ok8 : valid config c8 = true := by decide +kernel
def c9 : Chart := ⟨[x0, x5, x23], [x29], ⟨(-31, 79, 105, -41), 6⟩, [⟨(0, -2, 0, 1), 6⟩, ⟨(-1, 3, 0, 0), 6⟩, ⟨(1, 0, 0, 0), 3⟩, ⟨(0, 0, 1, 0), 0⟩]⟩
theorem ok9 : valid config c9 = true := by decide +kernel
def c10 : Chart := ⟨[x0, x5, x23], [x30], ⟨(-31, 79, 105, -41), 6⟩, [⟨(0, -2, 0, 1), 6⟩, ⟨(-1, 3, 0, 0), 6⟩, ⟨(1, 0, 0, 0), 3⟩, ⟨(0, 0, 1, 0), 0⟩]⟩
theorem ok10 : valid config c10 = true := by decide +kernel
def c11 : Chart := ⟨[x0, x13, x23, x31], [x10], ⟨(-32, 82, 73, -41), 6⟩, [⟨(0, -2, -3, 1), 6⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -3, -2, 0), 6⟩]⟩
theorem ok11 : valid config c11 = true := by decide +kernel
def c12 : Chart := ⟨[x0, x23, x31], [x29], ⟨(-32, 82, 175, -41), 6⟩, [⟨(0, -2, 0, 1), 6⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -3, 0, 0), 6⟩, ⟨(0, 0, 1, 0), 0⟩]⟩
theorem ok12 : valid config c12 = true := by decide +kernel
def c13 : Chart := ⟨[x0, x23, x31], [x30], ⟨(-32, 82, 175, -41), 6⟩, [⟨(0, -2, 0, 1), 6⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -3, 0, 0), 6⟩, ⟨(0, 0, 1, 0), 0⟩]⟩
theorem ok13 : valid config c13 = true := by decide +kernel
def c14 : Chart := ⟨[x4, x5, x13, x26], [x15, x11, x3], ⟨(61, 244, -194, -128), 24⟩, [⟨(-1, 0, 2, 0), 8⟩, ⟨(0, 1, 0, 0), 2⟩, ⟨(1, -8, -2, 4), 12⟩, ⟨(5, 8, 2, -4), 24⟩]⟩
theorem ok14 : valid config c14 = true := by decide +kernel
def c15 : Chart := ⟨[x4, x5, x7, x26], [x15, x11, x6], ⟨(7, 5, -20, -3), 2⟩, [⟨(1, 4, -2, -2), 12⟩, ⟨(-1, 2, 2, -4), 12⟩, ⟨(1, -8, -2, 4), 12⟩, ⟨(-1, 0, 0, 0), 4⟩]⟩
theorem ok15 : valid config c15 = true := by decide +kernel
def c16 : Chart := ⟨[x4, x7, x9, x26], [x15, x11, x6], ⟨(43, 28, -122, -14), 12⟩, [⟨(1, 4, -2, -2), 12⟩, ⟨(-1, -4, 2, -4), 12⟩, ⟨(1, -2, -2, 4), 12⟩, ⟨(-1, 0, 0, 0), 4⟩]⟩
theorem ok16 : valid config c16 = true := by decide +kernel
def c17 : Chart := ⟨[x4, x9, x26], [x15, x11, x8], ⟨(10, 16, -26, 9), 2⟩, [⟨(0, 0, 0, -1), 2⟩, ⟨(0, -1, 0, 0), 2⟩, ⟨(0, 2, -1, 2), 2⟩, ⟨(-1, -4, 2, -4), 0⟩]⟩
theorem ok17 : valid config c17 = true := by decide +kernel
def c18 : Chart := ⟨[x4, x9, x26], [x15, x12], ⟨(10, 16, -26, 9), 2⟩, [⟨(0, 0, 0, -1), 2⟩, ⟨(0, -1, 0, 0), 2⟩, ⟨(0, 2, -1, 2), 2⟩, ⟨(-1, -4, 2, -4), 0⟩]⟩
theorem ok18 : valid config c18 = true := by decide +kernel
def c19 : Chart := ⟨[x5, x7, x16, x26], [x22, x19, x6], ⟨(10, -29, -38, 13), 6⟩, [⟨(1, 1, -2, 1), 6⟩, ⟨(-2, -2, 4, 1), 6⟩, ⟨(1, 4, -2, -2), 12⟩, ⟨(1, 0, 0, 0), 4⟩]⟩
theorem ok19 : valid config c19 = true := by decide +kernel
def c20 : Chart := ⟨[x5, x7, x26], [x25, x6], ⟨(31, -14, -98, 4), 12⟩, [⟨(0, 1, 0, -1), 2⟩, ⟨(0, -2, 0, 1), 2⟩, ⟨(0, 2, -1, -1), 2⟩, ⟨(-1, -4, 2, 2), 0⟩]⟩
theorem ok20 : valid config c20 = true := by decide +kernel
def c21 : Chart := ⟨[x5, x13, x26], [x14, x11], ⟨(29, 671, -256, -352), 66⟩, [⟨(0, 1, 0, 0), 2⟩, ⟨(0, -2, 0, 1), 3⟩, ⟨(0, 2, 3, -1), 6⟩, ⟨(1, 0, -2, 0), 0⟩]⟩
theorem ok21 : valid config c21 = true := by decide +kernel
def c22 : Chart := ⟨[x5, x13, x23, x26], [x24], ⟨(-31, 61, 44, -32), 6⟩, [⟨(1, -3, -2, 0), 6⟩, ⟨(0, 2, 0, -1), 3⟩, ⟨(-1, 0, 2, 0), 3⟩, ⟨(0, -2, -3, 1), 6⟩]⟩
theorem ok22 : valid config c22 = true := by decide +kernel
def c23 : Chart := ⟨[x5, x13, x23, x26], [x25], ⟨(-31, 61, 44, -32), 6⟩, [⟨(1, -3, -2, 0), 6⟩, ⟨(0, 2, 0, -1), 3⟩, ⟨(-1, 0, 2, 0), 3⟩, ⟨(0, -2, -3, 1), 6⟩]⟩
theorem ok23 : valid config c23 = true := by decide +kernel
def c24 : Chart := ⟨[x5, x16, x26, x27], [x22, x18, x17], ⟨(-10, -36, 8, 17), 4⟩, [⟨(0, 0, 0, -1), 4⟩, ⟨(4, -2, -8, 1), 24⟩, ⟨(-4, 2, -4, -1), 24⟩, ⟨(-2, -2, 4, 1), 12⟩]⟩
theorem ok24 : valid config c24 = true := by decide +kernel
def c25 : Chart := ⟨[x5, x16, x26, x27], [x22, x19, x17], ⟨(-10, -36, 8, 17), 4⟩, [⟨(0, 0, 0, -1), 4⟩, ⟨(4, -2, -8, 1), 24⟩, ⟨(-4, 2, -4, -1), 24⟩, ⟨(-2, -2, 4, 1), 12⟩]⟩
theorem ok25 : valid config c25 = true := by decide +kernel
def c26 : Chart := ⟨[x5, x16, x26, x27], [x22, x21, x17], ⟨(-10, -36, 8, 17), 4⟩, [⟨(0, 0, 0, -1), 4⟩, ⟨(4, -2, -8, 1), 24⟩, ⟨(-4, 2, -4, -1), 24⟩, ⟨(-2, -2, 4, 1), 12⟩]⟩
theorem ok26 : valid config c26 = true := by decide +kernel
def c27 : Chart := ⟨[x5, x26, x27], [x24, x17], ⟨(-46, -100, 56, 47), 12⟩, [⟨(0, 0, 0, 1), 4⟩, ⟨(0, 0, 1, 0), 2⟩, ⟨(0, 2, 0, -1), 8⟩, ⟨(4, -2, -8, 1), 0⟩]⟩
theorem ok27 : valid config c27 = true := by decide +kernel
def c28 : Chart := ⟨[x5, x26, x27], [x25, x17], ⟨(-46, -100, 56, 47), 12⟩, [⟨(0, 0, 0, 1), 4⟩, ⟨(0, 0, 1, 0), 2⟩, ⟨(0, 2, 0, -1), 8⟩, ⟨(4, -2, -8, 1), 0⟩]⟩
theorem ok28 : valid config c28 = true := by decide +kernel
def c29 : Chart := ⟨[x5, x27], [x28, x17], ⟨(-8, -78, 77, 37), 8⟩, [⟨(0, 0, 0, 1), 4⟩, ⟨(0, 2, 0, -1), 8⟩, ⟨(4, -2, 0, 1), 0⟩, ⟨(0, 0, 1, 0), 0⟩]⟩
theorem ok29 : valid config c29 = true := by decide +kernel
def c30 : Chart := ⟨[x5, x23, x26, x27], [x29, x21], ⟨(-62, -92, 88, 43), 12⟩, [⟨(-4, 2, 8, 5), 24⟩, ⟨(4, -2, -8, 1), 12⟩, ⟨(0, 0, 1, 0), 2⟩, ⟨(0, 2, 0, -1), 8⟩]⟩
theorem ok30 : valid config c30 = true := by decide +kernel
def c31 : Chart := ⟨[x5, x23, x26, x27], [x29, x24], ⟨(-62, -92, 88, 43), 12⟩, [⟨(-4, 2, 8, 5), 24⟩, ⟨(4, -2, -8, 1), 12⟩, ⟨(0, 0, 1, 0), 2⟩, ⟨(0, 2, 0, -1), 8⟩]⟩
theorem ok31 : valid config c31 = true := by decide +kernel
def c32 : Chart := ⟨[x5, x23, x26, x27], [x29, x25], ⟨(-62, -92, 88, 43), 12⟩, [⟨(-4, 2, 8, 5), 24⟩, ⟨(4, -2, -8, 1), 12⟩, ⟨(0, 0, 1, 0), 2⟩, ⟨(0, 2, 0, -1), 8⟩]⟩
theorem ok32 : valid config c32 = true := by decide +kernel
def c33 : Chart := ⟨[x5, x23, x27], [x29, x28], ⟨(-62, -92, 139, 43), 12⟩, [⟨(4, -2, 0, -5), 24⟩, ⟨(-4, 2, 0, -1), 12⟩, ⟨(0, -2, 0, 1), 8⟩, ⟨(0, 0, -1, 0), 0⟩]⟩
theorem ok33 : valid config c33 = true := by decide +kernel
def c34 : Chart := ⟨[x7, x9, x16, x26], [x22, x19, x6], ⟨(11, -28, -40, 14), 6⟩, [⟨(0, 0, 0, 1), 2⟩, ⟨(-1, -1, 2, -1), 6⟩, ⟨(1, 4, -2, -2), 12⟩, ⟨(1, 0, 0, 0), 4⟩]⟩
theorem ok34 : valid config c34 = true := by decide +kernel
def c35 : Chart := ⟨[x7, x9, x26], [x25, x6], ⟨(3, 0, -9, 0), 1⟩, [⟨(0, 0, 0, -1), 2⟩, ⟨(0, -1, 0, 1), 2⟩, ⟨(0, 2, -1, -1), 2⟩, ⟨(-1, -4, 2, 2), 0⟩]⟩
theorem ok35 : valid config c35 = true := by decide +kernel
def c36 : Chart := ⟨[x9, x16, x26], [x22, x19, x8], ⟨(11, -28, -40, 65), 6⟩, [⟨(1, 1, -2, 0), 6⟩, ⟨(-1, -4, 2, 0), 12⟩, ⟨(-1, 0, 0, 0), 4⟩, ⟨(0, 0, 0, -1), 0⟩]⟩
theorem ok36 : valid config c36 = true := by decide +kernel
def c37 : Chart := ⟨[x9, x26], [x25, x8], ⟨(71, 68, -196, 119), 18⟩, [⟨(0, 1, 0, 0), 2⟩, ⟨(0, -2, 1, 0), 2⟩, ⟨(1, 4, -2, 0), 0⟩, ⟨(0, 0, 0, 1), 0⟩]⟩
theorem ok37 : valid config c37 = true := by decide +kernel
def c38 : Chart := ⟨[x13, x26, x31], [x14], ⟨(-16, 83, 23, -16), 3⟩, [⟨(0, 0, 0, -1), 3⟩, ⟨(0, 0, -3, 1), 6⟩, ⟨(-1, 0, 2, 0), 6⟩, ⟨(0, -1, 0, 0), 0⟩]⟩
theorem ok38 : valid config c38 = true := by decide +kernel
def c39 : Chart := ⟨[x13, x26, x31], [x15], ⟨(-16, 83, 23, -16), 3⟩, [⟨(0, 0, 0, -1), 3⟩, ⟨(0, 0, -3, 1), 6⟩, ⟨(-1, 0, 2, 0), 6⟩, ⟨(0, -1, 0, 0), 0⟩]⟩
theorem ok39 : valid config c39 = true := by decide +kernel
def c40 : Chart := ⟨[x13, x23, x26, x31], [x24], ⟨(-16, 32, 23, -16), 3⟩, [⟨(0, 2, 0, -1), 3⟩, ⟨(0, -1, 0, 0), 1⟩, ⟨(0, -2, -3, 1), 6⟩, ⟨(-1, 3, 2, 0), 6⟩]⟩
theorem ok40 : valid config c40 = true := by decide +kernel
def c41 : Chart := ⟨[x13, x23, x26, x31], [x25], ⟨(-16, 32, 23, -16), 3⟩, [⟨(0, 2, 0, -1), 3⟩, ⟨(0, -1, 0, 0), 1⟩, ⟨(0, -2, -3, 1), 6⟩, ⟨(-1, 3, 2, 0), 6⟩]⟩
theorem ok41 : valid config c41 = true := by decide +kernel
def c42 : Chart := ⟨[x23, x26, x27, x31], [x29, x21], ⟨(-128, -182, 184, 91), 24⟩, [⟨(0, 0, 0, 1), 2⟩, ⟨(0, 0, 1, 0), 2⟩, ⟨(0, 2, 0, -1), 8⟩, ⟨(4, -2, -8, -5), 24⟩]⟩
theorem ok42 : valid config c42 = true := by decide +kernel
def c43 : Chart := ⟨[x23, x26, x27, x31], [x29, x24], ⟨(-128, -182, 184, 91), 24⟩, [⟨(0, 0, 0, 1), 2⟩, ⟨(0, 0, 1, 0), 2⟩, ⟨(0, 2, 0, -1), 8⟩, ⟨(4, -2, -8, -5), 24⟩]⟩
theorem ok43 : valid config c43 = true := by decide +kernel
def c44 : Chart := ⟨[x23, x26, x27, x31], [x29, x25], ⟨(-128, -182, 184, 91), 24⟩, [⟨(0, 0, 0, 1), 2⟩, ⟨(0, 0, 1, 0), 2⟩, ⟨(0, 2, 0, -1), 8⟩, ⟨(4, -2, -8, -5), 24⟩]⟩
theorem ok44 : valid config c44 = true := by decide +kernel
def c45 : Chart := ⟨[x23, x27, x31], [x29, x28], ⟨(-128, -182, 235, 91), 24⟩, [⟨(0, 0, 0, 1), 2⟩, ⟨(0, 2, 0, -1), 8⟩, ⟨(4, -2, 0, -5), 24⟩, ⟨(0, 0, 1, 0), 0⟩]⟩
theorem ok45 : valid config c45 = true := by decide +kernel
def tree : Tree :=
 (.fork x20 [(x1, x5, x13), (x2, x5, x14), (x3, x5, x15), (x4, x6, x15), (x6, x5, x21), (x7, x5, x22), (x8, x6, x22), (x9, x7, x22), (x10, x5, x24), (x11, x5, x25), (x12, x6, x25), (x13, x10, x23), (x14, x5, x26), (x15, x6, x26), (x16, x17, x19), (x17, x5, x28), (x18, x17, x21), (x19, x17, x22), (x21, x17, x24), (x22, x17, x25), (x23, x5, x30), (x24, x21, x23), (x25, x17, x26), (x26, x23, x25), (x27, x17, x28), (x28, x23, x27), (x29, x23, x28), (x30, x23, x29), (x31, x23, x30)]
 (.fork x12 [(x0, x1, x11), (x1, x2, x11), (x2, x3, x11), (x3, x4, x11), (x5, x6, x11), (x6, x7, x11), (x7, x8, x11), (x8, x9, x11), (x10, x6, x15), (x11, x7, x15), (x13, x11, x14), (x14, x11, x15), (x16, x8, x19), (x17, x6, x22), (x18, x7, x22), (x19, x8, x22), (x21, x7, x25), (x22, x8, x25), (x23, x6, x26), (x24, x7, x26), (x25, x8, x26), (x27, x18, x22), (x28, x21, x22), (x29, x18, x26), (x30, x21, x26), (x31, x24, x26)]
 (.fork x30 [(x1, x13, x23), (x2, x13, x24), (x3, x13, x25), (x4, x11, x26), (x6, x21, x23), (x7, x17, x26), (x8, x18, x26), (x9, x19, x26), (x10, x23, x24), (x11, x23, x25), (x13, x10, x31), (x14, x23, x26), (x15, x24, x26), (x16, x25, x27), (x17, x23, x28), (x18, x21, x29), (x19, x26, x27), (x21, x24, x29), (x22, x25, x29), (x24, x21, x31), (x25, x26, x29), (x26, x25, x31), (x27, x28, x29), (x28, x27, x31), (x29, x28, x31)]
 (.fork x10 [(x1, x0, x11), (x2, x1, x11), (x3, x2, x11), (x4, x3, x11), (x6, x5, x11), (x7, x6, x11), (x8, x7, x11), (x9, x8, x11), (x11, x5, x15), (x14, x11, x13), (x15, x11, x14), (x16, x6, x19), (x17, x5, x21), (x18, x5, x22), (x19, x6, x22), (x21, x5, x25), (x22, x6, x25), (x24, x5, x26), (x25, x6, x26), (x26, x13, x25), (x27, x17, x21), (x28, x17, x24), (x29, x21, x23)]
 (.fork x14 [(x0, x1, x13), (x1, x2, x13), (x2, x3, x13), (x3, x4, x13), (x4, x3, x15), (x6, x5, x15), (x7, x6, x15), (x8, x7, x15), (x9, x8, x15), (x15, x3, x26), (x16, x7, x22), (x17, x5, x25), (x18, x6, x25), (x19, x7, x25), (x21, x6, x26), (x22, x7, x26), (x23, x13, x24), (x24, x13, x25), (x25, x11, x26), (x27, x17, x25), (x28, x17, x26), (x29, x23, x25)]
 (.fork x2 [(x1, x0, x3), (x3, x1, x4), (x6, x3, x5), (x7, x4, x5), (x8, x4, x6), (x9, x4, x7), (x15, x4, x13), (x16, x7, x7), (x17, x5, x11), (x18, x6, x11), (x19, x7, x11), (x21, x5, x15), (x22, x6, x15), (x23, x10, x13), (x24, x11, x13), (x25, x11, x14), (x26, x13, x15), (x27, x5, x22), (x28, x5, x25), (x29, x5, x26)]
 (.fork x18 [(x0, x5, x10), (x1, x5, x11), (x3, x7, x11), (x4, x8, x11), (x6, x5, x19), (x7, x6, x19), (x8, x7, x19), (x9, x8, x19), (x11, x6, x22), (x13, x5, x25), (x15, x7, x25), (x19, x16, x21), (x21, x17, x22), (x23, x17, x24), (x24, x17, x25), (x25, x21, x22), (x28, x21, x27), (x29, x24, x27), (x31, x24, x29)]
 (.fork x28 [(x0, x5, x23), (x1, x5, x24), (x3, x6, x25), (x4, x7, x25), (x6, x17, x21), (x7, x17, x22), (x8, x18, x22), (x9, x19, x22), (x11, x17, x25), (x13, x21, x23), (x15, x18, x26), (x16, x19, x27), (x19, x22, x27), (x21, x24, x27), (x22, x25, x27), (x24, x21, x29), (x25, x26, x27), (x26, x25, x29)]
 (.fork x1 [(x3, x0, x4), (x6, x2, x5), (x7, x3, x5), (x8, x4, x5), (x9, x4, x6), (x15, x3, x13), (x16, x6, x7), (x17, x5, x10), (x19, x6, x11), (x21, x5, x14), (x22, x5, x15), (x24, x10, x13), (x25, x11, x13), (x26, x13, x14), (x27, x5, x21), (x29, x10, x23)]
 (.fork x3 [(x6, x4, x5), (x7, x4, x6), (x8, x4, x7), (x9, x4, x8), (x16, x6, x9), (x17, x6, x11), (x19, x8, x11), (x21, x6, x15), (x22, x7, x15), (x23, x11, x13), (x24, x11, x14), (x25, x11, x15), (x27, x6, x22), (x29, x6, x26), (x31, x13, x26)]
 (.fork x0 [(x6, x1, x5), (x7, x2, x5), (x8, x3, x5), (x9, x4, x5), (x15, x2, x13), (x16, x5, x7), (x19, x5, x11), (x21, x5, x13), (x22, x5, x14), (x24, x1, x23), (x25, x10, x13), (x26, x13, x13), (x27, x5, x20)]
 (.fork x24 [(x4, x11, x15), (x6, x5, x25), (x7, x6, x25), (x8, x7, x25), (x9, x8, x25), (x11, x6, x26), (x15, x11, x26), (x16, x18, x22), (x19, x21, x22), (x21, x17, x26), (x22, x18, x26), (x25, x21, x26)]
 (.fork x29 [(x4, x7, x26), (x6, x17, x24), (x7, x17, x25), (x8, x21, x22), (x9, x16, x26), (x11, x17, x26), (x13, x23, x24), (x15, x21, x26), (x16, x22, x27), (x17, x23, x27), (x19, x25, x27), (x22, x26, x27)]
 (.fork x23 [(x4, x11, x14), (x6, x5, x24), (x7, x5, x25), (x8, x6, x25), (x9, x7, x25), (x11, x5, x26), (x15, x13, x25), (x16, x17, x22), (x17, x5, x29), (x19, x17, x25), (x22, x17, x26)]
 (.fork x31 [(x4, x14, x26), (x5, x23, x23), (x6, x23, x24), (x7, x23, x25), (x8, x21, x26), (x9, x22, x26), (x11, x23, x26), (x16, x26, x27), (x17, x23, x29), (x19, x25, x29), (x22, x26, x29)]
 (.fork x13 [(x6, x5, x14), (x7, x5, x15), (x8, x6, x15), (x9, x7, x15), (x16, x6, x22), (x17, x5, x24), (x19, x6, x25), (x21, x5, x26), (x22, x6, x26), (x27, x17, x24)]
 (.fork x21 [(x4, x7, x15), (x6, x5, x22), (x7, x6, x22), (x8, x7, x22), (x9, x8, x22), (x11, x6, x25), (x15, x7, x26), (x19, x18, x22), (x25, x18, x26)]
 (.fork x17 [(x4, x7, x11), (x6, x5, x18), (x7, x5, x19), (x8, x6, x19), (x9, x7, x19), (x11, x5, x22), (x15, x6, x25)]
 (.fork x27 [(x4, x7, x22), (x6, x17, x18), (x7, x17, x19), (x8, x16, x21), (x9, x16, x22), (x11, x17, x22), (x15, x21, x22)]
 (.fork x25 [(x4, x12, x15), (x11, x7, x26), (x15, x12, x26), (x16, x19, x22), (x19, x16, x26), (x22, x19, x26)]
 (.fork x4 [(x16, x7, x9), (x19, x9, x11), (x22, x8, x15)]
 (.fork x8 [(x5, x6, x7), (x6, x7, x7), (x7, x6, x9)]
 (.fork x11 [(x16, x7, x19), (x19, x7, x22), (x22, x7, x25)]
 (.fork x15 [(x16, x8, x22), (x19, x8, x25), (x22, x8, x26)]
 (.fork x5 [(x9, x7, x7)]
 (.leaf c34 [(x6, x5, x7), (x19, x16, x22), (x22, x16, x26)])
 (.leaf c19 [(x6, x5, x7), (x19, x16, x22), (x22, x16, x26)]))
 (.fork x5 [(x9, x7, x7)]
 (.leaf c16 [(x6, x5, x7), (x11, x6, x15), (x15, x4, x26)])
 (.leaf c15 [(x6, x5, x7), (x11, x6, x15), (x15, x4, x26)])))
 (.fork x5 [(x9, x7, x7)]
 (.leaf c16 [(x6, x5, x7), (x11, x6, x15), (x15, x4, x26)])
 (.leaf c15 [(x6, x5, x7), (x11, x6, x15), (x15, x4, x26)])))
 (.fork x11 [(x16, x7, x19), (x19, x7, x22), (x22, x7, x25)]
 (.fork x15 [(x16, x8, x22), (x19, x8, x25), (x22, x8, x26)]
 (.leaf c36 [(x8, x7, x9), (x19, x16, x22), (x22, x16, x26)])
 (.leaf c17 [(x8, x7, x9), (x11, x6, x15), (x15, x4, x26)]))
 (.leaf c17 [(x8, x7, x9), (x11, x6, x15), (x15, x4, x26)])))
 (.fork x8 [(x5, x6, x7), (x6, x7, x7), (x7, x6, x9)]
 (.fork x5 [(x9, x7, x7)]
 (.leaf c16 [(x6, x5, x7), (x11, x6, x15), (x15, x4, x26)])
 (.leaf c15 [(x6, x5, x7), (x11, x6, x15), (x15, x4, x26)]))
 (.leaf c17 [(x8, x7, x9), (x11, x6, x15), (x15, x4, x26)])))
 (.fork x8 [(x5, x6, x7), (x6, x7, x7), (x7, x6, x9)]
 (.fork x5 [(x9, x7, x7)]
 (.leaf c35 [(x6, x5, x7), (x25, x22, x26)])
 (.leaf c20 [(x6, x5, x7), (x25, x22, x26)]))
 (.leaf c37 [(x8, x7, x9), (x25, x22, x26)])))
 (.fork x25 [(x16, x19, x22), (x19, x16, x26), (x22, x19, x26)]
 (.leaf c25 [(x17, x5, x27), (x19, x16, x22), (x22, x16, x26)])
 (.leaf c28 [(x17, x5, x27), (x25, x22, x26)])))
 (.fork x25 [(x16, x19, x22), (x19, x16, x26), (x22, x19, x26)]
 (.leaf c25 [(x17, x5, x27), (x19, x16, x22), (x22, x16, x26)])
 (.leaf c28 [(x17, x5, x27), (x25, x22, x26)])))
 (.leaf c26 [(x17, x5, x27), (x21, x17, x25), (x22, x16, x26)]))
 (.fork x25 [(x4, x12, x15), (x11, x7, x26), (x15, x12, x26)]
 (.leaf c14 [(x3, x2, x4), (x11, x6, x15), (x15, x4, x26)])
 (.leaf c23 [(x25, x22, x26)])))
 (.fork x15 [(x21, x7, x26), (x25, x12, x26), (x27, x21, x22)]
 (.fork x13 [(x21, x5, x26), (x27, x17, x24)]
 (.fork x21 [(x25, x18, x26)]
 (.leaf c44 [(x25, x22, x26), (x29, x27, x31)])
 (.leaf c42 [(x21, x17, x25), (x29, x27, x31)]))
 (.leaf c41 [(x25, x22, x26)]))
 (.leaf c39 [(x15, x4, x26)])))
 (.fork x13 [(x21, x5, x26), (x27, x17, x24)]
 (.fork x5 [(x31, x23, x23)]
 (.fork x21 [(x25, x18, x26)]
 (.leaf c44 [(x25, x22, x26), (x29, x27, x31)])
 (.leaf c42 [(x21, x17, x25), (x29, x27, x31)]))
 (.fork x21 [(x25, x18, x26)]
 (.leaf c32 [(x25, x22, x26), (x29, x27, x31)])
 (.leaf c30 [(x21, x17, x25), (x29, x27, x31)])))
 (.fork x5 [(x31, x23, x23)]
 (.leaf c41 [(x25, x22, x26)])
 (.leaf c23 [(x25, x22, x26)]))))
 (.fork x5 [(x31, x23, x23)]
 (.fork x21 [(x25, x18, x26)]
 (.leaf c44 [(x25, x22, x26), (x29, x27, x31)])
 (.leaf c42 [(x21, x17, x25), (x29, x27, x31)]))
 (.fork x21 [(x25, x18, x26)]
 (.leaf c32 [(x25, x22, x26), (x29, x27, x31)])
 (.leaf c30 [(x21, x17, x25), (x29, x27, x31)]))))
 (.fork x17 [(x13, x5, x24), (x23, x5, x29), (x29, x23, x27), (x31, x23, x29)]
 (.fork x13 [(x27, x17, x24), (x29, x23, x24)]
 (.fork x5 [(x31, x23, x23)]
 (.leaf c43 [(x24, x23, x25), (x29, x27, x31)])
 (.leaf c31 [(x24, x23, x25), (x29, x27, x31)]))
 (.fork x5 [(x31, x23, x23)]
 (.leaf c40 [(x24, x23, x25)])
 (.leaf c22 [(x24, x23, x25)])))
 (.leaf c27 [(x17, x5, x27), (x24, x23, x25)])))
 (.fork x17 [(x4, x7, x11), (x11, x5, x22), (x13, x5, x24), (x23, x5, x29), (x29, x23, x27), (x31, x23, x29)]
 (.fork x4 [(x23, x11, x14), (x29, x7, x26), (x31, x14, x26)]
 (.fork x11 [(x23, x5, x26), (x29, x17, x26), (x31, x23, x26)]
 (.fork x5 [(x31, x23, x23)]
 (.fork x13 [(x29, x23, x24)]
 (.leaf c12 [(x29, x27, x31)])
 (.leaf c2 [(x1, x0, x2)]))
 (.fork x13 [(x29, x23, x24)]
 (.leaf c9 [(x29, x27, x31)])
 (.leaf c1 [(x1, x0, x2)])))
 (.leaf c0 [(x1, x0, x2), (x11, x6, x15)]))
 (.leaf c0 [(x1, x0, x2), (x11, x6, x15)]))
 (.leaf c7 [(x17, x5, x27)])))
 (.fork x0 [(x15, x2, x13), (x26, x13, x13)]
 (.leaf c14 [(x3, x2, x4), (x11, x6, x15), (x15, x4, x26)])
 (.leaf c5 [(x3, x2, x4), (x11, x6, x15)])))
 (.fork x31 [(x4, x14, x26), (x5, x23, x23), (x11, x23, x26)]
 (.fork x23 [(x4, x11, x14), (x11, x5, x26)]
 (.leaf c0 [(x1, x0, x2), (x11, x6, x15)])
 (.leaf c1 [(x1, x0, x2)]))
 (.leaf c2 [(x1, x0, x2)])))
 (.fork x17 [(x23, x5, x29), (x29, x23, x27), (x31, x23, x29)]
 (.fork x5 [(x31, x23, x23)]
 (.leaf c45 [(x28, x27, x29), (x29, x27, x31)])
 (.leaf c33 [(x28, x27, x29), (x29, x27, x31)]))
 (.leaf c29 [(x17, x5, x27), (x28, x27, x29)])))
 (.leaf c24 [(x17, x5, x27), (x18, x17, x19), (x22, x16, x26)]))
 (.fork x31 [(x4, x14, x26), (x5, x23, x23), (x11, x23, x26)]
 (.leaf c3 [(x2, x0, x4), (x11, x6, x15)])
 (.leaf c4 [(x2, x0, x4)])))
 (.fork x31 [(x5, x23, x23), (x11, x23, x26)]
 (.leaf c21 [(x11, x6, x15), (x14, x13, x15)])
 (.leaf c38 [(x14, x13, x15)])))
 (.fork x5 [(x31, x23, x23)]
 (.leaf c11 [(x10, x5, x14)])
 (.leaf c6 [(x10, x5, x14)])))
 (.fork x5 [(x31, x23, x23)]
 (.leaf c13 [(x30, x29, x31)])
 (.leaf c10 [(x30, x29, x31)])))
 (.leaf c18 [(x12, x8, x15), (x15, x4, x26)]))
 (.leaf c8 [(x20, x5, x29)]))
theorem leaves : checkedLeaves config tree :=
  And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (ok34) (ok19)) (And.intro (ok16) (ok15))) (And.intro (ok16) (ok15))) (And.intro (And.intro (ok36) (ok17)) (ok17))) (And.intro (And.intro (ok16) (ok15)) (ok17))) (And.intro (And.intro (ok35) (ok20)) (ok37))) (And.intro (ok25) (ok28))) (And.intro (ok25) (ok28))) (ok26)) (And.intro (ok14) (ok23))) (And.intro (And.intro (And.intro (ok44) (ok42)) (ok41)) (ok39))) (And.intro (And.intro (And.intro (ok44) (ok42)) (And.intro (ok32) (ok30))) (And.intro (ok41) (ok23)))) (And.intro (And.intro (ok44) (ok42)) (And.intro (ok32) (ok30)))) (And.intro (And.intro (And.intro (ok43) (ok31)) (And.intro (ok40) (ok22))) (ok27))) (And.intro (And.intro (And.intro (And.intro (And.intro (ok12) (ok2)) (And.intro (ok9) (ok1))) (ok0)) (ok0)) (ok7))) (And.intro (ok14) (ok5))) (And.intro (And.intro (ok0) (ok1)) (ok2))) (And.intro (And.intro (ok45) (ok33)) (ok29))) (ok24)) (And.intro (ok3) (ok4))) (And.intro (ok21) (ok38))) (And.intro (ok11) (ok6))) (And.intro (ok13) (ok10))) (ok18)) (ok8)
theorem tree_ok : covers config config tree = true := by decide +kernel
theorem normal_min {s : M} (h : within s config) (hn : Normal config s) :
    Minimum config s := cover_sound leaves tree_ok h hn
#print axioms normal_min
end Seven.Balanced
