import Cover
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
noncomputable section
namespace Nine.Comb
def x0 : L := ((0, 0, 0, 8), 70)
def x1 : L := ((0, 0, 1, 7), 53)
def x2 : L := ((0, 0, 2, 6), 35)
def x3 : L := ((0, 0, 3, 5), 32)
def x4 : L := ((0, 0, 4, 4), 48)
def x5 : L := ((0, 0, 5, 3), 105)
def x6 : L := ((0, 2, 0, 6), 80)
def x7 : L := ((0, 2, 1, 5), 46)
def x8 : L := ((0, 2, 2, 4), 33)
def x9 : L := ((0, 2, 3, 3), 36)
def x10 : L := ((0, 2, 4, 2), 48)
def x11 : L := ((0, 2, 5, 1), 68)
def x12 : L := ((1, 1, 0, 6), 55)
def x13 : L := ((1, 1, 1, 5), 25)
def x14 : L := ((1, 1, 2, 4), 16)
def x15 : L := ((1, 1, 3, 3), 11)
def x16 : L := ((1, 1, 4, 2), 21)
def x17 : L := ((1, 1, 5, 1), 77)
def x18 : L := ((2, 0, 1, 5), 16)
def x19 : L := ((2, 0, 2, 4), 9)
def x20 : L := ((2, 0, 3, 3), 1)
def x21 : L := ((2, 0, 4, 2), 49)
def x22 : L := ((0, 4, 1, 3), 104)
def x23 : L := ((0, 4, 2, 2), 55)
def x24 : L := ((0, 4, 3, 1), 53)
def x25 : L := ((0, 4, 4, 0), 67)
def x26 : L := ((1, 3, 0, 4), 57)
def x27 : L := ((1, 3, 1, 3), 34)
def x28 : L := ((1, 3, 2, 2), 24)
def x29 : L := ((1, 3, 3, 1), 24)
def x30 : L := ((1, 3, 4, 0), 50)
def x31 : L := ((2, 2, 0, 4), 33)
def x32 : L := ((2, 2, 1, 3), 21)
def x33 : L := ((2, 2, 2, 2), 11)
def x34 : L := ((2, 2, 3, 1), 10)
def x35 : L := ((2, 2, 4, 0), 29)
def x36 : L := ((3, 1, 0, 4), 25)
def x37 : L := ((3, 1, 1, 3), 16)
def x38 : L := ((3, 1, 2, 2), 5)
def x39 : L := ((3, 1, 3, 1), 6)
def x40 : L := ((3, 1, 4, 0), 58)
def x41 : L := ((4, 0, 1, 3), 55)
def x42 : L := ((4, 0, 2, 2), 6)
def x43 : L := ((4, 0, 3, 1), 33)
def x44 : L := ((1, 5, 1, 1), 77)
def x45 : L := ((1, 5, 2, 0), 94)
def x46 : L := ((2, 4, 0, 2), 50)
def x47 : L := ((2, 4, 1, 1), 18)
def x48 : L := ((2, 4, 2, 0), 14)
def x49 : L := ((3, 3, 0, 2), 35)
def x50 : L := ((3, 3, 1, 1), 4)
def x51 : L := ((3, 3, 2, 0), 2)
def x52 : L := ((4, 2, 0, 2), 44)
def x53 : L := ((4, 2, 1, 1), 3)
def x54 : L := ((4, 2, 2, 0), 21)
def x55 : L := ((5, 1, 0, 2), 109)
def x56 : L := ((5, 1, 1, 1), 18)
def x57 : L := ((5, 1, 2, 0), 47)
def x58 : L := ((6, 0, 1, 1), 61)
def x59 : L := ((6, 0, 2, 0), 118)
def x60 : L := ((3, 5, 0, 0), 36)
def x61 : L := ((4, 4, 0, 0), 17)
def x62 : L := ((5, 3, 0, 0), 13)
def x63 : L := ((6, 2, 0, 0), 36)
def x64 : L := ((7, 1, 0, 0), 76)
def x65 : L := ((8, 0, 0, 0), 103)
def config : List L := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65]
def c0 : Chart := ⟨[x0, x2, x7, x13], [x1], ⟨(62, -22, 35, -35), 4⟩, [⟨(-1, -1, -3, 1), 8⟩, ⟨(-1, -1, 2, 0), 4⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(1, 0, 0, 0), 1⟩]⟩
theorem ok0 : valid config c0 = true := by decide +kernel
def c1 : Chart := ⟨[x0, x2, x13, x18], [x1], ⟨(38, 2, 35, -35), 4⟩, [⟨(-1, -1, -3, 1), 8⟩, ⟨(-1, -1, 2, 0), 4⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -1, 0, 0), 2⟩]⟩
theorem ok1 : valid config c1 = true := by decide +kernel
def c2 : Chart := ⟨[x0, x18, x65], [x1], ⟨(-103, 423, 428, -70), 8⟩, [⟨(0, 0, 5, -1), 8⟩, ⟨(0, 0, -1, 0), 1⟩, ⟨(-1, 0, 2, 0), 8⟩, ⟨(0, -1, 0, 0), 0⟩]⟩
theorem ok2 : valid config c2 = true := by decide +kernel
def c3 : Chart := ⟨[x0, x6, x7, x26], [], ⟨(77, -55, 101, -35), 4⟩, [⟨(-5, 3, -1, -1), 8⟩, ⟨(3, -1, 2, 0), 2⟩, ⟨(0, 0, -1, 0), 1⟩, ⟨(-1, 0, 0, 0), 1⟩]⟩
theorem ok3 : valid config c3 = true := by decide +kernel
def c4 : Chart := ⟨[x0, x7, x13, x31], [x12], ⟨(44, -40, 71, -35), 4⟩, [⟨(1, 1, 3, -1), 8⟩, ⟨(1, -1, 0, 0), 2⟩, ⟨(-1, 1, -2, 0), 2⟩, ⟨(-1, -1, 2, 0), 4⟩]⟩
theorem ok4 : valid config c4 = true := by decide +kernel
def c5 : Chart := ⟨[x0, x7, x26, x31], [x12], ⟨(50, -46, 83, -35), 4⟩, [⟨(-1, -1, -3, 1), 8⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(-1, 1, -2, 0), 2⟩, ⟨(3, -1, 2, 0), 4⟩]⟩
theorem ok5 : valid config c5 = true := by decide +kernel
def c6 : Chart := ⟨[x0, x13, x18, x31], [x12], ⟨(20, -16, 71, -35), 4⟩, [⟨(1, 1, 3, -1), 8⟩, ⟨(1, -1, -2, 0), 2⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(-1, -1, 2, 0), 4⟩]⟩
theorem ok6 : valid config c6 = true := by decide +kernel
def c7 : Chart := ⟨[x0, x18, x31, x36], [x12], ⟨(18, -14, 75, -35), 4⟩, [⟨(-1, -1, -3, 1), 8⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(-1, 3, 2, 0), 4⟩, ⟨(1, -1, -2, 0), 2⟩]⟩
theorem ok7 : valid config c7 = true := by decide +kernel
def c8 : Chart := ⟨[x0, x18, x36, x65], [x12], ⟨(-103, 389, 428, -70), 8⟩, [⟨(0, -4, -5, 1), 8⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -3, -2, 0), 8⟩]⟩
theorem ok8 : valid config c8 = true := by decide +kernel
def c9 : Chart := ⟨[x0, x36, x65], [x64, x12], ⟨(-103, 389, 462, -70), 8⟩, [⟨(0, -4, 0, 1), 8⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -3, 0, 0), 8⟩, ⟨(0, 0, 1, 0), 0⟩]⟩
theorem ok9 : valid config c9 = true := by decide +kernel
def c10 : Chart := ⟨[x0, x18, x36, x65], [x41], ⟨(-103, 389, 428, -70), 8⟩, [⟨(0, -4, -5, 1), 8⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -3, -2, 0), 8⟩]⟩
theorem ok10 : valid config c10 = true := by decide +kernel
def c11 : Chart := ⟨[x0, x18, x36, x65], [x58], ⟨(-103, 389, 428, -70), 8⟩, [⟨(0, -4, -5, 1), 8⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -3, -2, 0), 8⟩]⟩
theorem ok11 : valid config c11 = true := by decide +kernel
def c12 : Chart := ⟨[x0, x65], [x55], ⟨(-103, 423, 462, -70), 8⟩, [⟨(0, 0, 0, -1), 8⟩, ⟨(-1, 0, 0, 0), 8⟩, ⟨(0, -1, 0, 0), 0⟩, ⟨(0, 0, -1, 0), 0⟩]⟩
theorem ok12 : valid config c12 = true := by decide +kernel
def c13 : Chart := ⟨[x2, x3, x8, x15], [], ⟨(119, -33, -17, -41), 8⟩, [⟨(7, -1, -5, 3), 8⟩, ⟨(-5, -1, 3, -1), 4⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(1, 0, 0, 0), 1⟩]⟩
theorem ok13 : valid config c13 = true := by decide +kernel
def c14 : Chart := ⟨[x2, x3, x15, x20], [], ⟨(83, 3, -17, -41), 8⟩, [⟨(3, 3, -5, 3), 8⟩, ⟨(-3, -3, 3, -1), 4⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -1, 0, 0), 2⟩]⟩
theorem ok14 : valid config c14 = true := by decide +kernel
def c15 : Chart := ⟨[x2, x7, x8, x13], [], ⟨(115, -53, 43, -61), 8⟩, [⟨(3, 3, -1, -1), 8⟩, ⟨(3, -1, 3, -1), 4⟩, ⟨(-1, -1, -3, 1), 4⟩, ⟨(-1, 0, 0, 0), 1⟩]⟩
theorem ok15 : valid config c15 = true := by decide +kernel
def c16 : Chart := ⟨[x2, x8, x13, x14], [], ⟨(91, -45, 19, -53), 8⟩, [⟨(-3, -3, 1, 1), 8⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(1, 1, -3, 1), 4⟩, ⟨(3, -1, 3, -1), 4⟩]⟩
theorem ok16 : valid config c16 = true := by decide +kernel
def c17 : Chart := ⟨[x2, x8, x14, x15], [], ⟨(99, -37, -5, -45), 8⟩, [⟨(-3, -3, 1, 1), 8⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(5, 1, -3, 1), 4⟩, ⟨(-1, -1, 3, -1), 4⟩]⟩
theorem ok17 : valid config c17 = true := by decide +kernel
def c18 : Chart := ⟨[x2, x13, x14, x18], [], ⟨(59, -13, 19, -53), 8⟩, [⟨(3, 3, -1, -1), 8⟩, ⟨(1, -3, 3, -1), 4⟩, ⟨(-1, -1, -3, 1), 4⟩, ⟨(-1, 1, 0, 0), 2⟩]⟩
theorem ok18 : valid config c18 = true := by decide +kernel
def c19 : Chart := ⟨[x2, x14, x15, x20], [], ⟨(71, -9, -5, -45), 8⟩, [⟨(3, 3, -1, -1), 8⟩, ⟨(-3, -3, 3, -1), 4⟩, ⟨(3, -1, -3, 1), 4⟩, ⟨(-1, 1, 0, 0), 2⟩]⟩
theorem ok19 : valid config c19 = true := by decide +kernel
def c20 : Chart := ⟨[x2, x14, x18, x20], [x19], ⟨(28, -2, 5, -25), 4⟩, [⟨(-3, -3, 1, 1), 8⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(3, -1, -3, 1), 8⟩, ⟨(1, -3, 3, -1), 8⟩]⟩
theorem ok20 : valid config c20 = true := by decide +kernel
def c21 : Chart := ⟨[x3, x4, x10, x16], [], ⟨(29, 2, -14, 2), 1⟩, [⟨(1, 1, -1, 1), 2⟩, ⟨(-7, -7, 5, -3), 8⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(1, 0, 0, 0), 1⟩]⟩
theorem ok21 : valid config c21 = true := by decide +kernel
def c22 : Chart := ⟨[x3, x4, x16, x20], [], ⟨(35, 27, -28, 4), 2⟩, [⟨(0, 2, -1, 1), 2⟩, ⟨(-3, -11, 5, -3), 8⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -1, 0, 0), 2⟩]⟩
theorem ok22 : valid config c22 = true := by decide +kernel
def c23 : Chart := ⟨[x3, x8, x9, x15], [], ⟨(161, -39, -47, -23), 8⟩, [⟨(3, 3, -1, -1), 8⟩, ⟨(-3, -3, 5, -3), 8⟩, ⟨(7, -1, -5, 3), 8⟩, ⟨(-1, 0, 0, 0), 1⟩]⟩
theorem ok23 : valid config c23 = true := by decide +kernel
def c24 : Chart := ⟨[x3, x9, x10, x16], [], ⟨(51, -3, -23, 1), 2⟩, [⟨(3, 3, -1, -1), 8⟩, ⟨(-7, -7, 5, -3), 8⟩, ⟨(11, 3, -5, 3), 8⟩, ⟨(-1, 0, 0, 0), 1⟩]⟩
theorem ok24 : valid config c24 = true := by decide +kernel
def c25 : Chart := ⟨[x3, x9, x15, x16], [], ⟨(91, -9, -41, -1), 4⟩, [⟨(-3, -3, 1, 1), 8⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(11, 3, -5, 3), 8⟩, ⟨(-3, -3, 5, -3), 8⟩]⟩
theorem ok25 : valid config c25 = true := by decide +kernel
def c26 : Chart := ⟨[x3, x15, x16, x20], [], ⟨(61, 21, -41, -1), 4⟩, [⟨(3, 3, -1, -1), 8⟩, ⟨(-3, -11, 5, -3), 8⟩, ⟨(3, 3, -5, 3), 8⟩, ⟨(-1, 1, 0, 0), 2⟩]⟩
theorem ok26 : valid config c26 = true := by decide +kernel
def c27 : Chart := ⟨[x4, x5, x11, x17], [], ⟨(64, 82, -69, 45), 2⟩, [⟨(5, 5, -3, 5), 8⟩, ⟨(-2, -2, 1, -1), 2⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(1, 0, 0, 0), 1⟩]⟩
theorem ok27 : valid config c27 = true := by decide +kernel
def c28 : Chart := ⟨[x4, x5, x17, x21], [], ⟨(44, 102, -69, 45), 2⟩, [⟨(1, 9, -3, 5), 8⟩, ⟨(-1, -3, 1, -1), 2⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -1, 0, 0), 2⟩]⟩
theorem ok28 : valid config c28 = true := by decide +kernel
def c29 : Chart := ⟨[x4, x10, x11, x16], [], ⟨(31, 4, -16, 4), 1⟩, [⟨(3, 3, -1, -1), 8⟩, ⟨(0, -2, 1, -1), 2⟩, ⟨(1, 1, -1, 1), 2⟩, ⟨(-1, 0, 0, 0), 1⟩]⟩
theorem ok29 : valid config c29 = true := by decide +kernel
def c30 : Chart := ⟨[x4, x11, x16, x17], [], ⟨(31, 40, -34, 22), 1⟩, [⟨(-3, -3, 1, 1), 8⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(2, 2, -1, 1), 2⟩, ⟨(0, -2, 1, -1), 2⟩]⟩
theorem ok30 : valid config c30 = true := by decide +kernel
def c31 : Chart := ⟨[x4, x16, x17, x21], [], ⟨(43, 99, -68, 44), 2⟩, [⟨(3, 3, -1, -1), 8⟩, ⟨(-1, -3, 1, -1), 2⟩, ⟨(1, 1, -1, 1), 2⟩, ⟨(-1, 1, 0, 0), 2⟩]⟩
theorem ok31 : valid config c31 = true := by decide +kernel
def c32 : Chart := ⟨[x4, x16, x20, x21], [], ⟨(35, 91, -60, 36), 2⟩, [⟨(-3, -3, 1, 1), 8⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, 1, -1, 1), 2⟩, ⟨(0, -2, 1, -1), 2⟩]⟩
theorem ok32 : valid config c32 = true := by decide +kernel
def c33 : Chart := ⟨[x6, x7, x23, x26], [], ⟨(319, -209, 235, -37), 8⟩, [⟨(-3, 1, -2, 0), 2⟩, ⟨(5, -3, 5, 1), 4⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(1, 0, 0, 0), 1⟩]⟩
theorem ok33 : valid config c33 = true := by decide +kernel
def c34 : Chart := ⟨[x6, x22, x23, x44], [], ⟨(501, -299, 385, -7), 8⟩, [⟨(-3, 1, -1, -1), 4⟩, ⟨(9, -3, 5, 1), 4⟩, ⟨(-5, 3, -9, -1), 8⟩, ⟨(-1, 0, 0, 0), 1⟩]⟩
theorem ok34 : valid config c34 = true := by decide +kernel
def c35 : Chart := ⟨[x6, x23, x26, x44], [], ⟨(429, -275, 345, -15), 8⟩, [⟨(3, -1, 2, 0), 2⟩, ⟨(-5, 3, -9, -1), 8⟩, ⟨(-9, 3, -5, -1), 4⟩, ⟨(5, -3, 5, 1), 4⟩]⟩
theorem ok35 : valid config c35 = true := by decide +kernel
def c36 : Chart := ⟨[x7, x8, x13, x47], [x27], ⟨(22, -20, 13, -13), 2⟩, [⟨(9, -7, 13, -3), 16⟩, ⟨(1, 1, -7, 1), 8⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(-3, -3, 1, 1), 16⟩]⟩
theorem ok36 : valid config c36 = true := by decide +kernel
def c37 : Chart := ⟨[x7, x8, x23, x47], [x27], ⟨(163, -125, 67, -37), 8⟩, [⟨(-1, 1, -3, 1), 4⟩, ⟨(1, -1, 2, 0), 2⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(1, 0, 0, 0), 2⟩]⟩
theorem ok37 : valid config c37 = true := by decide +kernel
def c38 : Chart := ⟨[x7, x13, x31, x47], [x27], ⟨(79, -89, 115, -61), 8⟩, [⟨(5, -3, 3, -1), 8⟩, ⟨(-1, 1, -2, 0), 2⟩, ⟨(-1, -1, 7, -1), 8⟩, ⟨(-1, -1, -3, 1), 8⟩]⟩
theorem ok38 : valid config c38 = true := by decide +kernel
def c39 : Chart := ⟨[x7, x23, x26, x47], [x27], ⟨(211, -173, 163, -37), 8⟩, [⟨(2, -2, 3, 1), 4⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(-1, 1, -2, 0), 2⟩, ⟨(3, -1, 2, 0), 4⟩]⟩
theorem ok39 : valid config c39 = true := by decide +kernel
def c40 : Chart := ⟨[x7, x26, x31, x47], [x27], ⟨(91, -101, 139, -61), 8⟩, [⟨(-1, -1, 5, 1), 8⟩, ⟨(-1, 1, -2, 0), 2⟩, ⟨(5, -3, 1, 1), 8⟩, ⟨(1, 1, 3, -1), 8⟩]⟩
theorem ok40 : valid config c40 = true := by decide +kernel
def c41 : Chart := ⟨[x8, x9, x15, x29], [], ⟨(67, -33, -19, -7), 4⟩, [⟨(-3, -3, 5, -3), 8⟩, ⟨(5, 1, -3, 1), 4⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(-3, -3, 1, 1), 8⟩]⟩
theorem ok41 : valid config c41 = true := by decide +kernel
def c42 : Chart := ⟨[x8, x9, x24, x29], [], ⟨(77, -39, -17, -5), 4⟩, [⟨(3, 3, -5, 3), 8⟩, ⟨(-5, -5, 7, -1), 8⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(1, 0, 0, 0), 1⟩]⟩
theorem ok42 : valid config c42 = true := by decide +kernel
def c43 : Chart := ⟨[x8, x13, x14, x47], [x28], ⟨(35, -33, 13, -23), 4⟩, [⟨(-11, 5, 1, 1), 16⟩, ⟨(1, 1, -11, 5), 16⟩, ⟨(9, -7, 13, -3), 16⟩, ⟨(3, 3, -1, -1), 16⟩]⟩
theorem ok43 : valid config c43 = true := by decide +kernel
def c44 : Chart := ⟨[x8, x14, x15, x47], [x28], ⟨(18, -16, 1, -9), 2⟩, [⟨(-11, 5, 1, 1), 16⟩, ⟨(11, -5, -9, 7), 16⟩, ⟨(-1, -1, 11, -5), 16⟩, ⟨(3, 3, -1, -1), 16⟩]⟩
theorem ok44 : valid config c44 = true := by decide +kernel
def c45 : Chart := ⟨[x8, x15, x29, x48], [x28], ⟨(109, -71, -23, -19), 8⟩, [⟨(-1, 1, -1, 1), 4⟩, ⟨(5, -3, 1, 1), 8⟩, ⟨(-7, 1, 5, -3), 8⟩, ⟨(5, 1, -3, 1), 8⟩]⟩
theorem ok45 : valid config c45 = true := by decide +kernel
def c46 : Chart := ⟨[x8, x15, x47, x48], [x28], ⟨(155, -133, -1, -65), 16⟩, [⟨(11, -5, -1, -1), 16⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(-7, 1, 5, -3), 8⟩, ⟨(11, -5, -9, 7), 16⟩]⟩
theorem ok46 : valid config c46 = true := by decide +kernel
def c47 : Chart := ⟨[x8, x23, x24, x48], [x28], ⟨(149, -103, 1, -15), 8⟩, [⟨(-1, 1, -1, -1), 4⟩, ⟨(3, -5, 7, -1), 8⟩, ⟨(1, 1, -3, 1), 4⟩, ⟨(-1, 0, 0, 0), 2⟩]⟩
theorem ok47 : valid config c47 = true := by decide +kernel
def c48 : Chart := ⟨[x8, x23, x47, x48], [x28], ⟨(145, -107, 13, -19), 8⟩, [⟨(1, -1, 1, 1), 4⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(1, 1, -3, 1), 4⟩, ⟨(1, -1, 3, -1), 4⟩]⟩
theorem ok48 : valid config c48 = true := by decide +kernel
def c49 : Chart := ⟨[x8, x24, x29, x48], [x28], ⟨(283, -181, -33, -25), 16⟩, [⟨(-1, -1, 3, -5), 16⟩, ⟨(5, -3, 1, 1), 8⟩, ⟨(-3, 5, -7, 1), 8⟩, ⟨(-5, -5, 7, -1), 16⟩]⟩
theorem ok49 : valid config c49 = true := by decide +kernel
def c50 : Chart := ⟨[x9, x10, x16, x29], [], ⟨(171, -45, -81, 15), 8⟩, [⟨(-1, -1, 3, -5), 8⟩, ⟨(2, 0, -1, 1), 2⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(-3, -3, 1, 1), 8⟩]⟩
theorem ok50 : valid config c50 = true := by decide +kernel
def c51 : Chart := ⟨[x9, x10, x24, x29], [], ⟨(181, -51, -79, 17), 8⟩, [⟨(1, 1, -3, 5), 8⟩, ⟨(-3, -3, 5, -3), 8⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(1, 0, 0, 0), 1⟩]⟩
theorem ok51 : valid config c51 = true := by decide +kernel
def c52 : Chart := ⟨[x9, x15, x16, x29], [], ⟨(155, -45, -73, 7), 8⟩, [⟨(-7, 1, 1, 1), 8⟩, ⟨(2, 0, -1, 1), 2⟩, ⟨(-3, -3, 5, -3), 8⟩, ⟨(3, 3, -1, -1), 8⟩]⟩
theorem ok52 : valid config c52 = true := by decide +kernel
def c53 : Chart := ⟨[x10, x11, x16, x25], [], ⟨(191, -25, -109, 51), 8⟩, [⟨(3, -1, 1, -3), 4⟩, ⟨(1, 1, -1, 1), 2⟩, ⟨(-1, 0, 0, 0), 1⟩, ⟨(-3, -3, 1, 1), 8⟩]⟩
theorem ok53 : valid config c53 = true := by decide +kernel
def c54 : Chart := ⟨[x10, x16, x25, x29], [], ⟨(175, -41, -93, 35), 8⟩, [⟨(-3, 1, -1, 3), 4⟩, ⟨(1, -1, 1, -1), 2⟩, ⟨(-1, -1, 3, -5), 8⟩, ⟨(1, 1, -1, 1), 2⟩]⟩
theorem ok54 : valid config c54 = true := by decide +kernel
end Nine.Comb
