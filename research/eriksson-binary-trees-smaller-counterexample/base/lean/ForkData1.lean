import Cover
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
noncomputable section
namespace Nine.Fork
def x0 : L := ((0, 0, 0, 8), 85)
def x1 : L := ((0, 0, 1, 7), 78)
def x2 : L := ((0, 0, 2, 6), 69)
def x3 : L := ((0, 0, 3, 5), 89)
def x4 : L := ((0, 0, 4, 4), 97)
def x5 : L := ((0, 0, 5, 3), 121)
def x6 : L := ((0, 2, 0, 6), 80)
def x7 : L := ((0, 2, 1, 5), 72)
def x8 : L := ((0, 2, 2, 4), 62)
def x9 : L := ((0, 2, 3, 3), 77)
def x10 : L := ((0, 2, 4, 2), 83)
def x11 : L := ((0, 2, 5, 1), 105)
def x12 : L := ((0, 2, 6, 0), 125)
def x13 : L := ((1, 1, 0, 6), 68)
def x14 : L := ((1, 1, 1, 5), 47)
def x15 : L := ((1, 1, 2, 4), 36)
def x16 : L := ((1, 1, 3, 3), 34)
def x17 : L := ((1, 1, 4, 2), 50)
def x18 : L := ((2, 0, 1, 5), 59)
def x19 : L := ((2, 0, 2, 4), 47)
def x20 : L := ((2, 0, 3, 3), 9)
def x21 : L := ((2, 0, 4, 2), 4)
def x22 : L := ((0, 4, 1, 3), 98)
def x23 : L := ((0, 4, 2, 2), 82)
def x24 : L := ((0, 4, 3, 1), 107)
def x25 : L := ((1, 3, 0, 4), 55)
def x26 : L := ((1, 3, 1, 3), 45)
def x27 : L := ((1, 3, 2, 2), 32)
def x28 : L := ((1, 3, 3, 1), 44)
def x29 : L := ((1, 3, 4, 0), 52)
def x30 : L := ((2, 2, 0, 4), 47)
def x31 : L := ((2, 2, 1, 3), 31)
def x32 : L := ((2, 2, 2, 2), 1)
def x33 : L := ((2, 2, 3, 1), 8)
def x34 : L := ((2, 2, 4, 0), 25)
def x35 : L := ((3, 1, 1, 3), 40)
def x36 : L := ((3, 1, 2, 2), 6)
def x37 : L := ((3, 1, 3, 1), 5)
def x38 : L := ((3, 1, 4, 0), 116)
def x39 : L := ((4, 0, 2, 2), 14)
def x40 : L := ((4, 0, 3, 1), 30)
def x41 : L := ((0, 6, 2, 0), 100)
def x42 : L := ((1, 5, 2, 0), 61)
def x43 : L := ((2, 4, 0, 2), 32)
def x44 : L := ((2, 4, 1, 1), 34)
def x45 : L := ((2, 4, 2, 0), 19)
def x46 : L := ((3, 3, 0, 2), 33)
def x47 : L := ((3, 3, 1, 1), 23)
def x48 : L := ((3, 3, 2, 0), 6)
def x49 : L := ((4, 2, 0, 2), 47)
def x50 : L := ((4, 2, 1, 1), 40)
def x51 : L := ((4, 2, 2, 0), 5)
def x52 : L := ((5, 1, 0, 2), 60)
def x53 : L := ((5, 1, 1, 1), 54)
def x54 : L := ((5, 1, 2, 0), 27)
def x55 : L := ((6, 0, 1, 1), 82)
def x56 : L := ((6, 0, 2, 0), 105)
def x57 : L := ((3, 5, 0, 0), 111)
def x58 : L := ((4, 4, 0, 0), 67)
def x59 : L := ((5, 3, 0, 0), 87)
def x60 : L := ((6, 2, 0, 0), 104)
def x61 : L := ((7, 1, 0, 0), 130)
def x62 : L := ((8, 0, 0, 0), 155)
def config : List L := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62]
def c0 : Chart := ⟨[x0, x2, x8, x32], [x15, x1], ⟨(159, -57, -21, -85), 8⟩, [⟨(1, 1, -3, 1), 8⟩, ⟨(0, -1, 1, 0), 2⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(1, 0, 0, 0), 2⟩]⟩
theorem ok0 : valid config c0 = true := by decide +kernel
def c1 : Chart := ⟨[x0, x2, x20, x32], [x15, x1], ⟨(123, -21, -21, -85), 8⟩, [⟨(-3, 1, 3, -1), 8⟩, ⟨(3, -1, -2, 0), 4⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(0, -1, 0, 0), 2⟩]⟩
theorem ok1 : valid config c1 = true := by decide +kernel
def c2 : Chart := ⟨[x0, x20, x39], [x1], ⟨(-24, 168, 77, -85), 8⟩, [⟨(0, 0, 1, -1), 8⟩, ⟨(1, 0, -2, 0), 4⟩, ⟨(-3, 0, 2, 0), 8⟩, ⟨(0, -1, 0, 0), 0⟩]⟩
theorem ok2 : valid config c2 = true := by decide +kernel
def c3 : Chart := ⟨[x0, x39, x52, x55], [x1], ⟨(-150, 440, 329, -85), 8⟩, [⟨(0, -2, -1, 1), 8⟩, ⟨(-1, 5, 6, 0), 8⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -5, -2, 0), 4⟩]⟩
theorem ok3 : valid config c3 = true := by decide +kernel
def c4 : Chart := ⟨[x0, x52, x55, x62], [x1], ⟨(-155, 465, 359, -85), 8⟩, [⟨(0, 2, 1, -1), 8⟩, ⟨(0, -1, 0, 0), 1⟩, ⟨(0, 0, -1, 0), 1⟩, ⟨(-1, 5, 6, 0), 8⟩]⟩
theorem ok4 : valid config c4 = true := by decide +kernel
def c5 : Chart := ⟨[x0, x6, x8, x32], [x15, x7], ⟨(159, -65, -13, -85), 8⟩, [⟨(-1, 3, -1, -1), 8⟩, ⟨(0, -1, 1, 0), 2⟩, ⟨(1, 0, -1, 0), 2⟩, ⟨(-1, 0, 0, 0), 2⟩]⟩
theorem ok5 : valid config c5 = true := by decide +kernel
def c6 : Chart := ⟨[x0, x6, x25, x32], [x14], ⟨(95, -65, 51, -85), 8⟩, [⟨(5, -3, -3, 1), 8⟩, ⟨(-3, 1, 2, 0), 2⟩, ⟨(1, 0, -1, 0), 1⟩, ⟨(0, 0, 1, 0), 2⟩]⟩
theorem ok6 : valid config c6 = true := by decide +kernel
def c7 : Chart := ⟨[x0, x20, x32, x36], [x14, x13], ⟨(-15, 25, 71, -85), 8⟩, [⟨(0, 0, -1, 1), 8⟩, ⟨(-1, -1, 2, 0), 4⟩, ⟨(-3, 5, 2, 0), 8⟩, ⟨(3, -1, -2, 0), 4⟩]⟩
theorem ok7 : valid config c7 = true := by decide +kernel
def c8 : Chart := ⟨[x0, x20, x36, x39], [x14, x13], ⟨(-24, 40, 77, -85), 8⟩, [⟨(0, 0, -1, 1), 8⟩, ⟨(-1, -1, 2, 0), 4⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(3, -5, -2, 0), 8⟩]⟩
theorem ok8 : valid config c8 = true := by decide +kernel
def c9 : Chart := ⟨[x0, x30, x32, x36], [x14, x13], ⟨(-29, 11, 99, -85), 8⟩, [⟨(1, 1, -1, -1), 8⟩, ⟨(-1, -1, 2, 0), 4⟩, ⟨(1, -1, -1, 0), 2⟩, ⟨(-1, 1, 0, 0), 2⟩]⟩
theorem ok9 : valid config c9 = true := by decide +kernel
def c10 : Chart := ⟨[x0, x30, x32, x43], [x14, x13], ⟨(7, -25, 99, -85), 8⟩, [⟨(-3, 1, 1, 1), 8⟩, ⟨(2, -1, -1, 0), 2⟩, ⟨(0, 0, 1, 0), 2⟩, ⟨(-1, 1, 0, 0), 2⟩]⟩
theorem ok10 : valid config c10 = true := by decide +kernel
def c11 : Chart := ⟨[x0, x30, x36, x39], [x14, x13], ⟨(-41, 23, 111, -85), 8⟩, [⟨(1, 1, -1, -1), 8⟩, ⟨(-1, -1, 2, 0), 4⟩, ⟨(1, -1, -2, 0), 2⟩, ⟨(-1, 1, 1, 0), 2⟩]⟩
theorem ok11 : valid config c11 = true := by decide +kernel
def c12 : Chart := ⟨[x0, x30, x39, x52], [x49, x13], ⟨(-73, 55, 175, -85), 8⟩, [⟨(0, 2, 1, -1), 8⟩, ⟨(1, -5, -2, 0), 8⟩, ⟨(0, 0, -1, 0), 2⟩, ⟨(-1, 1, 2, 0), 4⟩]⟩
theorem ok12 : valid config c12 = true := by decide +kernel
def c13 : Chart := ⟨[x0, x52, x62], [x61, x13], ⟨(-155, 465, 871, -85), 8⟩, [⟨(0, -2, 0, 1), 8⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -5, 0, 0), 8⟩, ⟨(0, 0, 1, 0), 0⟩]⟩
theorem ok13 : valid config c13 = true := by decide +kernel
def c14 : Chart := ⟨[x0, x25, x32, x43], [x14], ⟨(71, -57, 67, -85), 8⟩, [⟨(-5, 3, 3, -1), 8⟩, ⟨(2, -1, -1, 0), 1⟩, ⟨(0, 0, -1, 0), 2⟩, ⟨(-3, 1, 2, 0), 2⟩]⟩
theorem ok14 : valid config c14 = true := by decide +kernel
def c15 : Chart := ⟨[x0, x20, x39], [x18], ⟨(-24, 168, 77, -85), 8⟩, [⟨(0, 0, 1, -1), 8⟩, ⟨(1, 0, -2, 0), 4⟩, ⟨(-3, 0, 2, 0), 8⟩, ⟨(0, -1, 0, 0), 0⟩]⟩
theorem ok15 : valid config c15 = true := by decide +kernel
def c16 : Chart := ⟨[x0, x30, x39, x52], [x49, x18], ⟨(-73, 55, 175, -85), 8⟩, [⟨(0, 2, 1, -1), 8⟩, ⟨(1, -5, -2, 0), 8⟩, ⟨(0, 0, -1, 0), 2⟩, ⟨(-1, 1, 2, 0), 4⟩]⟩
theorem ok16 : valid config c16 = true := by decide +kernel
def c17 : Chart := ⟨[x0, x39, x52, x55], [x18], ⟨(-150, 440, 329, -85), 8⟩, [⟨(0, -2, -1, 1), 8⟩, ⟨(-1, 5, 6, 0), 8⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -5, -2, 0), 4⟩]⟩
theorem ok17 : valid config c17 = true := by decide +kernel
def c18 : Chart := ⟨[x0, x52, x55, x62], [x18], ⟨(-155, 465, 359, -85), 8⟩, [⟨(0, 2, 1, -1), 8⟩, ⟨(0, -1, 0, 0), 1⟩, ⟨(0, 0, -1, 0), 1⟩, ⟨(-1, 5, 6, 0), 8⟩]⟩
theorem ok18 : valid config c18 = true := by decide +kernel
def c19 : Chart := ⟨[x0, x52, x62], [x61, x18], ⟨(-155, 465, 615, -85), 8⟩, [⟨(0, -2, 0, 1), 8⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -5, 0, 0), 8⟩, ⟨(0, 0, 1, 0), 0⟩]⟩
theorem ok19 : valid config c19 = true := by decide +kernel
def c20 : Chart := ⟨[x0, x20, x39], [x19], ⟨(-24, 296, 77, -85), 8⟩, [⟨(0, 0, 1, -1), 8⟩, ⟨(1, 0, -2, 0), 4⟩, ⟨(-3, 0, 2, 0), 8⟩, ⟨(0, -1, 0, 0), 0⟩]⟩
theorem ok20 : valid config c20 = true := by decide +kernel
def c21 : Chart := ⟨[x0, x39, x52, x55], [x19], ⟨(-150, 440, 329, -85), 8⟩, [⟨(0, -2, -1, 1), 8⟩, ⟨(-1, 5, 6, 0), 8⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -5, -2, 0), 4⟩]⟩
theorem ok21 : valid config c21 = true := by decide +kernel
def c22 : Chart := ⟨[x0, x52, x55, x62], [x19], ⟨(-155, 465, 359, -85), 8⟩, [⟨(0, 2, 1, -1), 8⟩, ⟨(0, -1, 0, 0), 1⟩, ⟨(0, 0, -1, 0), 1⟩, ⟨(-1, 5, 6, 0), 8⟩]⟩
theorem ok22 : valid config c22 = true := by decide +kernel
def c23 : Chart := ⟨[x0, x20, x39], [x35], ⟨(-24, 104, 77, -85), 8⟩, [⟨(0, 0, 1, -1), 8⟩, ⟨(1, 0, -2, 0), 4⟩, ⟨(-3, 0, 2, 0), 8⟩, ⟨(0, -1, 0, 0), 0⟩]⟩
theorem ok23 : valid config c23 = true := by decide +kernel
def c24 : Chart := ⟨[x0, x30, x39, x52], [x49, x35], ⟨(-73, 55, 175, -85), 8⟩, [⟨(0, 2, 1, -1), 8⟩, ⟨(1, -5, -2, 0), 8⟩, ⟨(0, 0, -1, 0), 2⟩, ⟨(-1, 1, 2, 0), 4⟩]⟩
theorem ok24 : valid config c24 = true := by decide +kernel
def c25 : Chart := ⟨[x2, x4, x10, x21], [x3], ⟨(331, 15, -153, -41), 8⟩, [⟨(1, 1, -1, 1), 4⟩, ⟨(-5, -5, 3, -1), 8⟩, ⟨(0, 1, 0, 0), 2⟩, ⟨(1, 0, 0, 0), 2⟩]⟩
theorem ok25 : valid config c25 = true := by decide +kernel
def c26 : Chart := ⟨[x2, x4, x10, x21], [x16], ⟨(331, 15, -153, -41), 8⟩, [⟨(1, 1, -1, 1), 4⟩, ⟨(-5, -5, 3, -1), 8⟩, ⟨(0, 1, 0, 0), 2⟩, ⟨(1, 0, 0, 0), 2⟩]⟩
theorem ok26 : valid config c26 = true := by decide +kernel
def c27 : Chart := ⟨[x2, x4, x10, x21], [x17], ⟨(331, 15, -153, -41), 8⟩, [⟨(1, 1, -1, 1), 4⟩, ⟨(-5, -5, 3, -1), 8⟩, ⟨(0, 1, 0, 0), 2⟩, ⟨(1, 0, 0, 0), 2⟩]⟩
theorem ok27 : valid config c27 = true := by decide +kernel
def c28 : Chart := ⟨[x2, x8, x10, x21], [x16, x9], ⟨(74, -5, -33, -12), 2⟩, [⟨(3, 3, -1, -1), 8⟩, ⟨(-5, -5, 3, -1), 8⟩, ⟨(5, 1, -3, 1), 8⟩, ⟨(-1, 0, 0, 0), 2⟩]⟩
theorem ok28 : valid config c28 = true := by decide +kernel
def c29 : Chart := ⟨[x2, x8, x21, x32], [x16, x15], ⟨(171, -45, -57, -73), 8⟩, [⟨(-1, 1, 1, -1), 4⟩, ⟨(5, -3, -3, 1), 8⟩, ⟨(1, 1, -3, 1), 8⟩, ⟨(-5, -1, 3, -1), 8⟩]⟩
theorem ok29 : valid config c29 = true := by decide +kernel
def c30 : Chart := ⟨[x2, x20, x21, x32], [x15], ⟨(141, -27, -39, -79), 8⟩, [⟨(-3, 1, 1, 1), 8⟩, ⟨(5, -3, -3, 1), 4⟩, ⟨(-3, 1, 3, -1), 4⟩, ⟨(0, 1, 0, 0), 2⟩]⟩
theorem ok30 : valid config c30 = true := by decide +kernel
def c31 : Chart := ⟨[x4, x5, x12, x21], [x17], ⟨(371, 79, -193, -1), 8⟩, [⟨(1, 9, -3, 5), 8⟩, ⟨(-1, -3, 1, -1), 2⟩, ⟨(0, 1, 0, 0), 2⟩, ⟨(1, 0, 0, 0), 2⟩]⟩
theorem ok31 : valid config c31 = true := by decide +kernel
def c32 : Chart := ⟨[x4, x10, x12, x21], [x17, x11], ⟨(359, 43, -181, -13), 8⟩, [⟨(3, 3, -1, -1), 8⟩, ⟨(-1, -3, 1, -1), 4⟩, ⟨(1, 1, -1, 1), 4⟩, ⟨(-1, 0, 0, 0), 2⟩]⟩
theorem ok32 : valid config c32 = true := by decide +kernel
def c33 : Chart := ⟨[x5, x12, x21], [x38], ⟨(435, 655, -385, 319), 8⟩, [⟨(0, -3, 1, -2), 1⟩, ⟨(0, -1, 0, 0), 2⟩, ⟨(0, 9, -3, 5), 2⟩, ⟨(-1, -9, 3, -5), 0⟩]⟩
theorem ok33 : valid config c33 = true := by decide +kernel
def c34 : Chart := ⟨[x6, x8, x27, x41], [x23, x7], ⟨(255, -137, 11, -61), 8⟩, [⟨(-1, -1, 3, -1), 8⟩, ⟨(11, 3, -9, -1), 16⟩, ⟨(-1, 0, 0, 0), 1⟩, ⟨(5, -3, 1, 1), 16⟩]⟩
theorem ok34 : valid config c34 = true := by decide +kernel
def c35 : Chart := ⟨[x6, x8, x27, x32], [x7], ⟨(165, -83, -7, -79), 8⟩, [⟨(1, 1, -3, 1), 8⟩, ⟨(-3, -3, 5, 1), 8⟩, ⟨(-1, 3, -1, -1), 4⟩, ⟨(5, -3, 1, 1), 8⟩]⟩
theorem ok35 : valid config c35 = true := by decide +kernel
def c36 : Chart := ⟨[x6, x25, x41], [x22], ⟨(135, -85, 55, -25), 4⟩, [⟨(0, 4, -12, -3), 10⟩, ⟨(0, -3, 9, 1), 5⟩, ⟨(0, 0, -1, 0), 2⟩, ⟨(-5, 3, -9, -1), 0⟩]⟩
theorem ok36 : valid config c36 = true := by decide +kernel
def c37 : Chart := ⟨[x6, x25, x27, x41], [x26, x23], ⟨(455, -289, 67, -117), 16⟩, [⟨(-9, -1, 3, 3), 16⟩, ⟨(11, 3, -9, -1), 16⟩, ⟨(5, -3, 9, 1), 16⟩, ⟨(-5, 3, -1, -1), 16⟩]⟩
theorem ok37 : valid config c37 = true := by decide +kernel
def c38 : Chart := ⟨[x6, x25, x27, x32], [x26], ⟨(75, -49, 9, -37), 4⟩, [⟨(1, 1, -1, -1), 4⟩, ⟨(-3, -3, 5, 1), 8⟩, ⟨(5, -3, -3, 1), 8⟩, ⟨(-5, 3, -1, -1), 8⟩]⟩
theorem ok38 : valid config c38 = true := by decide +kernel
def c39 : Chart := ⟨[x8, x10, x41], [x23, x9], ⟨(185, -49, -53, -11), 4⟩, [⟨(0, 1, -3, 5), 16⟩, ⟨(0, -1, 3, -1), 8⟩, ⟨(0, 3, -1, -1), 16⟩, ⟨(1, 0, 0, 0), 0⟩]⟩
theorem ok39 : valid config c39 = true := by decide +kernel
def c40 : Chart := ⟨[x8, x10, x21, x29], [x28, x16], ⟨(499, -133, -233, -65), 16⟩, [⟨(-1, -1, 1, -1), 4⟩, ⟨(13, 5, -7, 1), 16⟩, ⟨(-5, 3, -1, -1), 16⟩, ⟨(-3, -3, 1, 1), 8⟩]⟩
theorem ok40 : valid config c40 = true := by decide +kernel
def c41 : Chart := ⟨[x8, x10, x29, x41], [x28, x23], ⟨(151, -49, -53, -11), 4⟩, [⟨(-9, -1, 3, -5), 16⟩, ⟨(9, 1, -3, 1), 8⟩, ⟨(-1, 0, 0, 0), 1⟩, ⟨(5, -3, 1, 1), 16⟩]⟩
theorem ok41 : valid config c41 = true := by decide +kernel
def c42 : Chart := ⟨[x8, x21, x27, x29], [x28, x16], ⟨(243, -69, -113, -33), 8⟩, [⟨(9, 1, -3, -3), 16⟩, ⟨(-5, 3, -1, -1), 16⟩, ⟨(-13, -5, 7, -1), 16⟩, ⟨(7, -1, -5, 3), 16⟩]⟩
theorem ok42 : valid config c42 = true := by decide +kernel
def c43 : Chart := ⟨[x8, x21, x27, x32], [x16], ⟨(187, -61, -73, -57), 8⟩, [⟨(-1, -1, -1, 3), 8⟩, ⟨(-1, -1, 3, -1), 8⟩, ⟨(-1, 1, 1, -1), 2⟩, ⟨(7, -1, -5, 3), 8⟩]⟩
theorem ok43 : valid config c43 = true := by decide +kernel
def c44 : Chart := ⟨[x8, x27, x29, x41], [x28, x23], ⟨(293, -99, -103, -23), 8⟩, [⟨(-9, -1, 3, 3), 16⟩, ⟨(9, 1, -3, 1), 8⟩, ⟨(-1, -1, 3, -1), 8⟩, ⟨(-5, 3, -1, -1), 16⟩]⟩
theorem ok44 : valid config c44 = true := by decide +kernel
def c45 : Chart := ⟨[x10, x12, x21, x29], [x17, x11], ⟨(583, -49, -317, 19), 16⟩, [⟨(5, -3, 1, -7), 16⟩, ⟨(1, 1, -1, 1), 4⟩, ⟨(-5, 3, -1, -1), 16⟩, ⟨(-3, -3, 1, 1), 8⟩]⟩
theorem ok45 : valid config c45 = true := by decide +kernel
def c46 : Chart := ⟨[x10, x12, x29, x41], [x23, x11], ⟨(793, -175, -275, 61), 16⟩, [⟨(0, 0, 0, -1), 2⟩, ⟨(9, 1, -3, 5), 16⟩, ⟨(-1, 0, 0, 0), 1⟩, ⟨(5, -3, 1, 1), 16⟩]⟩
theorem ok46 : valid config c46 = true := by decide +kernel
def c47 : Chart := ⟨[x12, x21, x29, x34], [x11], ⟨(229, 13, -171, 97), 8⟩, [⟨(1, 1, -1, 1), 4⟩, ⟨(0, 0, 0, -1), 2⟩, ⟨(1, -3, 1, -3), 4⟩, ⟨(-5, 3, -1, 7), 8⟩]⟩
theorem ok47 : valid config c47 = true := by decide +kernel
def c48 : Chart := ⟨[x12, x21, x34], [x37], ⟨(273, 581, -527, 749), 16⟩, [⟨(0, 2, -1, 2), 2⟩, ⟨(0, 0, 0, -1), 2⟩, ⟨(0, -3, 1, -2), 2⟩, ⟨(-1, 3, -1, 3), 0⟩]⟩
theorem ok48 : valid config c48 = true := by decide +kernel
def c49 : Chart := ⟨[x12, x21, x34, x40], [x38], ⟨(11, 142, -89, 163), 2⟩, [⟨(1, 5, -3, 5), 8⟩, ⟨(1, -3, 1, -7), 8⟩, ⟨(-1, -9, 3, -5), 8⟩, ⟨(-1, 3, -1, 3), 4⟩]⟩
theorem ok49 : valid config c49 = true := by decide +kernel
def c50 : Chart := ⟨[x12, x29, x41], [x24], ⟨(793, -175, -275, 317), 16⟩, [⟨(-9, -1, 3, 0), 16⟩, ⟨(1, 0, 0, 0), 1⟩, ⟨(-5, 3, -1, 0), 16⟩, ⟨(0, 0, 0, 1), 0⟩]⟩
theorem ok50 : valid config c50 = true := by decide +kernel
def c51 : Chart := ⟨[x12, x29, x41], [x42], ⟨(793, -175, -275, 573), 16⟩, [⟨(-9, -1, 3, 0), 16⟩, ⟨(1, 0, 0, 0), 1⟩, ⟨(-5, 3, -1, 0), 16⟩, ⟨(0, 0, 0, 1), 0⟩]⟩
theorem ok51 : valid config c51 = true := by decide +kernel
def c52 : Chart := ⟨[x12, x34, x40, x56], [x38], ⟨(-5, 715, -405, 995), 8⟩, [⟨(-1, -5, 3, -5), 8⟩, ⟨(1, 9, -3, 5), 8⟩, ⟨(0, 0, 0, 1), 1⟩, ⟨(1, -3, 1, -7), 8⟩]⟩
theorem ok52 : valid config c52 = true := by decide +kernel
def c53 : Chart := ⟨[x20, x21, x32, x36], [], ⟨(-15, 25, 13, -27), 8⟩, [⟨(-1, -1, -1, 3), 4⟩, ⟨(0, 0, 1, -1), 2⟩, ⟨(-3, 5, 1, 1), 8⟩, ⟨(3, -1, -1, -1), 4⟩]⟩
theorem ok53 : valid config c53 = true := by decide +kernel
def c54 : Chart := ⟨[x20, x21, x36, x39], [], ⟨(-3, 5, 2, -3), 1⟩, [⟨(-1, -1, -1, 3), 4⟩, ⟨(0, 0, 1, -1), 2⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(3, -5, -1, -1), 8⟩]⟩
theorem ok54 : valid config c54 = true := by decide +kernel
end Nine.Fork
