import CombData1
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
noncomputable section
namespace Nine.Comb
def c55 : Chart := ⟨[x10, x24, x25, x29], [], ⟨(183, -49, -85, 27), 8⟩, [⟨(1, 1, -1, -1), 4⟩, ⟨(1, -1, 1, -1), 2⟩, ⟨(1, 1, -3, 5), 8⟩, ⟨(-1, 0, 0, 0), 1⟩]⟩
theorem ok55 : valid config c55 = true := by decide +kernel
def c56 : Chart := ⟨[x11, x16, x17, x35], [], ⟨(143, 215, -237, 211), 8⟩, [⟨(-1, 1, 0, 0), 2⟩, ⟨(1, 1, -1, 3), 4⟩, ⟨(0, -2, 1, -1), 2⟩, ⟨(3, 3, -1, -1), 8⟩]⟩
theorem ok56 : valid config c56 = true := by decide +kernel
def c57 : Chart := ⟨[x11, x16, x25, x35], [x30], ⟨(143, -9, -125, 99), 8⟩, [⟨(1, 1, -1, 1), 2⟩, ⟨(-1, -1, 1, -3), 4⟩, ⟨(0, -2, 1, -1), 4⟩, ⟨(-3, 1, -1, 3), 8⟩]⟩
theorem ok57 : valid config c57 = true := by decide +kernel
def c58 : Chart := ⟨[x13, x14, x18, x50], [x33], ⟨(67, -77, 55, -89), 16⟩, [⟨(7, -9, 11, -5), 16⟩, ⟨(1, 1, -7, 1), 8⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(-3, -3, 1, 1), 16⟩]⟩
theorem ok58 : valid config c58 = true := by decide +kernel
def c59 : Chart := ⟨[x13, x14, x47, x50], [x28], ⟨(107, -117, 55, -89), 16⟩, [⟨(1, 1, -11, 5), 16⟩, ⟨(-1, -1, 7, -1), 8⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(11, -5, -1, -1), 16⟩]⟩
theorem ok59 : valid config c59 = true := by decide +kernel
def c60 : Chart := ⟨[x13, x18, x31, x50], [x32], ⟨(12, -24, 47, -27), 4⟩, [⟨(5, -3, -5, -1), 8⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(-1, -1, 7, -1), 8⟩, ⟨(-1, -1, -3, 1), 8⟩]⟩
theorem ok60 : valid config c60 = true := by decide +kernel
def c61 : Chart := ⟨[x13, x31, x47, x50], [x27], ⟨(22, -34, 47, -27), 4⟩, [⟨(1, 1, -5, -1), 8⟩, ⟨(-1, -1, 7, -1), 8⟩, ⟨(1, -1, 0, 0), 2⟩, ⟨(-5, 3, -3, 1), 8⟩]⟩
theorem ok61 : valid config c61 = true := by decide +kernel
def c62 : Chart := ⟨[x14, x15, x20, x50], [x33], ⟨(79, -81, 11, -69), 16⟩, [⟨(0, 0, 1, -1), 2⟩, ⟨(9, -7, -11, 5), 16⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(-3, -3, 1, 1), 16⟩]⟩
theorem ok62 : valid config c62 = true := by decide +kernel
def c63 : Chart := ⟨[x14, x15, x47, x50], [x28], ⟨(111, -113, 11, -69), 16⟩, [⟨(0, 0, -1, 1), 2⟩, ⟨(-1, -1, 11, -5), 16⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(11, -5, -1, -1), 16⟩]⟩
theorem ok63 : valid config c63 = true := by decide +kernel
def c64 : Chart := ⟨[x14, x18, x20, x50], [x33, x19], ⟨(113, -127, 77, -163), 32⟩, [⟨(-9, 7, 3, 3), 16⟩, ⟨(9, -7, -11, 5), 32⟩, ⟨(7, -9, 11, -5), 32⟩, ⟨(3, 3, -1, -1), 16⟩]⟩
theorem ok64 : valid config c64 = true := by decide +kernel
def c65 : Chart := ⟨[x15, x16, x20, x34], [], ⟨(31, -9, -31, 9), 4⟩, [⟨(3, -5, 3, -5), 8⟩, ⟨(3, 3, -5, 3), 8⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(-3, -3, 1, 1), 8⟩]⟩
theorem ok65 : valid config c65 = true := by decide +kernel
def c66 : Chart := ⟨[x15, x16, x29, x34], [], ⟨(39, -17, -31, 9), 4⟩, [⟨(1, 1, -3, 5), 8⟩, ⟨(-3, -3, 5, -3), 8⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(7, -1, -1, -1), 8⟩]⟩
theorem ok66 : valid config c66 = true := by decide +kernel
def c67 : Chart := ⟨[x15, x20, x50, x51], [x33], ⟨(79, -81, -13, -45), 16⟩, [⟨(9, -7, -3, -3), 16⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(-3, -3, 9, -7), 16⟩, ⟨(0, 0, -1, 1), 2⟩]⟩
theorem ok67 : valid config c67 = true := by decide +kernel
def c68 : Chart := ⟨[x15, x20, x34, x51], [], ⟨(53, -27, -47, 9), 8⟩, [⟨(-3, 5, -3, 5), 8⟩, ⟨(1, -1, 0, 0), 2⟩, ⟨(-3, -3, 9, -7), 8⟩, ⟨(3, 3, -5, 3), 8⟩]⟩
theorem ok68 : valid config c68 = true := by decide +kernel
def c69 : Chart := ⟨[x15, x47, x48, x50], [x28], ⟨(111, -113, 3, -61), 16⟩, [⟨(1, 1, -3, -3), 16⟩, ⟨(1, -1, 1, -1), 2⟩, ⟨(0, 0, -1, 1), 2⟩, ⟨(-11, 5, 1, 1), 16⟩]⟩
theorem ok69 : valid config c69 = true := by decide +kernel
def c70 : Chart := ⟨[x15, x29, x34, x48], [], ⟨(75, -37, -57, 15), 8⟩, [⟨(-1, -1, 3, -5), 8⟩, ⟨(7, -1, -5, 3), 8⟩, ⟨(-1, 1, -1, 1), 2⟩, ⟨(-3, -3, 5, -3), 8⟩]⟩
theorem ok70 : valid config c70 = true := by decide +kernel
def c71 : Chart := ⟨[x15, x48, x50, x51], [x33], ⟨(95, -97, -13, -45), 16⟩, [⟨(-1, -1, 3, 3), 16⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(3, 3, -9, 7), 16⟩, ⟨(1, -1, 1, -1), 2⟩]⟩
theorem ok71 : valid config c71 = true := by decide +kernel
def c72 : Chart := ⟨[x15, x34, x48, x51], [], ⟨(61, -35, -47, 9), 8⟩, [⟨(1, 1, -3, 5), 8⟩, ⟨(-3, -3, 9, -7), 8⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(7, -1, -5, 3), 8⟩]⟩
theorem ok72 : valid config c72 = true := by decide +kernel
def c73 : Chart := ⟨[x16, x17, x21, x35], [], ⟨(67, 291, -237, 211), 8⟩, [⟨(1, -3, 1, -3), 4⟩, ⟨(1, 1, -1, 1), 2⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(-3, -3, 1, 1), 8⟩]⟩
theorem ok73 : valid config c73 = true := by decide +kernel
def c74 : Chart := ⟨[x16, x20, x21, x43], [], ⟨(47, 271, -209, 175), 8⟩, [⟨(0, 1, 0, 0), 1⟩, ⟨(1, 1, -3, 5), 8⟩, ⟨(-3, -11, 5, -3), 8⟩, ⟨(3, 3, -1, -1), 8⟩]⟩
theorem ok74 : valid config c74 = true := by decide +kernel
def c75 : Chart := ⟨[x16, x20, x34, x39], [], ⟨(11, 3, -20, 12), 2⟩, [⟨(3, 3, -5, 3), 8⟩, ⟨(-1, -1, 3, -5), 8⟩, ⟨(0, -2, 1, -1), 2⟩, ⟨(-3, 5, -3, 5), 8⟩]⟩
theorem ok75 : valid config c75 = true := by decide +kernel
def c76 : Chart := ⟨[x16, x20, x39, x43], [], ⟨(11, 65, -51, 43), 2⟩, [⟨(3, 3, -5, 3), 8⟩, ⟨(-1, -1, 3, -5), 8⟩, ⟨(-3, -11, 5, -3), 8⟩, ⟨(0, 2, -1, 1), 2⟩]⟩
theorem ok76 : valid config c76 = true := by decide +kernel
def c77 : Chart := ⟨[x16, x21, x35, x43], [], ⟨(51, 275, -221, 195), 8⟩, [⟨(1, 5, -3, 5), 4⟩, ⟨(-1, -3, 2, -2), 2⟩, ⟨(-1, -1, 3, -5), 8⟩, ⟨(1, 1, -1, 1), 2⟩]⟩
theorem ok77 : valid config c77 = true := by decide +kernel
def c78 : Chart := ⟨[x16, x25, x29, x35], [x30], ⟨(127, -25, -109, 83), 8⟩, [⟨(-1, -1, 1, 1), 4⟩, ⟨(-2, 0, 1, -1), 4⟩, ⟨(1, 1, -1, 1), 2⟩, ⟨(3, -1, 1, -3), 8⟩]⟩
theorem ok78 : valid config c78 = true := by decide +kernel
def c79 : Chart := ⟨[x16, x29, x34, x35], [], ⟨(87, -25, -89, 63), 8⟩, [⟨(-1, -1, 1, 1), 4⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(2, 0, -1, 1), 2⟩, ⟨(-1, -1, 3, -5), 8⟩]⟩
theorem ok79 : valid config c79 = true := by decide +kernel
def c80 : Chart := ⟨[x16, x34, x35, x39], [], ⟨(47, 15, -89, 63), 8⟩, [⟨(1, 1, -1, -1), 4⟩, ⟨(0, -2, 1, -1), 2⟩, ⟨(1, 1, -3, 5), 8⟩, ⟨(-1, 1, 0, 0), 2⟩]⟩
theorem ok80 : valid config c80 = true := by decide +kernel
def c81 : Chart := ⟨[x16, x35, x39, x43], [], ⟨(47, 263, -213, 187), 8⟩, [⟨(-1, -1, 1, 1), 4⟩, ⟨(-1, -1, 3, -5), 8⟩, ⟨(1, 3, -2, 2), 2⟩, ⟨(0, -2, 1, -1), 2⟩]⟩
theorem ok81 : valid config c81 = true := by decide +kernel
def c82 : Chart := ⟨[x17, x21, x35, x40], [], ⟨(65, 297, -239, 217), 8⟩, [⟨(1, 1, -1, 1), 2⟩, ⟨(-1, -1, 1, -3), 4⟩, ⟨(-1, -9, 3, -5), 8⟩, ⟨(-1, 3, -1, 3), 4⟩]⟩
theorem ok82 : valid config c82 = true := by decide +kernel
def c83 : Chart := ⟨[x18, x20, x42, x53], [x38, x19], ⟨(-8, 8, 17, -13), 4⟩, [⟨(0, 0, 1, -1), 4⟩, ⟨(1, -1, -2, 0), 4⟩, ⟨(-3, 5, 1, 1), 8⟩, ⟨(0, -1, 0, 0), 2⟩]⟩
theorem ok83 : valid config c83 = true := by decide +kernel
def c84 : Chart := ⟨[x18, x20, x50, x53], [x38, x19], ⟨(-1, -9, 29, -31), 8⟩, [⟨(0, 0, -1, 1), 4⟩, ⟨(-1, -1, 7, -1), 16⟩, ⟨(-3, 5, 1, 1), 8⟩, ⟨(9, -7, -3, -3), 16⟩]⟩
theorem ok84 : valid config c84 = true := by decide +kernel
def c85 : Chart := ⟨[x18, x42, x65], [x19], ⟨(-103, 247, 208, -26), 8⟩, [⟨(0, 0, 1, -1), 4⟩, ⟨(0, 0, -5, 1), 8⟩, ⟨(-1, 0, 2, 0), 8⟩, ⟨(0, -1, 0, 0), 0⟩]⟩
theorem ok85 : valid config c85 = true := by decide +kernel
def c86 : Chart := ⟨[x18, x31, x36, x50], [x32], ⟨(19, -45, 99, -53), 8⟩, [⟨(-1, -1, 5, 1), 8⟩, ⟨(-2, 2, -1, 1), 4⟩, ⟨(5, -3, -5, -1), 8⟩, ⟨(1, 1, 3, -1), 8⟩]⟩
theorem ok86 : valid config c86 = true := by decide +kernel
def c87 : Chart := ⟨[x18, x36, x42, x53], [x37], ⟨(-24, 24, 49, -13), 4⟩, [⟨(-2, 2, 3, 1), 4⟩, ⟨(1, -1, -2, 0), 2⟩, ⟨(3, -5, -1, -1), 8⟩, ⟨(-1, 3, 2, 0), 4⟩]⟩
theorem ok87 : valid config c87 = true := by decide +kernel
def c88 : Chart := ⟨[x18, x36, x42, x65], [x37], ⟨(-103, 213, 208, -26), 8⟩, [⟨(0, 4, 1, -1), 4⟩, ⟨(0, -1, 0, 0), 1⟩, ⟨(0, -4, -5, 1), 8⟩, ⟨(-1, 3, 2, 0), 8⟩]⟩
theorem ok88 : valid config c88 = true := by decide +kernel
def c89 : Chart := ⟨[x18, x36, x50, x53], [x37], ⟨(-9, -17, 85, -39), 8⟩, [⟨(1, 1, -5, -1), 8⟩, ⟨(-1, -1, 7, -1), 8⟩, ⟨(3, -5, -1, -1), 8⟩, ⟨(-2, 2, -1, 1), 4⟩]⟩
theorem ok89 : valid config c89 = true := by decide +kernel
def c90 : Chart := ⟨[x18, x36, x42, x65], [x41], ⟨(-103, 213, 208, -26), 8⟩, [⟨(0, 4, 1, -1), 4⟩, ⟨(0, -1, 0, 0), 1⟩, ⟨(0, -4, -5, 1), 8⟩, ⟨(-1, 3, 2, 0), 8⟩]⟩
theorem ok90 : valid config c90 = true := by decide +kernel
def c91 : Chart := ⟨[x18, x36, x42, x65], [x58], ⟨(-103, 213, 208, -26), 8⟩, [⟨(0, 4, 1, -1), 4⟩, ⟨(0, -1, 0, 0), 1⟩, ⟨(0, -4, -5, 1), 8⟩, ⟨(-1, 3, 2, 0), 8⟩]⟩
theorem ok91 : valid config c91 = true := by decide +kernel
def c92 : Chart := ⟨[x20, x34, x39, x51], [], ⟨(35, 3, -65, 39), 8⟩, [⟨(-1, -1, 3, -5), 8⟩, ⟨(3, -1, -3, 1), 4⟩, ⟨(-3, 5, -3, 5), 8⟩, ⟨(-3, -3, 5, -3), 8⟩]⟩
theorem ok92 : valid config c92 = true := by decide +kernel
def c93 : Chart := ⟨[x20, x39, x42, x51], [x38], ⟨(-8, 10, -7, 11), 4⟩, [⟨(1, -1, 0, -2), 4⟩, ⟨(0, 2, -3, 3), 4⟩, ⟨(-3, 1, 3, -1), 8⟩, ⟨(0, -2, 1, -1), 4⟩]⟩
theorem ok93 : valid config c93 = true := by decide +kernel
def c94 : Chart := ⟨[x20, x42, x51, x53], [x38], ⟨(-2, 2, -1, 2), 1⟩, [⟨(-1, 1, 0, 2), 4⟩, ⟨(3, -5, 3, -5), 8⟩, ⟨(0, 0, 1, -1), 2⟩, ⟨(0, 2, -3, 3), 4⟩]⟩
theorem ok94 : valid config c94 = true := by decide +kernel
def c95 : Chart := ⟨[x20, x50, x51, x53], [x38], ⟨(-1, -9, 7, -9), 8⟩, [⟨(1, 1, -3, -3), 16⟩, ⟨(3, -5, 3, -5), 8⟩, ⟨(0, 0, -1, 1), 2⟩, ⟨(-9, 7, 3, 3), 16⟩]⟩
theorem ok95 : valid config c95 = true := by decide +kernel
def c96 : Chart := ⟨[x20, x39, x42, x43], [], ⟨(-2, 25, -13, 14), 1⟩, [⟨(-1, -1, 1, 1), 4⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(3, 3, -5, 3), 8⟩, ⟨(0, -2, 1, -1), 2⟩]⟩
theorem ok96 : valid config c96 = true := by decide +kernel
def c97 : Chart := ⟨[x21, x35, x40, x43], [], ⟨(53, 285, -227, 205), 8⟩, [⟨(1, 1, -1, -1), 4⟩, ⟨(-1, -9, 3, -5), 8⟩, ⟨(1, 5, -3, 5), 4⟩, ⟨(-1, -1, 1, -1), 2⟩]⟩
theorem ok97 : valid config c97 = true := by decide +kernel
def c98 : Chart := ⟨[x23, x24, x44, x60], [], ⟨(279, -225, 123, 107), 8⟩, [⟨(5, -3, 1, 9), 8⟩, ⟨(0, 0, 1, -1), 2⟩, ⟨(-5, 3, -3, -3), 4⟩, ⟨(3, -1, 1, 1), 4⟩]⟩
theorem ok98 : valid config c98 = true := by decide +kernel
def c99 : Chart := ⟨[x23, x24, x48, x60], [], ⟨(259, -213, 111, 95), 8⟩, [⟨(-5, 3, -1, -9), 8⟩, ⟨(5, -3, 1, 5), 4⟩, ⟨(-5, 3, -3, -3), 4⟩, ⟨(1, -1, 1, 1), 2⟩]⟩
theorem ok99 : valid config c99 = true := by decide +kernel
def c100 : Chart := ⟨[x23, x26, x44, x60], [x46], ⟨(279, -225, 245, -15), 8⟩, [⟨(-5, 3, -9, -1), 8⟩, ⟨(0, 0, 1, -1), 4⟩, ⟨(5, -3, 5, 1), 4⟩, ⟨(-3, 1, -2, 0), 4⟩]⟩
theorem ok100 : valid config c100 = true := by decide +kernel
def c101 : Chart := ⟨[x23, x26, x47, x60], [x46], ⟨(239, -201, 205, -23), 8⟩, [⟨(-5, 3, -1, -1), 8⟩, ⟨(0, 0, -1, 1), 4⟩, ⟨(5, -3, 5, 1), 4⟩, ⟨(-2, 2, -3, -1), 4⟩]⟩
theorem ok101 : valid config c101 = true := by decide +kernel
def c102 : Chart := ⟨[x23, x47, x48, x60], [], ⟨(239, -201, 107, 75), 8⟩, [⟨(-5, 3, -1, -1), 8⟩, ⟨(5, -3, 1, 5), 4⟩, ⟨(0, 0, 1, -1), 2⟩, ⟨(-1, 1, -1, -1), 2⟩]⟩
theorem ok102 : valid config c102 = true := by decide +kernel
def c103 : Chart := ⟨[x24, x25, x29, x48], [], ⟨(155, -77, -57, 55), 8⟩, [⟨(1, -1, 1, -1), 2⟩, ⟨(1, 1, -3, 5), 8⟩, ⟨(-1, 1, -1, -1), 2⟩, ⟨(-1, -1, 1, 1), 4⟩]⟩
theorem ok103 : valid config c103 = true := by decide +kernel
def c104 : Chart := ⟨[x24, x25, x44, x60], [], ⟨(359, -273, 139, 251), 8⟩, [⟨(5, -3, 3, 7), 4⟩, ⟨(-5, 3, -1, -9), 8⟩, ⟨(-5, 3, -3, -3), 4⟩, ⟨(3, -1, 1, 1), 4⟩]⟩
theorem ok104 : valid config c104 = true := by decide +kernel
def c105 : Chart := ⟨[x24, x25, x48, x60], [], ⟨(339, -261, 127, 239), 8⟩, [⟨(0, 0, 0, -1), 1⟩, ⟨(5, -3, 1, 9), 8⟩, ⟨(-5, 3, -3, -3), 4⟩, ⟨(1, -1, 1, 1), 2⟩]⟩
theorem ok105 : valid config c105 = true := by decide +kernel
def c106 : Chart := ⟨[x25, x29, x35, x48], [x30], ⟨(115, -37, -97, 95), 8⟩, [⟨(-3, 1, 1, -3), 8⟩, ⟨(0, 0, 0, 1), 1⟩, ⟨(1, -1, 1, -1), 4⟩, ⟨(1, 1, -1, -1), 4⟩]⟩
theorem ok106 : valid config c106 = true := by decide +kernel
def c107 : Chart := ⟨[x25, x44, x45, x60], [], ⟨(389, -291, 157, 293), 8⟩, [⟨(-5, 3, -5, -5), 8⟩, ⟨(0, 0, 0, -1), 1⟩, ⟨(5, -3, 3, 7), 4⟩, ⟨(-3, 1, -1, -1), 4⟩]⟩
theorem ok107 : valid config c107 = true := by decide +kernel
def c108 : Chart := ⟨[x26, x31, x47, x60], [x46], ⟨(42, -54, 87, -27), 4⟩, [⟨(-5, 3, -3, 1), 8⟩, ⟨(5, -3, 1, 1), 8⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(1, 1, -5, -1), 8⟩]⟩
theorem ok108 : valid config c108 = true := by decide +kernel
def c109 : Chart := ⟨[x31, x47, x50, x61], [x27], ⟨(39, -73, 119, -49), 8⟩, [⟨(0, 0, 1, -1), 4⟩, ⟨(1, -1, 0, 0), 2⟩, ⟨(-1, 1, -2, 0), 2⟩, ⟨(-1, -1, 5, 1), 8⟩]⟩
theorem ok109 : valid config c109 = true := by decide +kernel
end Nine.Comb
