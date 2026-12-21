import ForkData1
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
noncomputable section
namespace Nine.Fork
def c55 : Chart := ⟨[x20, x32, x36], [x31], ⟨(-45, 75, 155, -197), 24⟩, [⟨(-1, -1, 0, 2), 4⟩, ⟨(-3, 5, 0, 2), 8⟩, ⟨(3, -1, 0, -2), 4⟩, ⟨(0, 0, 1, -1), 0⟩]⟩
theorem ok55 : valid config c55 = true := by decide +kernel
def c56 : Chart := ⟨[x20, x36, x39], [x31], ⟨(-30, 50, 81, -91), 10⟩, [⟨(-1, -1, 0, 2), 4⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(3, -5, 0, -2), 8⟩, ⟨(0, 0, 1, -1), 0⟩]⟩
theorem ok56 : valid config c56 = true := by decide +kernel
def c57 : Chart := ⟨[x21, x27, x29, x33], [x28], ⟨(99, -37, -49, -9), 4⟩, [⟨(1, 1, -1, -1), 4⟩, ⟨(5, -3, 1, -7), 16⟩, ⟨(7, -1, -5, 3), 16⟩, ⟨(-9, -1, 3, 3), 8⟩]⟩
theorem ok57 : valid config c57 = true := by decide +kernel
def c58 : Chart := ⟨[x21, x27, x32, x33], [], ⟨(177, -71, -83, -27), 8⟩, [⟨(-1, -1, 1, 1), 4⟩, ⟨(-3, 1, 1, 1), 4⟩, ⟨(7, -1, -5, 3), 8⟩, ⟨(1, 1, 1, -3), 4⟩]⟩
theorem ok58 : valid config c58 = true := by decide +kernel
def c59 : Chart := ⟨[x21, x29, x33, x34], [], ⟨(163, -53, -105, 31), 8⟩, [⟨(-1, -1, 1, 1), 4⟩, ⟨(-3, 1, 1, 1), 4⟩, ⟨(1, 1, -1, 1), 2⟩, ⟨(5, -3, 1, -7), 8⟩]⟩
theorem ok59 : valid config c59 = true := by decide +kernel
def c60 : Chart := ⟨[x21, x32, x33, x48], [], ⟨(27, -21, -33, 23), 8⟩, [⟨(-1, 1, 0, 0), 2⟩, ⟨(-1, -1, 3, -5), 8⟩, ⟨(5, -3, -3, 1), 4⟩, ⟨(-3, 1, 1, 1), 4⟩]⟩
theorem ok60 : valid config c60 = true := by decide +kernel
def c61 : Chart := ⟨[x21, x32, x36, x51], [x37], ⟨(-11, 9, 3, -3), 4⟩, [⟨(-1, -1, 3, -1), 8⟩, ⟨(-3, 5, 1, 1), 8⟩, ⟨(1, -1, -1, 1), 2⟩, ⟨(1, 1, 1, -3), 8⟩]⟩
theorem ok61 : valid config c61 = true := by decide +kernel
def c62 : Chart := ⟨[x21, x32, x48, x51], [x37], ⟨(1, -3, -9, 9), 4⟩, [⟨(1, 1, -3, 1), 8⟩, ⟨(-1, -1, 3, -5), 8⟩, ⟨(1, -1, -1, 1), 2⟩, ⟨(-5, 3, 3, -1), 8⟩]⟩
theorem ok62 : valid config c62 = true := by decide +kernel
def c63 : Chart := ⟨[x21, x33, x34, x48], [], ⟨(37, -11, -63, 73), 8⟩, [⟨(-1, 1, 0, 0), 2⟩, ⟨(1, -1, 0, -1), 1⟩, ⟨(1, 1, -3, 5), 8⟩, ⟨(-3, 1, 1, 1), 4⟩]⟩
theorem ok63 : valid config c63 = true := by decide +kernel
def c64 : Chart := ⟨[x21, x34, x48, x51], [x37], ⟨(17, 9, -63, 93), 8⟩, [⟨(0, 0, 0, 1), 2⟩, ⟨(-1, -1, 3, -5), 8⟩, ⟨(-1, 3, -1, 3), 4⟩, ⟨(1, -1, 0, -1), 2⟩]⟩
theorem ok64 : valid config c64 = true := by decide +kernel
def c65 : Chart := ⟨[x21, x34, x51, x54], [x37], ⟨(-29, 147, -109, 231), 8⟩, [⟨(0, 0, 0, 1), 2⟩, ⟨(-1, -1, 3, -5), 8⟩, ⟨(0, 2, -1, 2), 2⟩, ⟨(1, -3, 1, -3), 4⟩]⟩
theorem ok65 : valid config c65 = true := by decide +kernel
def c66 : Chart := ⟨[x21, x34, x40, x54], [], ⟨(-29, 203, -137, 287), 8⟩, [⟨(0, -2, 1, -3), 2⟩, ⟨(1, 1, -3, 5), 8⟩, ⟨(0, 2, -1, 2), 1⟩, ⟨(-1, -5, 3, -5), 4⟩]⟩
theorem ok66 : valid config c66 = true := by decide +kernel
def c67 : Chart := ⟨[x21, x36, x39, x51], [x37], ⟨(-31, 33, 9, -3), 8⟩, [⟨(-1, -1, 3, -1), 8⟩, ⟨(-1, 3, -1, 3), 4⟩, ⟨(3, -5, -1, -1), 8⟩, ⟨(1, 1, 1, -3), 8⟩]⟩
theorem ok67 : valid config c67 = true := by decide +kernel
def c68 : Chart := ⟨[x21, x39, x51, x54], [x37], ⟨(-59, 117, -19, 81), 8⟩, [⟨(1, 1, -3, 1), 8⟩, ⟨(-1, -1, 3, -5), 8⟩, ⟨(1, -7, 1, -3), 8⟩, ⟨(-1, 3, -1, 3), 4⟩]⟩
theorem ok68 : valid config c68 = true := by decide +kernel
def c69 : Chart := ⟨[x21, x39, x40, x54], [], ⟨(-33, 83, -13, 51), 4⟩, [⟨(-1, 3, 1, 1), 4⟩, ⟨(1, 1, -3, 5), 8⟩, ⟨(1, -7, 1, -3), 4⟩, ⟨(0, 1, 0, 0), 1⟩]⟩
theorem ok69 : valid config c69 = true := by decide +kernel
def c70 : Chart := ⟨[x25, x41, x43], [x22], ⟨(261, -171, 113, -47), 8⟩, [⟨(0, -1, 3, 2), 5⟩, ⟨(0, 0, 1, 0), 2⟩, ⟨(0, 4, -12, -3), 10⟩, ⟨(5, -3, 9, 1), 0⟩]⟩
theorem ok70 : valid config c70 = true := by decide +kernel
def c71 : Chart := ⟨[x41, x43, x57], [x22], ⟨(749, -627, 1481, 377), 8⟩, [⟨(0, 0, -1, 0), 2⟩, ⟨(0, 0, 0, -1), 2⟩, ⟨(0, -1, 3, 2), 5⟩, ⟨(-5, 3, -9, -1), 0⟩]⟩
theorem ok71 : valid config c71 = true := by decide +kernel
def c72 : Chart := ⟨[x25, x27, x41, x43], [x26, x23], ⟨(437, -291, 73, -111), 16⟩, [⟨(-7, 1, -3, 5), 16⟩, ⟨(5, -3, 9, 1), 16⟩, ⟨(-5, 3, -1, -1), 16⟩, ⟨(9, 1, -3, -3), 16⟩]⟩
theorem ok72 : valid config c72 = true := by decide +kernel
def c73 : Chart := ⟨[x25, x27, x32, x43], [x26], ⟨(73, -51, 11, -35), 4⟩, [⟨(1, 1, 1, -3), 8⟩, ⟨(5, -3, -3, 1), 8⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(-1, -1, 1, 1), 4⟩]⟩
theorem ok73 : valid config c73 = true := by decide +kernel
def c74 : Chart := ⟨[x27, x32, x43, x45], [x26], ⟨(34, -28, 3, -10), 2⟩, [⟨(3, -1, -1, -1), 4⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(-1, -1, 3, -1), 8⟩, ⟨(-1, -1, -1, 3), 8⟩]⟩
theorem ok74 : valid config c74 = true := by decide +kernel
def c75 : Chart := ⟨[x27, x41, x43, x45], [x42, x26], ⟨(367, -281, 43, -61), 16⟩, [⟨(-1, -1, 3, 3), 8⟩, ⟨(-5, 3, -1, -1), 16⟩, ⟨(1, 1, -3, 1), 8⟩, ⟨(7, -1, 3, -5), 16⟩]⟩
theorem ok75 : valid config c75 = true := by decide +kernel
def c76 : Chart := ⟨[x27, x29, x33, x45], [x28], ⟨(46, -22, -21, -1), 2⟩, [⟨(5, -3, 1, -7), 16⟩, ⟨(7, -1, -5, 3), 16⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(-1, -1, 1, 1), 4⟩]⟩
theorem ok76 : valid config c76 = true := by decide +kernel
def c77 : Chart := ⟨[x27, x29, x41, x45], [x42, x28], ⟨(433, -215, -155, 5), 16⟩, [⟨(0, 0, 0, 1), 2⟩, ⟨(-1, -1, 3, -1), 8⟩, ⟨(-5, 3, -1, -1), 16⟩, ⟨(9, 1, -3, -3), 16⟩]⟩
theorem ok77 : valid config c77 = true := by decide +kernel
def c78 : Chart := ⟨[x27, x32, x33, x45], [], ⟨(163, -85, -69, -13), 8⟩, [⟨(-3, 1, 1, 1), 4⟩, ⟨(7, -1, -5, 3), 8⟩, ⟨(-1, -1, 3, -1), 4⟩, ⟨(1, 1, -1, -1), 4⟩]⟩
theorem ok78 : valid config c78 = true := by decide +kernel
def c79 : Chart := ⟨[x29, x33, x34, x45], [], ⟨(149, -67, -91, 45), 8⟩, [⟨(-3, 1, 1, 1), 4⟩, ⟨(0, 0, 0, 1), 1⟩, ⟨(5, -3, 1, -7), 8⟩, ⟨(1, 1, -1, -1), 4⟩]⟩
theorem ok79 : valid config c79 = true := by decide +kernel
def c80 : Chart := ⟨[x30, x32, x36, x46], [x31], ⟨(-39, 1, 109, -75), 8⟩, [⟨(1, 1, 1, -3), 8⟩, ⟨(1, -1, -1, 0), 2⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(-1, -1, 1, 1), 4⟩]⟩
theorem ok80 : valid config c80 = true := by decide +kernel
def c81 : Chart := ⟨[x30, x32, x43, x46], [x31], ⟨(-23, -15, 109, -75), 8⟩, [⟨(-1, -1, -1, 3), 8⟩, ⟨(0, 0, 1, 0), 2⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(3, -1, -1, -1), 4⟩]⟩
theorem ok81 : valid config c81 = true := by decide +kernel
def c82 : Chart := ⟨[x30, x36, x39, x46], [x31], ⟨(-51, 13, 121, -75), 8⟩, [⟨(1, 1, 1, -3), 8⟩, ⟨(1, -1, -2, 0), 2⟩, ⟨(-1, 1, 1, 0), 2⟩, ⟨(-1, -1, 1, 1), 4⟩]⟩
theorem ok82 : valid config c82 = true := by decide +kernel
def c83 : Chart := ⟨[x30, x39, x46, x52], [x49, x35], ⟨(-73, 35, 165, -75), 8⟩, [⟨(-1, -1, -1, 3), 8⟩, ⟨(0, 0, 1, 0), 2⟩, ⟨(0, 2, 1, -1), 4⟩, ⟨(1, -1, -2, 0), 4⟩]⟩
theorem ok83 : valid config c83 = true := by decide +kernel
def c84 : Chart := ⟨[x32, x33, x45, x48], [], ⟨(55, -49, -33, 23), 8⟩, [⟨(1, 1, -3, 5), 8⟩, ⟨(-1, -1, 3, -1), 4⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(3, -1, -1, -1), 4⟩]⟩
theorem ok84 : valid config c84 = true := by decide +kernel
def c85 : Chart := ⟨[x32, x36, x46, x51], [x47], ⟨(-13, -3, 24, -9), 2⟩, [⟨(1, -1, -1, 0), 2⟩, ⟨(-3, 5, 1, -3), 8⟩, ⟨(-1, -1, 3, -1), 8⟩, ⟨(-1, -1, -1, 3), 8⟩]⟩
theorem ok85 : valid config c85 = true := by decide +kernel
def c86 : Chart := ⟨[x32, x43, x45, x48], [x44], ⟨(7, -19, 12, -1), 2⟩, [⟨(1, 1, -3, -3), 8⟩, ⟨(-1, -1, 3, -1), 8⟩, ⟨(5, -3, -3, 1), 8⟩, ⟨(-3, 1, 1, 1), 4⟩]⟩
theorem ok86 : valid config c86 = true := by decide +kernel
def c87 : Chart := ⟨[x32, x43, x46, x51], [x47], ⟨(-10, -8, 23, -6), 2⟩, [⟨(-1, -1, 3, 3), 8⟩, ⟨(-3, 5, 1, -3), 8⟩, ⟨(1, -1, -1, 1), 2⟩, ⟨(1, 1, 1, -3), 8⟩]⟩
theorem ok87 : valid config c87 = true := by decide +kernel
def c88 : Chart := ⟨[x32, x43, x48, x51], [x47], ⟨(-8, -10, 21, -4), 2⟩, [⟨(1, 1, -3, -3), 8⟩, ⟨(-1, -1, 3, -1), 8⟩, ⟨(1, -1, -1, 1), 2⟩, ⟨(-5, 3, 3, -1), 8⟩]⟩
theorem ok88 : valid config c88 = true := by decide +kernel
def c89 : Chart := ⟨[x33, x34, x45, x48], [], ⟨(65, -39, -63, 73), 8⟩, [⟨(0, 0, 0, 1), 1⟩, ⟨(-1, -1, 3, -5), 8⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(3, -1, -1, -1), 4⟩]⟩
theorem ok89 : valid config c89 = true := by decide +kernel
def c90 : Chart := ⟨[x34, x40, x54, x56], [], ⟨(-29, 595, -333, 875), 8⟩, [⟨(1, 1, -3, 5), 8⟩, ⟨(0, 0, 0, -1), 1⟩, ⟨(-1, -5, 3, -5), 4⟩, ⟨(0, 2, -1, 3), 2⟩]⟩
theorem ok90 : valid config c90 = true := by decide +kernel
def c91 : Chart := ⟨[x36, x39, x46, x51], [x47], ⟨(-16, 0, 27, -9), 2⟩, [⟨(5, -3, -7, -3), 8⟩, ⟨(-1, 1, 1, 0), 2⟩, ⟨(-1, -1, 3, -1), 8⟩, ⟨(-1, -1, -1, 3), 8⟩]⟩
theorem ok91 : valid config c91 = true := by decide +kernel
def c92 : Chart := ⟨[x39, x40, x54, x55], [], ⟨(-75, 209, 29, 93), 4⟩, [⟨(-1, 7, -1, 7), 8⟩, ⟨(0, -2, 1, -1), 2⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -3, -1, -1), 4⟩]⟩
theorem ok92 : valid config c92 = true := by decide +kernel
def c93 : Chart := ⟨[x39, x46, x51, x52], [x49, x47], ⟨(-183, 33, 293, -39), 16⟩, [⟨(1, 1, -3, -3), 8⟩, ⟨(3, -5, -1, -5), 16⟩, ⟨(-1, -1, -1, 3), 8⟩, ⟨(-5, 3, 7, 3), 16⟩]⟩
theorem ok93 : valid config c93 = true := by decide +kernel
def c94 : Chart := ⟨[x39, x51, x52], [x50], ⟨(-75, 23, 112, -4), 6⟩, [⟨(0, -2, 2, 1), 6⟩, ⟨(0, 2, 1, -1), 6⟩, ⟨(0, 1, -1, 1), 3⟩, ⟨(3, -5, -1, -5), 0⟩]⟩
theorem ok94 : valid config c94 = true := by decide +kernel
def c95 : Chart := ⟨[x39, x51, x52, x54], [x53], ⟨(-117, 59, 155, 23), 8⟩, [⟨(-1, -1, 3, 3), 8⟩, ⟨(-1, 3, 1, 1), 4⟩, ⟨(1, 1, -3, 1), 8⟩, ⟨(3, -5, -1, -5), 8⟩]⟩
theorem ok95 : valid config c95 = true := by decide +kernel
def c96 : Chart := ⟨[x39, x52, x54, x55], [x53], ⟨(-75, 79, 94, 28), 4⟩, [⟨(1, 1, -3, -3), 8⟩, ⟨(0, -2, 1, -1), 4⟩, ⟨(0, -2, -1, 1), 4⟩, ⟨(-1, 3, 1, 1), 4⟩]⟩
theorem ok96 : valid config c96 = true := by decide +kernel
def c97 : Chart := ⟨[x40, x54, x55, x62], [], ⟨(-155, 453, 53, 221), 8⟩, [⟨(0, -2, 1, -1), 2⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(0, 2, -1, 3), 2⟩, ⟨(1, -7, 1, -7), 8⟩]⟩
theorem ok97 : valid config c97 = true := by decide +kernel
def c98 : Chart := ⟨[x40, x54, x56, x62], [], ⟨(-155, 469, 45, 245), 8⟩, [⟨(0, 0, 0, -1), 1⟩, ⟨(0, -1, 0, 0), 1⟩, ⟨(0, 2, -1, 3), 2⟩, ⟨(-1, -1, 3, -5), 8⟩]⟩
theorem ok98 : valid config c98 = true := by decide +kernel
def c99 : Chart := ⟨[x41, x43, x45, x58], [x44, x42], ⟨(95, -229, 287, 235), 8⟩, [⟨(-1, 1, -1, -1), 4⟩, ⟨(0, 0, 0, 1), 2⟩, ⟨(1, -1, 3, 1), 4⟩, ⟨(1, 1, -3, -3), 8⟩]⟩
theorem ok99 : valid config c99 = true := by decide +kernel
def c100 : Chart := ⟨[x41, x43, x57, x58], [x44], ⟨(109, -243, 329, 249), 8⟩, [⟨(0, 0, -1, 0), 2⟩, ⟨(0, 0, 0, -1), 2⟩, ⟨(1, -1, 3, 1), 2⟩, ⟨(-5, 3, -9, -1), 8⟩]⟩
theorem ok100 : valid config c100 = true := by decide +kernel
def c101 : Chart := ⟨[x43, x45, x48, x58], [x44], ⟨(-15, -119, 177, 125), 8⟩, [⟨(0, 0, 0, -1), 2⟩, ⟨(1, -1, 0, 1), 2⟩, ⟨(-1, 1, -1, -1), 2⟩, ⟨(-1, -1, 3, 3), 8⟩]⟩
theorem ok101 : valid config c101 = true := by decide +kernel
def c102 : Chart := ⟨[x43, x46, x51, x58], [x47], ⟨(-71, -63, 185, 69), 8⟩, [⟨(-1, 1, 1, 0), 2⟩, ⟨(1, -1, -1, 1), 2⟩, ⟨(0, 0, 1, 0), 2⟩, ⟨(1, 1, -3, -3), 8⟩]⟩
theorem ok102 : valid config c102 = true := by decide +kernel
def c103 : Chart := ⟨[x43, x48, x51, x58], [x47], ⟨(-63, -71, 177, 77), 8⟩, [⟨(0, 0, 0, -1), 2⟩, ⟨(1, -1, -1, 1), 2⟩, ⟨(-1, 1, 0, -1), 2⟩, ⟨(-1, -1, 3, 3), 8⟩]⟩
theorem ok103 : valid config c103 = true := by decide +kernel
def c104 : Chart := ⟨[x46, x51, x52, x58], [x49, x47], ⟨(-121, -13, 235, 69), 8⟩, [⟨(1, -1, -1, -2), 4⟩, ⟨(0, 0, -1, 0), 2⟩, ⟨(-1, 1, 1, 0), 4⟩, ⟨(-1, -1, 3, 3), 8⟩]⟩
theorem ok104 : valid config c104 = true := by decide +kernel
def c105 : Chart := ⟨[x51, x52, x58], [x50], ⟨(-131, -3, 245, 89), 8⟩, [⟨(0, 0, -1, 0), 2⟩, ⟨(0, 0, 0, -1), 2⟩, ⟨(0, -2, 2, 1), 8⟩, ⟨(-1, 1, 1, 2), 0⟩]⟩
theorem ok105 : valid config c105 = true := by decide +kernel
def c106 : Chart := ⟨[x51, x52, x54, x60], [x53], ⟨(-37, 7, 62, 29), 2⟩, [⟨(-1, 3, 1, 1), 4⟩, ⟨(0, 0, 0, 1), 2⟩, ⟨(1, -3, 1, -1), 4⟩, ⟨(1, 1, -3, -3), 8⟩]⟩
theorem ok106 : valid config c106 = true := by decide +kernel
def c107 : Chart := ⟨[x51, x52, x58, x60], [x59, x53], ⟨(-141, 7, 255, 109), 8⟩, [⟨(0, 0, -1, 0), 2⟩, ⟨(0, 0, 0, -1), 2⟩, ⟨(1, -3, 1, -1), 8⟩, ⟨(-1, 1, 1, 2), 4⟩]⟩
theorem ok107 : valid config c107 = true := by decide +kernel
def c108 : Chart := ⟨[x52, x54, x55, x62], [x53], ⟨(-155, 153, 203, 71), 8⟩, [⟨(0, -2, 1, -1), 4⟩, ⟨(0, -2, -1, 1), 4⟩, ⟨(0, 2, -1, -1), 2⟩, ⟨(-1, -1, 3, 3), 8⟩]⟩
theorem ok108 : valid config c108 = true := by decide +kernel
def c109 : Chart := ⟨[x52, x54, x60, x62], [x61, x53], ⟨(-155, 49, 255, 123), 8⟩, [⟨(0, 0, 0, 1), 2⟩, ⟨(0, 0, 1, 0), 2⟩, ⟨(0, 2, -1, -1), 4⟩, ⟨(1, -3, -1, -1), 8⟩]⟩
theorem ok109 : valid config c109 = true := by decide +kernel
end Nine.Fork
