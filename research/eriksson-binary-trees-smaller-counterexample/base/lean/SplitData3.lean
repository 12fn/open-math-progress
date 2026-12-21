import SplitData2
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
noncomputable section
namespace Nine.Split
def c110 : Chart := ⟨[x5, x35, x48], [x52], ⟨(-55, -95, 137, -255), 80⟩, [⟨(0, 0, -1, 0), 5⟩, ⟨(0, 10, 9, -15), 50⟩, ⟨(0, -20, -3, 5), 50⟩, ⟨(-25, 15, -9, 15), 0⟩]⟩
theorem ok110 : valid config c110 = true := by decide +kernel
def c111 : Chart := ⟨[x5, x35, x48, x61], [x60, x55], ⟨(-185, 15, 51, -105), 60⟩, [⟨(0, 0, -1, 0), 5⟩, ⟨(-5, 15, 9, -15), 60⟩, ⟨(1, -3, 0, 0), 6⟩, ⟨(-25, 15, -9, 15), 120⟩]⟩
theorem ok111 : valid config c111 = true := by decide +kernel
def c112 : Chart := ⟨[x5, x35, x61, x63], [x62, x55, x54], ⟨(-90, 90, 17, -35), 20⟩, [⟨(0, 0, -1, 0), 5⟩, ⟨(0, 0, 3, -5), 20⟩, ⟨(0, -20, -3, 5), 40⟩, ⟨(-1, 3, 0, 0), 8⟩]⟩
theorem ok112 : valid config c112 = true := by decide +kernel
def c113 : Chart := ⟨[x5, x48, x58, x59], [x37], ⟨(-65, -105, -17, 15), 40⟩, [⟨(0, 0, -1, 0), 5⟩, ⟨(0, 0, 3, -5), 10⟩, ⟨(1, -1, 0, 0), 2⟩, ⟨(-25, 15, -9, 15), 40⟩]⟩
theorem ok113 : valid config c113 = true := by decide +kernel
def c114 : Chart := ⟨[x5, x48, x59, x61], [x60, x37], ⟨(-95, -75, -17, 15), 40⟩, [⟨(0, 0, -1, 0), 5⟩, ⟨(0, 0, 3, -5), 10⟩, ⟨(5, -15, -9, 15), 40⟩, ⟨(-1, 1, 0, 0), 4⟩]⟩
theorem ok114 : valid config c114 = true := by decide +kernel
def c115 : Chart := ⟨[x5, x48, x58, x59], [x38], ⟨(-65, -105, -17, 15), 40⟩, [⟨(0, 0, -1, 0), 5⟩, ⟨(0, 0, 3, -5), 10⟩, ⟨(1, -1, 0, 0), 2⟩, ⟨(-25, 15, -9, 15), 40⟩]⟩
theorem ok115 : valid config c115 = true := by decide +kernel
def c116 : Chart := ⟨[x5, x48, x59, x61], [x60, x38], ⟨(-95, -75, -17, 15), 40⟩, [⟨(0, 0, -1, 0), 5⟩, ⟨(0, 0, 3, -5), 10⟩, ⟨(5, -15, -9, 15), 40⟩, ⟨(-1, 1, 0, 0), 4⟩]⟩
theorem ok116 : valid config c116 = true := by decide +kernel
def c117 : Chart := ⟨[x5, x48, x58], [x49], ⟨(15, -45, 7, -15), 10⟩, [⟨(0, 0, -1, 0), 5⟩, ⟨(0, 0, 3, -5), 10⟩, ⟨(0, -10, -9, 15), 50⟩, ⟨(-25, 15, -9, 15), 0⟩]⟩
theorem ok117 : valid config c117 = true := by decide +kernel
def c118 : Chart := ⟨[x5, x48, x58], [x52], ⟨(15, -45, 7, -15), 10⟩, [⟨(0, 0, -1, 0), 5⟩, ⟨(0, 0, 3, -5), 10⟩, ⟨(0, -10, -9, 15), 50⟩, ⟨(-25, 15, -9, 15), 0⟩]⟩
theorem ok118 : valid config c118 = true := by decide +kernel
def c119 : Chart := ⟨[x5, x48, x58, x59], [x55], ⟨(-65, -105, -17, 15), 40⟩, [⟨(0, 0, -1, 0), 5⟩, ⟨(0, 0, 3, -5), 10⟩, ⟨(1, -1, 0, 0), 2⟩, ⟨(-25, 15, -9, 15), 40⟩]⟩
theorem ok119 : valid config c119 = true := by decide +kernel
def c120 : Chart := ⟨[x5, x48, x59, x61], [x60, x55], ⟨(-95, -75, -17, 15), 40⟩, [⟨(0, 0, -1, 0), 5⟩, ⟨(0, 0, 3, -5), 10⟩, ⟨(5, -15, -9, 15), 40⟩, ⟨(-1, 1, 0, 0), 4⟩]⟩
theorem ok120 : valid config c120 = true := by decide +kernel
def c121 : Chart := ⟨[x6, x11, x22, x58], [x25, x7], ⟨(545, -471, 105, -63), 40⟩, [⟨(5, -3, 0, 6), 30⟩, ⟨(5, -3, 5, 1), 20⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(1, 0, 0, 0), 3⟩]⟩
theorem ok121 : valid config c121 = true := by decide +kernel
def c122 : Chart := ⟨[x6, x11, x22, x58], [x45, x7], ⟨(545, -471, 105, -63), 40⟩, [⟨(5, -3, 0, 6), 30⟩, ⟨(5, -3, 5, 1), 20⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(1, 0, 0, 0), 3⟩]⟩
theorem ok122 : valid config c122 = true := by decide +kernel
def c123 : Chart := ⟨[x6, x11, x22, x58], [x25, x8], ⟨(545, -471, 105, -63), 40⟩, [⟨(5, -3, 0, 6), 30⟩, ⟨(5, -3, 5, 1), 20⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(1, 0, 0, 0), 3⟩]⟩
theorem ok123 : valid config c123 = true := by decide +kernel
def c124 : Chart := ⟨[x6, x11, x22, x58], [x45, x8], ⟨(545, -471, 105, -63), 40⟩, [⟨(5, -3, 0, 6), 30⟩, ⟨(5, -3, 5, 1), 20⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(1, 0, 0, 0), 3⟩]⟩
theorem ok124 : valid config c124 = true := by decide +kernel
def c125 : Chart := ⟨[x6, x11, x22, x58], [x25, x9], ⟨(545, -471, 105, -63), 40⟩, [⟨(5, -3, 0, 6), 30⟩, ⟨(5, -3, 5, 1), 20⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(1, 0, 0, 0), 3⟩]⟩
theorem ok125 : valid config c125 = true := by decide +kernel
def c126 : Chart := ⟨[x6, x11, x22, x58], [x45, x9], ⟨(545, -471, 105, -63), 40⟩, [⟨(5, -3, 0, 6), 30⟩, ⟨(5, -3, 5, 1), 20⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(1, 0, 0, 0), 3⟩]⟩
theorem ok126 : valid config c126 = true := by decide +kernel
def c127 : Chart := ⟨[x6, x11, x22, x58], [x25, x10], ⟨(545, -471, 105, -63), 40⟩, [⟨(5, -3, 0, 6), 30⟩, ⟨(5, -3, 5, 1), 20⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(1, 0, 0, 0), 3⟩]⟩
theorem ok127 : valid config c127 = true := by decide +kernel
def c128 : Chart := ⟨[x6, x11, x22, x58], [x45, x10], ⟨(545, -471, 105, -63), 40⟩, [⟨(5, -3, 0, 6), 30⟩, ⟨(5, -3, 5, 1), 20⟩, ⟨(-5, 3, -1, -1), 8⟩, ⟨(1, 0, 0, 0), 3⟩]⟩
theorem ok128 : valid config c128 = true := by decide +kernel
def c129 : Chart := ⟨[x6, x21, x22, x58], [x25], ⟨(237, -171, 149, 13), 8⟩, [⟨(-5, 3, -3, -3), 12⟩, ⟨(5, -3, 5, 1), 4⟩, ⟨(-5, 3, -9, -1), 8⟩, ⟨(-1, 0, 0, 0), 3⟩]⟩
theorem ok129 : valid config c129 = true := by decide +kernel
def c130 : Chart := ⟨[x6, x21, x22, x58], [x45], ⟨(237, -171, 149, 13), 8⟩, [⟨(-5, 3, -3, -3), 12⟩, ⟨(5, -3, 5, 1), 4⟩, ⟨(-5, 3, -9, -1), 8⟩, ⟨(-1, 0, 0, 0), 3⟩]⟩
theorem ok130 : valid config c130 = true := by decide +kernel
def c131 : Chart := ⟨[x11, x16, x29, x61], [x50], ⟨(-12, 0, -35, 127), 4⟩, [⟨(-1, 3, -2, 8), 4⟩, ⟨(1, -3, 2, -4), 4⟩, ⟨(0, 0, 1, -5), 4⟩, ⟨(1, 1, -1, 3), 8⟩]⟩
theorem ok131 : valid config c131 = true := by decide +kernel
def c132 : Chart := ⟨[x11, x22, x24, x58], [x45, x23], ⟨(451, -357, 63, 111), 24⟩, [⟨(-5, 3, -3, -3), 12⟩, ⟨(5, -3, 3, -9), 24⟩, ⟨(5, -3, 0, 6), 12⟩, ⟨(-1, 0, 0, 0), 3⟩]⟩
theorem ok132 : valid config c132 = true := by decide +kernel
def c133 : Chart := ⟨[x11, x22, x58], [x25, x23], ⟨(249, -207, 42, 12), 16⟩, [⟨(0, 0, -1, 1), 4⟩, ⟨(0, 0, 1, -5), 8⟩, ⟨(0, -1, 0, 2), 5⟩, ⟨(-5, 3, 0, -6), 0⟩]⟩
theorem ok133 : valid config c133 = true := by decide +kernel
def c134 : Chart := ⟨[x11, x22, x24, x58], [x27], ⟨(451, -357, 63, 111), 24⟩, [⟨(-5, 3, -3, -3), 12⟩, ⟨(5, -3, 3, -9), 24⟩, ⟨(5, -3, 0, 6), 12⟩, ⟨(-1, 0, 0, 0), 3⟩]⟩
theorem ok134 : valid config c134 = true := by decide +kernel
def c135 : Chart := ⟨[x11, x22, x24, x58], [x28], ⟨(451, -357, 63, 111), 24⟩, [⟨(-5, 3, -3, -3), 12⟩, ⟨(5, -3, 3, -9), 24⟩, ⟨(5, -3, 0, 6), 12⟩, ⟨(-1, 0, 0, 0), 3⟩]⟩
theorem ok135 : valid config c135 = true := by decide +kernel
def c136 : Chart := ⟨[x11, x24, x58], [x47, x23], ⟨(61, -51, 2, 44), 4⟩, [⟨(0, 0, 0, 1), 1⟩, ⟨(0, 0, 1, -5), 4⟩, ⟨(0, 1, -1, 3), 5⟩, ⟨(5, -3, 3, -9), 0⟩]⟩
theorem ok136 : valid config c136 = true := by decide +kernel
def c137 : Chart := ⟨[x11, x24, x29, x58], [x47], ⟨(37, -51, -47, 241), 8⟩, [⟨(0, 0, 0, -1), 1⟩, ⟨(5, -3, 1, 1), 8⟩, ⟨(-5, 3, -3, 9), 8⟩, ⟨(-1, -1, 1, -3), 8⟩]⟩
theorem ok137 : valid config c137 = true := by decide +kernel
def c138 : Chart := ⟨[x11, x29, x58, x59], [x50], ⟨(-13, -21, -57, 231), 8⟩, [⟨(0, 0, 0, 1), 1⟩, ⟨(0, 0, 1, -5), 4⟩, ⟨(-2, 2, -1, 1), 4⟩, ⟨(5, -3, 1, 1), 8⟩]⟩
theorem ok138 : valid config c138 = true := by decide +kernel
def c139 : Chart := ⟨[x11, x29, x59, x61], [x60, x50], ⟨(-19, -15, -60, 234), 8⟩, [⟨(0, 0, 0, 1), 1⟩, ⟨(0, 0, 1, -5), 4⟩, ⟨(-1, 3, -2, 4), 8⟩, ⟨(2, -2, 1, -1), 8⟩]⟩
theorem ok139 : valid config c139 = true := by decide +kernel
def c140 : Chart := ⟨[x11, x58], [x46], ⟨(253, -267, 9, 105), 32⟩, [⟨(0, 0, 0, 1), 1⟩, ⟨(0, 1, 0, -2), 5⟩, ⟨(5, -3, 0, 6), 0⟩, ⟨(0, 0, 1, -5), 0⟩]⟩
theorem ok140 : valid config c140 = true := by decide +kernel
def c141 : Chart := ⟨[x16, x29, x34, x61], [x50], ⟨(-14, 6, -39, 143), 4⟩, [⟨(0, 0, 0, -1), 1⟩, ⟨(1, -3, 1, -3), 4⟩, ⟨(-1, 3, -2, 8), 4⟩, ⟨(-1, -1, 1, -3), 8⟩]⟩
theorem ok141 : valid config c141 = true := by decide +kernel
def c142 : Chart := ⟨[x16, x34, x39, x63], [x56], ⟨(-18, 42, -55, 191), 4⟩, [⟨(0, 0, 0, -1), 1⟩, ⟨(0, -4, 1, -1), 4⟩, ⟨(0, 2, -1, 3), 2⟩, ⟨(-1, -1, 1, -3), 8⟩]⟩
theorem ok142 : valid config c142 = true := by decide +kernel
def c143 : Chart := ⟨[x16, x34, x61, x63], [x62, x50], ⟨(-18, 18, -43, 155), 4⟩, [⟨(0, 0, 0, 1), 1⟩, ⟨(0, 0, 1, -5), 4⟩, ⟨(0, 2, -1, 3), 4⟩, ⟨(1, -3, 1, -3), 8⟩]⟩
theorem ok143 : valid config c143 = true := by decide +kernel
def c144 : Chart := ⟨[x16, x34, x63], [x53], ⟨(-18, 30, -49, 173), 4⟩, [⟨(0, 0, 0, -1), 1⟩, ⟨(0, 0, -1, 5), 4⟩, ⟨(-2, 0, 1, -3), 16⟩, ⟨(0, -2, 1, -3), 0⟩]⟩
theorem ok144 : valid config c144 = true := by decide +kernel
def c145 : Chart := ⟨[x16, x39, x57, x63], [], ⟨(-9, 119, -52, 120), 2⟩, [⟨(0, 0, 0, -1), 1⟩, ⟨(0, -1, 0, 1), 1⟩, ⟨(0, 4, -1, 1), 2⟩, ⟨(-1, -9, 3, -5), 8⟩]⟩
theorem ok145 : valid config c145 = true := by decide +kernel
def c146 : Chart := ⟨[x21, x22, x43, x58], [], ⟨(377, -255, 233, 97), 8⟩, [⟨(0, 0, -1, 1), 2⟩, ⟨(5, -3, 9, 1), 8⟩, ⟨(-5, 3, -3, -3), 4⟩, ⟨(3, -1, 1, 1), 4⟩]⟩
theorem ok146 : valid config c146 = true := by decide +kernel
def c147 : Chart := ⟨[x22, x24, x43, x58], [x23], ⟨(377, -255, 157, 173), 8⟩, [⟨(5, -3, 3, 7), 8⟩, ⟨(0, 0, 1, -1), 4⟩, ⟨(-5, 3, -3, -3), 4⟩, ⟨(3, -1, 1, 1), 4⟩]⟩
theorem ok147 : valid config c147 = true := by decide +kernel
def c148 : Chart := ⟨[x24, x43, x44, x58], [], ⟨(417, -279, 181, 229), 8⟩, [⟨(-5, 3, -5, -5), 8⟩, ⟨(0, 0, 0, -1), 1⟩, ⟨(5, -3, 3, 7), 4⟩, ⟨(-3, 1, -1, -1), 4⟩]⟩
theorem ok148 : valid config c148 = true := by decide +kernel
end Nine.Split
