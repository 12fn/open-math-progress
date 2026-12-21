import CombData2
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
noncomputable section
namespace Nine.Comb
def c110 : Chart := ⟨[x29, x34, x35, x48], [], ⟨(85, -27, -87, 65), 8⟩, [⟨(-3, 1, 1, 1), 4⟩, ⟨(3, -1, -1, 3), 4⟩, ⟨(-1, -1, 3, -5), 8⟩, ⟨(1, 1, -1, -1), 4⟩]⟩
theorem ok110 : valid config c110 = true := by decide +kernel
def c111 : Chart := ⟨[x31, x36, x50, x61], [x32], ⟨(15, -49, 119, -49), 8⟩, [⟨(-2, 2, -1, 1), 4⟩, ⟨(1, -1, 0, 0), 2⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(1, 1, -5, -1), 8⟩]⟩
theorem ok111 : valid config c111 = true := by decide +kernel
def c112 : Chart := ⟨[x31, x36, x61], [x49], ⟨(15, -49, 255, -49), 8⟩, [⟨(2, -2, 0, -1), 4⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(-1, -1, 0, 1), 8⟩, ⟨(0, 0, -1, 0), 0⟩]⟩
theorem ok112 : valid config c112 = true := by decide +kernel
def c113 : Chart := ⟨[x31, x47, x60, x61], [x46], ⟨(59, -93, 159, -49), 8⟩, [⟨(0, 0, -1, 1), 4⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(-1, 1, -2, 0), 2⟩, ⟨(5, -3, 3, -1), 8⟩]⟩
theorem ok113 : valid config c113 = true := by decide +kernel
def c114 : Chart := ⟨[x34, x35, x39, x51], [], ⟨(41, 9, -83, 69), 8⟩, [⟨(1, -1, 0, -2), 2⟩, ⟨(1, 1, -3, 5), 8⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(-1, -1, 1, 1), 4⟩]⟩
theorem ok114 : valid config c114 = true := by decide +kernel
def c115 : Chart := ⟨[x34, x35, x48, x51], [], ⟨(73, -23, -83, 69), 8⟩, [⟨(0, 0, 0, 1), 1⟩, ⟨(-1, -1, 3, -5), 8⟩, ⟨(-1, 1, 0, 0), 2⟩, ⟨(3, -1, -1, -1), 4⟩]⟩
theorem ok115 : valid config c115 = true := by decide +kernel
def c116 : Chart := ⟨[x35, x39, x43, x57], [], ⟨(-65, 151, -101, 299), 8⟩, [⟨(-1, -1, 3, -5), 8⟩, ⟨(0, 2, -1, 3), 2⟩, ⟨(0, -2, 1, -1), 2⟩, ⟨(1, 1, -1, -1), 4⟩]⟩
theorem ok116 : valid config c116 = true := by decide +kernel
def c117 : Chart := ⟨[x35, x39, x51, x54], [], ⟨(-51, 101, -83, 253), 8⟩, [⟨(1, 1, -3, 5), 8⟩, ⟨(0, 0, 0, -1), 1⟩, ⟨(1, -3, 1, -3), 4⟩, ⟨(-1, 1, 0, 2), 2⟩]⟩
theorem ok117 : valid config c117 = true := by decide +kernel
def c118 : Chart := ⟨[x35, x39, x54, x57], [], ⟨(-65, 143, -97, 295), 8⟩, [⟨(1, 1, -3, 5), 8⟩, ⟨(0, 0, 0, -1), 1⟩, ⟨(0, -2, 1, -1), 2⟩, ⟨(-1, 3, -1, 3), 4⟩]⟩
theorem ok118 : valid config c118 = true := by decide +kernel
def c119 : Chart := ⟨[x35, x40, x43, x57], [], ⟨(-65, 167, -109, 323), 8⟩, [⟨(1, -7, 1, -7), 8⟩, ⟨(0, 2, -1, 3), 2⟩, ⟨(0, 0, 0, -1), 1⟩, ⟨(-1, -1, 1, 1), 4⟩]⟩
theorem ok119 : valid config c119 = true := by decide +kernel
def c120 : Chart := ⟨[x36, x42, x53, x62], [x37], ⟨(-13, 13, 26, -6), 2⟩, [⟨(0, 0, -1, 1), 4⟩, ⟨(3, -5, -1, -1), 8⟩, ⟨(-3, 5, 5, 1), 4⟩, ⟨(2, -2, -3, -1), 4⟩]⟩
theorem ok120 : valid config c120 = true := by decide +kernel
def c121 : Chart := ⟨[x36, x42, x56, x62], [x37], ⟨(-16, 18, 31, -5), 2⟩, [⟨(0, 0, 1, -1), 4⟩, ⟨(3, -5, -9, -1), 8⟩, ⟨(-3, 5, 5, 1), 4⟩, ⟨(1, -3, -2, 0), 4⟩]⟩
theorem ok121 : valid config c121 = true := by decide +kernel
def c122 : Chart := ⟨[x36, x42, x56, x65], [x37], ⟨(-103, 189, 202, -20), 8⟩, [⟨(0, 0, -1, 1), 4⟩, ⟨(0, -4, 3, 1), 8⟩, ⟨(0, 4, 1, -1), 4⟩, ⟨(1, -3, -2, 0), 8⟩]⟩
theorem ok122 : valid config c122 = true := by decide +kernel
def c123 : Chart := ⟨[x36, x50, x53, x62], [x37], ⟨(-5, -9, 45, -19), 4⟩, [⟨(0, 0, 1, -1), 4⟩, ⟨(3, -5, -1, -1), 8⟩, ⟨(-3, 5, -7, 1), 8⟩, ⟨(-1, -1, 5, 1), 8⟩]⟩
theorem ok123 : valid config c123 = true := by decide +kernel
def c124 : Chart := ⟨[x36, x50, x61, x62], [x37], ⟨(-1, -33, 111, -41), 8⟩, [⟨(0, 0, -1, 1), 4⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(-3, 5, -7, 1), 8⟩, ⟨(2, -2, 1, -1), 4⟩]⟩
theorem ok124 : valid config c124 = true := by decide +kernel
def c125 : Chart := ⟨[x36, x56, x62, x63], [x37], ⟨(-41, 51, 89, -7), 4⟩, [⟨(0, 0, -1, 1), 4⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(-1, 3, 2, 0), 4⟩, ⟨(3, -5, -9, -1), 8⟩]⟩
theorem ok125 : valid config c125 = true := by decide +kernel
def c126 : Chart := ⟨[x36, x56, x63, x65], [x37], ⟨(-103, 165, 220, -14), 8⟩, [⟨(0, 0, -1, 1), 4⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(0, 4, -3, -1), 8⟩, ⟨(1, -3, -2, 0), 8⟩]⟩
theorem ok126 : valid config c126 = true := by decide +kernel
def c127 : Chart := ⟨[x36, x42, x56, x65], [x41], ⟨(-103, 189, 202, -20), 8⟩, [⟨(0, 0, -1, 1), 4⟩, ⟨(0, -4, 3, 1), 8⟩, ⟨(0, 4, 1, -1), 4⟩, ⟨(1, -3, -2, 0), 8⟩]⟩
theorem ok127 : valid config c127 = true := by decide +kernel
def c128 : Chart := ⟨[x36, x56, x63, x65], [x41], ⟨(-103, 165, 220, -14), 8⟩, [⟨(0, 0, -1, 1), 4⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(0, 4, -3, -1), 8⟩, ⟨(1, -3, -2, 0), 8⟩]⟩
theorem ok128 : valid config c128 = true := by decide +kernel
def c129 : Chart := ⟨[x36, x42, x56, x65], [x58], ⟨(-103, 189, 202, -20), 8⟩, [⟨(0, 0, -1, 1), 4⟩, ⟨(0, -4, 3, 1), 8⟩, ⟨(0, 4, 1, -1), 4⟩, ⟨(1, -3, -2, 0), 8⟩]⟩
theorem ok129 : valid config c129 = true := by decide +kernel
def c130 : Chart := ⟨[x36, x61, x62], [x49], ⟨(-1, -33, 247, -41), 8⟩, [⟨(0, 0, 0, 1), 4⟩, ⟨(-3, 5, 0, 1), 8⟩, ⟨(2, -2, 0, -1), 4⟩, ⟨(0, 0, 1, 0), 0⟩]⟩
theorem ok130 : valid config c130 = true := by decide +kernel
def c131 : Chart := ⟨[x36, x62, x63], [x52], ⟨(-41, 51, 157, -7), 4⟩, [⟨(0, 0, 0, 1), 4⟩, ⟨(-1, 3, 0, 0), 4⟩, ⟨(3, -5, 0, -1), 8⟩, ⟨(0, 0, 1, 0), 0⟩]⟩
theorem ok131 : valid config c131 = true := by decide +kernel
def c132 : Chart := ⟨[x36, x63, x65], [x64, x52], ⟨(-103, 165, 254, -14), 8⟩, [⟨(0, 0, 0, 1), 4⟩, ⟨(0, 4, 0, -1), 8⟩, ⟨(1, -3, 0, 0), 8⟩, ⟨(0, 0, 1, 0), 0⟩]⟩
theorem ok132 : valid config c132 = true := by decide +kernel
def c133 : Chart := ⟨[x36, x56, x63, x65], [x64], ⟨(-103, 165, 220, -14), 8⟩, [⟨(0, 0, -1, 1), 4⟩, ⟨(0, 0, 1, 0), 1⟩, ⟨(0, 4, -3, -1), 8⟩, ⟨(1, -3, -2, 0), 8⟩]⟩
theorem ok133 : valid config c133 = true := by decide +kernel
def c134 : Chart := ⟨[x39, x42, x43, x56], [], ⟨(-21, 33, -9, 45), 2⟩, [⟨(-1, 3, 1, 1), 4⟩, ⟨(-1, -1, -1, 7), 8⟩, ⟨(1, -3, 1, -3), 4⟩, ⟨(1, 1, -1, -1), 4⟩]⟩
theorem ok134 : valid config c134 = true := by decide +kernel
def c135 : Chart := ⟨[x39, x42, x51, x62], [], ⟨(-29, 31, -7, 53), 4⟩, [⟨(-3, 5, -3, 9), 4⟩, ⟨(3, -5, 3, -13), 8⟩, ⟨(3, -5, 1, -7), 4⟩, ⟨(-1, 1, 0, 2), 2⟩]⟩
theorem ok135 : valid config c135 = true := by decide +kernel
def c136 : Chart := ⟨[x39, x42, x56, x62], [], ⟨(-8, 9, -2, 15), 1⟩, [⟨(0, 0, 1, -1), 2⟩, ⟨(-3, 5, -3, 13), 8⟩, ⟨(3, -5, 1, -7), 4⟩, ⟨(-1, 3, -1, 3), 4⟩]⟩
theorem ok136 : valid config c136 = true := by decide +kernel
def c137 : Chart := ⟨[x39, x43, x56, x57], [], ⟨(-43, 65, -19, 97), 4⟩, [⟨(1, -3, -1, -1), 4⟩, ⟨(-1, 7, -1, -1), 8⟩, ⟨(-1, -1, 3, -5), 8⟩, ⟨(-1, -1, -1, 7), 8⟩]⟩
theorem ok137 : valid config c137 = true := by decide +kernel
def c138 : Chart := ⟨[x39, x51, x54, x62], [], ⟨(-35, 41, -13, 79), 4⟩, [⟨(0, 0, 0, -1), 1⟩, ⟨(3, -5, -1, -1), 8⟩, ⟨(-3, 5, -3, 13), 8⟩, ⟨(-1, -1, 3, -5), 8⟩]⟩
theorem ok138 : valid config c138 = true := by decide +kernel
def c139 : Chart := ⟨[x39, x54, x56, x57], [], ⟨(-85, 123, -37, 195), 8⟩, [⟨(-1, -1, 3, 3), 8⟩, ⟨(-1, 7, -1, -1), 8⟩, ⟨(1, 1, -3, 5), 8⟩, ⟨(1, -3, 1, -3), 4⟩]⟩
theorem ok139 : valid config c139 = true := by decide +kernel
def c140 : Chart := ⟨[x39, x54, x56, x62], [], ⟨(-73, 87, -25, 159), 8⟩, [⟨(3, -5, -1, -9), 8⟩, ⟨(-3, 5, -3, 13), 8⟩, ⟨(-3, 5, 1, 1), 8⟩, ⟨(1, -3, 1, -3), 4⟩]⟩
theorem ok140 : valid config c140 = true := by decide +kernel
def c141 : Chart := ⟨[x40, x43, x57, x65], [], ⟨(-103, 433, -147, 589), 8⟩, [⟨(0, 2, -1, 3), 2⟩, ⟨(0, 0, 0, -1), 1⟩, ⟨(0, -4, 1, -3), 2⟩, ⟨(-1, 7, -1, 7), 8⟩]⟩
theorem ok141 : valid config c141 = true := by decide +kernel
def c142 : Chart := ⟨[x40, x43, x59, x65], [], ⟨(-103, 497, -163, 637), 8⟩, [⟨(0, 1, 0, 0), 1⟩, ⟨(0, 0, 0, 1), 1⟩, ⟨(0, -4, 1, -3), 2⟩, ⟨(1, 9, -3, 5), 8⟩]⟩
theorem ok142 : valid config c142 = true := by decide +kernel
def c143 : Chart := ⟨[x42, x43, x56, x65], [x58], ⟨(-103, 189, -17, 199), 8⟩, [⟨(0, -2, -1, 3), 4⟩, ⟨(0, 0, 1, -1), 2⟩, ⟨(0, 1, 0, 0), 1⟩, ⟨(1, -3, -1, -1), 8⟩]⟩
theorem ok143 : valid config c143 = true := by decide +kernel
def c144 : Chart := ⟨[x42, x51, x53, x62], [], ⟨(-13, 13, -2, 22), 2⟩, [⟨(3, -5, 3, -5), 8⟩, ⟨(0, 0, 1, -1), 2⟩, ⟨(-3, 5, -3, 9), 4⟩, ⟨(1, -1, 0, -2), 2⟩]⟩
theorem ok144 : valid config c144 = true := by decide +kernel
def c145 : Chart := ⟨[x43, x56, x57, x65], [x58], ⟨(-103, 181, -21, 211), 8⟩, [⟨(0, 2, -1, -1), 4⟩, ⟨(0, -2, 1, -3), 4⟩, ⟨(0, -2, -1, 3), 4⟩, ⟨(-1, 3, 1, 1), 8⟩]⟩
theorem ok145 : valid config c145 = true := by decide +kernel
def c146 : Chart := ⟨[x47, x48, x50, x61], [], ⟨(39, -73, 51, 19), 8⟩, [⟨(1, -1, 1, -1), 2⟩, ⟨(0, 0, -1, 1), 2⟩, ⟨(-1, 1, -1, -1), 2⟩, ⟨(-1, -1, 3, 3), 8⟩]⟩
theorem ok146 : valid config c146 = true := by decide +kernel
def c147 : Chart := ⟨[x47, x48, x60, x61], [], ⟨(59, -93, 71, 39), 8⟩, [⟨(0, 0, 0, 1), 1⟩, ⟨(0, 0, 1, -1), 2⟩, ⟨(-1, 1, -1, -1), 2⟩, ⟨(5, -3, 1, 1), 8⟩]⟩
theorem ok147 : valid config c147 = true := by decide +kernel
def c148 : Chart := ⟨[x48, x50, x51, x61], [], ⟨(31, -65, 43, 27), 8⟩, [⟨(-1, 1, 0, 0), 2⟩, ⟨(0, 0, 0, 1), 1⟩, ⟨(1, -1, 1, -1), 2⟩, ⟨(1, 1, -3, -3), 8⟩]⟩
theorem ok148 : valid config c148 = true := by decide +kernel
def c149 : Chart := ⟨[x50, x51, x53, x62], [], ⟨(-5, -9, 17, 9), 4⟩, [⟨(3, -5, 3, -5), 8⟩, ⟨(0, 0, -1, 1), 2⟩, ⟨(-3, 5, -3, -3), 8⟩, ⟨(-1, -1, 3, 3), 8⟩]⟩
theorem ok149 : valid config c149 = true := by decide +kernel
def c150 : Chart := ⟨[x50, x51, x61, x62], [], ⟨(-1, -33, 43, 27), 8⟩, [⟨(0, 0, 0, 1), 1⟩, ⟨(0, 0, 1, -1), 2⟩, ⟨(-3, 5, -3, -3), 8⟩, ⟨(1, -1, 0, 0), 2⟩]⟩
theorem ok150 : valid config c150 = true := by decide +kernel
def c151 : Chart := ⟨[x54, x56, x57, x63], [], ⟨(-22, 30, -7, 51), 2⟩, [⟨(-1, 3, 1, 1), 4⟩, ⟨(0, 0, 0, 1), 1⟩, ⟨(1, -3, 1, -3), 4⟩, ⟨(1, 1, -3, -3), 8⟩]⟩
theorem ok151 : valid config c151 = true := by decide +kernel
def c152 : Chart := ⟨[x54, x56, x62, x63], [], ⟨(-41, 51, -11, 93), 4⟩, [⟨(0, 0, -1, 1), 2⟩, ⟨(0, 0, 0, -1), 1⟩, ⟨(1, -3, 1, -3), 4⟩, ⟨(-3, 5, 1, 9), 8⟩]⟩
theorem ok152 : valid config c152 = true := by decide +kernel
def c153 : Chart := ⟨[x56, x57, x63, x65], [x64], ⟨(-103, 165, -13, 219), 8⟩, [⟨(0, 0, 0, 1), 1⟩, ⟨(0, 0, 1, -1), 2⟩, ⟨(0, 2, -1, -1), 4⟩, ⟨(1, -3, -1, -1), 8⟩]⟩
theorem ok153 : valid config c153 = true := by decide +kernel
end Nine.Comb
