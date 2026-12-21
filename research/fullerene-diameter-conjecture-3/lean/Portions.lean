import Packed
import Chunks
namespace Fullerene.G2_10
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem first : chunk (goldberg 2 10) g 0 620 = true := by decide +kernel
