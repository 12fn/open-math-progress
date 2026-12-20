import Graph16

namespace UBP

set_option maxHeartbeats 500000000
set_option maxRecDepth 5000
set_option Elab.async false

theorem b16_6 : count g16_5 53919893334301279589334030174039261347274288845081144962207220498431 = 107516393513112 := by decide +kernel

end UBP
