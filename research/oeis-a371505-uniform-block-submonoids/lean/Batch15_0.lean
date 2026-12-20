import Graph15

namespace UBP

set_option maxHeartbeats 500000000
set_option maxRecDepth 5000
set_option Elab.async false

theorem b15_1 : count g15_0 47890485652059026823698344598447161988085597568237567 = 296674841799 := by decide +kernel

end UBP
