import Concrete
import Fast
namespace HeightSwitch.Extend.Fast
open OMA.S_oeis_a259899
attribute [local instance] Big.config Big.quality
#print limit
#print Big.config
example : 0 < (10:ℕ)^1000 := by decide +kernel
example : 0 < ((10:ℕ)^250)^4 := by decide +kernel
set_option maxRecDepth 120000 in
example : 103^2 < limit 50 := by decide +kernel
set_option maxRecDepth 120000 in
example : 103^2 < limit 300 := by decide +kernel
