import Concrete
import Fast
namespace HeightSwitch.Extend.Fast
open OMA.S_oeis_a259899
attribute [local instance] Big.config Big.quality
set_option maxRecDepth 140000 in
set_option maxHeartbeats 16000000 in
example : 103^2 < limit 750 := by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 16000000 in
example : 103^2 < limit 1300 := by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 16000000 in
example : 103^2 < limit 1700 := by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 16000000 in
example : 4*((10^250)^4) < limit 1920 := by decide +kernel
