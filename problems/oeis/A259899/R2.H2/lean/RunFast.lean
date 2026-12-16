import Concrete
import Fast
namespace HeightSwitch.Extend.Fast
open OMA.S_oeis_a259899
attribute [local instance] Big.config Big.quality
set_option maxRecDepth 140000 in
set_option maxHeartbeats 16000000 in
lemma covered : 4*10^1000 < limit 1921 := by decide +kernel
end HeightSwitch.Extend.Fast
#print axioms HeightSwitch.Extend.Fast.covered
