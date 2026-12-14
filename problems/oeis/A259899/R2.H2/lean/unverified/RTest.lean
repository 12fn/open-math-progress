import RScan
import RapidConfig
namespace HeightSwitch.Rapid.Fast
attribute [local instance] High.config High.quality
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
lemma far : 4*(10^200)^50 < cut 19295 := by decide +kernel
lemma band0 : OK 0 1000 := by decide +kernel
lemma band18 : OK 18000 1295 := by decide +kernel
end HeightSwitch.Rapid.Fast
