import RapidConfig
namespace HeightSwitch.Rapid.High
attribute [local instance] config quality
set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem valid : Valid := by decide +kernel

end HeightSwitch.Rapid.High
