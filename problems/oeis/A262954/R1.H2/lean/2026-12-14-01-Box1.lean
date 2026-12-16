import Cut
namespace A262954.Pack
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem box1 : verify 0 0 1 1000001 65000001 62 9600 6800 2400 26600000 := by
  unfold verify
  decide +kernel
end A262954.Pack
