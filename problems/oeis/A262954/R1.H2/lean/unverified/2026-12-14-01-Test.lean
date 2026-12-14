import Scan
namespace A262954.Pack
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem checked100 : exactTest 1000001 100000001 66 12345 8731 3087 42600000 := by
  unfold exactTest
  decide +kernel
end A262954.Pack
