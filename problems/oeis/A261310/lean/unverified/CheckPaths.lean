import SmallPool
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Route
variable {b n i j k s t u v p q r d e x y c : ℕ} {l : List ℕ}

set_option maxHeartbeats 80000000 in
theorem pass3 : pass 3 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
theorem pass7 : pass 7 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
theorem pass11 : pass 11 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
theorem pass13 : pass 13 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
theorem pass17 : pass 17 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
theorem pass19 : pass 19 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
theorem pass23 : pass 23 = true := by decide +kernel
end Route
end ZeroSpacing
