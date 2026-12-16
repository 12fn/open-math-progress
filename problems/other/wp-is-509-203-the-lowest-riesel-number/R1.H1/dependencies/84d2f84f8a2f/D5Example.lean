import D5Test
import GridPrime5
namespace RieselBatch

set_option maxHeartbeats 0 in
theorem digit_example : Success 267763 := by
  have h := shorter 66335 gridLargeB (by decide +kernel)
  apply digit_end 267763 264115 81 _ _ h
  decide +kernel

end RieselBatch
#print axioms RieselBatch.digit_example
