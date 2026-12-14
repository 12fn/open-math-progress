import SmallPool
open ZeroSpacing.Route
#eval pool.flatMap fun q => if 3 < q ∧ q ≤ qLimit 3 then (pool.filter fun r => q < r && r ≤ rLimit 3 q && test 3 q r).map (q,·) else []

