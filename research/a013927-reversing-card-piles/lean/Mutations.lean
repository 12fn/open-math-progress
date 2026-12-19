import Cases

namespace Piles

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

-- Replace just the final boundary with 1, retaining the number of steps.
def corrupt (xs : List Nat) : List Nat := xs.dropLast ++ [1]

theorem reject24 :
    (corrupt moves24).length = 376 ∧
    run (corrupt moves24) (start 24) ≠ some (finish 24) := by
  decide +kernel

theorem reject26 :
    (corrupt moves26).length = 442 ∧
    run (corrupt moves26) (start 26) ≠ some (finish 26) := by
  decide +kernel

#print axioms reject24
#print axioms reject26

end Piles
