import Data17

namespace Sort17
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

-- Zero the label for the singleton {16}, leaving all other lanes alone.
def corrupt := labels.map fun x => x ^^^ (x &&& (1 <<< 65536))

example : valid sorter corrupt = false := by decide +kernel

-- Interchange the inputs to the first comparator.
def wrongWitness := writePair witness (0,9) (witness 9) (witness 0)
example : swaps sorter wrongWitness ≠ 53 := by decide +kernel

end Sort17
