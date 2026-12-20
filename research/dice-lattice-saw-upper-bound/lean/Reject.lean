import Big.Table
import Mutations

namespace Dice.Big
theorem broken : valid moves (damage table) 48000 p q 0 = false := by decide +kernel

#print axioms broken
end Dice.Big
