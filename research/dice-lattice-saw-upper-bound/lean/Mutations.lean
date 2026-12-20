import Verify
namespace Dice

/-- Keep all transitions but replace the very first leaf's weight by one.
For packed leaves edit just the low row of the group. -/
def damage : Tree → Tree
  | .node l r => .node (damage l) r
  | .leaf r => .leaf { r with weight := 1 }
  | .pack u => .pack ((u % 2^128) + 2^128 + (u / 2^176)*2^176)

end Dice
