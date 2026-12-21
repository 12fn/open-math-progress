import Data
namespace Moran
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem graph_checked : data.valid = true := by decide +kernel
theorem weight_Bd : data.weight true = 384 := by decide +kernel
theorem weight_dB : data.weight false = 258 := by decide +kernel
-- The path intervals are [2,64] and [65,127], with two closing edges.
def forward (i j : Nat) : Bool :=
  (i == 0 && (j == 1 || j == 2 || j == 65)) ||
  (i+1 == j && decide (2 ≤ i) && j != 65) ||
  (i == 62 && j == 64) || (i == 125 && j == 127)

theorem layout_checked : (Input.sites.all fun i =>
    decide ((data.nb i).length ≤ 3) &&
    Input.sites.all fun j => data.adj i j == (forward i.val j.val || forward j.val i.val))
    = true := by decide +kernel
end Moran
