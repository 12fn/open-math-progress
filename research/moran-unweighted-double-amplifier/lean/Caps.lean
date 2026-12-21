import Data
namespace Moran.Input
def caps (d : Input) (b : Bool) := sites.all fun i =>
  decide ((sites.map (d.coeff b i)).sum ≤ 65 * (scale * d.wt b i))

set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem caps_Bd : data.caps true = true := by decide +kernel
theorem caps_dB : data.caps false = true := by decide +kernel
end Moran.Input
