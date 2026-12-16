import Compress
namespace A262954.Pack
open Finset
open scoped Classical
section
variable {s t i j n m d w k X Y Z r H L U K A R : ℕ} {f : ℕ → ℕ}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
theorem checksum100 : checksum 38000000 (binary 12900 8240 2914) = 12900*(8240+2914) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
theorem valid100 : validate 1000001 100000001 85 (binary 12900 8240 2914) := by
  unfold validate
  decide +kernel

end
end A262954.Pack
