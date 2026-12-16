import Part3
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
theorem cert18_128 : Batch 18 100663296 4 98581497 99515179 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_132 : Batch 18 101711872 4 99515179 100486073 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_136 : Batch 18 102760448 4 100486073 101510436 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_140 : Batch 18 103809024 4 101510436 102552570 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_144 : Batch 18 104857600 4 102552570 103555706 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_148 : Batch 18 105906176 4 103555706 104575088 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_152 : Batch 18 106954752 4 104575088 105611453 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_156 : Batch 18 108003328 4 105611453 106690750 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

