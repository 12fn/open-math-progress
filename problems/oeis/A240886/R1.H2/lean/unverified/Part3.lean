import Part2
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
theorem cert18_96 : Batch 18 92274688 4 90275609 91244115 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_100 : Batch 18 93323264 4 91244115 92273078 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_104 : Batch 18 94371840 4 92273078 93335210 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_108 : Batch 18 95420416 4 93335210 94329677 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_112 : Batch 18 96468992 4 94329677 95356634 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_116 : Batch 18 97517568 4 95356634 96411513 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_120 : Batch 18 98566144 4 96411513 97492491 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_124 : Batch 18 99614720 4 97492491 98581497 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

