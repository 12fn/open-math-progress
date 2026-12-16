import Part4
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
theorem cert18_160 : Batch 18 109051904 4 106690750 107818634 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_164 : Batch 18 110100480 4 107818634 108843174 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_168 : Batch 18 111149056 4 108843174 109920646 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_172 : Batch 18 112197632 4 109920646 111052549 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_176 : Batch 18 113246208 4 111052549 112184732 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_180 : Batch 18 114294784 4 112184732 113251168 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_184 : Batch 18 115343360 4 113251168 114271888 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_188 : Batch 18 116391936 4 114271888 115285908 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

