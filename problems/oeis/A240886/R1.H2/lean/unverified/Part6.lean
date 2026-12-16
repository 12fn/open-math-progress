import Part5
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
theorem cert18_192 : Batch 18 117440512 4 115285908 116356994 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_196 : Batch 18 118489088 4 116356994 117476660 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_200 : Batch 18 119537664 4 117476660 118493729 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_204 : Batch 18 120586240 4 118493729 119563200 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_208 : Batch 18 121634816 4 119563200 120678294 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_212 : Batch 18 122683392 4 120678294 121805600 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_216 : Batch 18 123731968 4 121805600 122943515 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_220 : Batch 18 124780544 4 122943515 124056025 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

