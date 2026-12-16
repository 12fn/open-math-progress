import Part6
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
theorem cert18_224 : Batch 18 125829120 4 124056025 125180472 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_228 : Batch 18 126877696 4 125180472 126359345 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_232 : Batch 18 127926272 4 126359345 127581823 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_236 : Batch 18 128974848 4 127581823 128437509 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_240 : Batch 18 130023424 4 128437509 129279812 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_244 : Batch 18 131072000 4 129279812 130153679 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_248 : Batch 18 132120576 4 130153679 131050559 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem cert18_252 : Batch 18 133169152 4 131050559 131969464 :=
  checkBatch (w := 18) low18 (fun p hp => (high18 p hp).trans_le (by decide))
    (by decide) (by decide +kernel)

theorem full18 : Batch 18 67108864 256 65356068 131969464 :=
  (cert18_0.join (cert18_4.join (cert18_8.join (cert18_12.join (cert18_16.join (cert18_20.join (cert18_24.join (cert18_28.join (cert18_32.join (cert18_36.join (cert18_40.join (cert18_44.join (cert18_48.join (cert18_52.join (cert18_56.join (cert18_60.join (cert18_64.join (cert18_68.join (cert18_72.join (cert18_76.join (cert18_80.join (cert18_84.join (cert18_88.join (cert18_92.join (cert18_96.join (cert18_100.join (cert18_104.join (cert18_108.join (cert18_112.join (cert18_116.join (cert18_120.join (cert18_124.join (cert18_128.join (cert18_132.join (cert18_136.join (cert18_140.join (cert18_144.join (cert18_148.join (cert18_152.join (cert18_156.join (cert18_160.join (cert18_164.join (cert18_168.join (cert18_172.join (cert18_176.join (cert18_180.join (cert18_184.join (cert18_188.join (cert18_192.join (cert18_196.join (cert18_200.join (cert18_204.join (cert18_208.join (cert18_212.join (cert18_216.join (cert18_220.join (cert18_224.join (cert18_228.join (cert18_232.join (cert18_236.join (cert18_240.join (cert18_244.join (cert18_248.join cert18_252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem top18 : digitSumPrimesBelow 134217728 ≤ 131969464 :=
  (full18 top17).2
theorem octave18 : ∀ part < 256,
    digitSumPrimesBelow ((257+part)*2^18) < (256+part)*2^18 :=
  at_octave (full18 top17).1 (by decide)
