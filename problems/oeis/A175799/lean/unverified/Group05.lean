import Coverage
namespace PiPrefix.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem cut100 : ok 100 := by decide +kernel
private theorem cut101 : ok 101 := by decide +kernel
private theorem cut102 : ok 102 := by decide +kernel
private theorem cut103 : ok 103 := by decide +kernel
private theorem cut104 : ok 104 := by decide +kernel
private theorem cut105 : ok 105 := by decide +kernel
private theorem cut106 : ok 106 := by decide +kernel
private theorem cut107 : ok 107 := by decide +kernel
private theorem cut108 : ok 108 := by decide +kernel
private theorem cut109 : ok 109 := by decide +kernel
private theorem cut110 : ok 110 := by decide +kernel
private theorem cut111 : ok 111 := by decide +kernel
private theorem cut112 : ok 112 := by decide +kernel
private theorem cut113 : ok 113 := by decide +kernel
private theorem cut114 : ok 114 := by decide +kernel
private theorem cut115 : ok 115 := by decide +kernel
private theorem cut116 : ok 116 := by decide +kernel
private theorem cut117 : ok 117 := by decide +kernel
private theorem cut118 : ok 118 := by decide +kernel
private theorem cut119 : ok 119 := by decide +kernel
theorem group5 : Covers 100 20 :=
  (covers_join (covers_join (covers_join (covers_join (covers_one cut100) (covers_one cut101)) (covers_join (covers_one cut102) (covers_join (covers_one cut103) (covers_one cut104)))) (covers_join (covers_join (covers_one cut105) (covers_one cut106)) (covers_join (covers_one cut107) (covers_join (covers_one cut108) (covers_one cut109))))) (covers_join (covers_join (covers_join (covers_one cut110) (covers_one cut111)) (covers_join (covers_one cut112) (covers_join (covers_one cut113) (covers_one cut114)))) (covers_join (covers_join (covers_one cut115) (covers_one cut116)) (covers_join (covers_one cut117) (covers_join (covers_one cut118) (covers_one cut119))))))
end PiPrefix.Window
