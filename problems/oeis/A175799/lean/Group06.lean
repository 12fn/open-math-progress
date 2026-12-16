import Coverage
namespace PiPrefix.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem cut120 : ok 120 := by decide +kernel
private theorem cut121 : ok 121 := by decide +kernel
private theorem cut122 : ok 122 := by decide +kernel
private theorem cut123 : ok 123 := by decide +kernel
private theorem cut124 : ok 124 := by decide +kernel
private theorem cut125 : ok 125 := by decide +kernel
private theorem cut126 : ok 126 := by decide +kernel
private theorem cut127 : ok 127 := by decide +kernel
private theorem cut128 : ok 128 := by decide +kernel
private theorem cut129 : ok 129 := by decide +kernel
private theorem cut130 : ok 130 := by decide +kernel
private theorem cut131 : ok 131 := by decide +kernel
private theorem cut132 : ok 132 := by decide +kernel
private theorem cut133 : ok 133 := by decide +kernel
private theorem cut134 : ok 134 := by decide +kernel
private theorem cut135 : ok 135 := by decide +kernel
private theorem cut136 : ok 136 := by decide +kernel
private theorem cut137 : ok 137 := by decide +kernel
private theorem cut138 : ok 138 := by decide +kernel
private theorem cut139 : ok 139 := by decide +kernel
theorem group6 : Covers 120 20 :=
  (covers_join (covers_join (covers_join (covers_join (covers_one cut120) (covers_one cut121)) (covers_join (covers_one cut122) (covers_join (covers_one cut123) (covers_one cut124)))) (covers_join (covers_join (covers_one cut125) (covers_one cut126)) (covers_join (covers_one cut127) (covers_join (covers_one cut128) (covers_one cut129))))) (covers_join (covers_join (covers_join (covers_one cut130) (covers_one cut131)) (covers_join (covers_one cut132) (covers_join (covers_one cut133) (covers_one cut134)))) (covers_join (covers_join (covers_one cut135) (covers_one cut136)) (covers_join (covers_one cut137) (covers_join (covers_one cut138) (covers_one cut139))))))
end PiPrefix.Window
