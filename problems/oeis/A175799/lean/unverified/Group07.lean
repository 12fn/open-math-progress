import Coverage
namespace PiPrefix.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem cut140 : ok 140 := by decide +kernel
private theorem cut141 : ok 141 := by decide +kernel
private theorem cut142 : ok 142 := by decide +kernel
private theorem cut143 : ok 143 := by decide +kernel
private theorem cut144 : ok 144 := by decide +kernel
private theorem cut145 : ok 145 := by decide +kernel
private theorem cut146 : ok 146 := by decide +kernel
private theorem cut147 : ok 147 := by decide +kernel
private theorem cut148 : ok 148 := by decide +kernel
private theorem cut149 : ok 149 := by decide +kernel
private theorem cut150 : ok 150 := by decide +kernel
private theorem cut151 : ok 151 := by decide +kernel
private theorem cut152 : ok 152 := by decide +kernel
private theorem cut153 : ok 153 := by decide +kernel
private theorem cut154 : ok 154 := by decide +kernel
private theorem cut155 : ok 155 := by decide +kernel
private theorem cut156 : ok 156 := by decide +kernel
private theorem cut157 : ok 157 := by decide +kernel
private theorem cut158 : ok 158 := by decide +kernel
private theorem cut159 : ok 159 := by decide +kernel
theorem group7 : Covers 140 20 :=
  (covers_join (covers_join (covers_join (covers_join (covers_one cut140) (covers_one cut141)) (covers_join (covers_one cut142) (covers_join (covers_one cut143) (covers_one cut144)))) (covers_join (covers_join (covers_one cut145) (covers_one cut146)) (covers_join (covers_one cut147) (covers_join (covers_one cut148) (covers_one cut149))))) (covers_join (covers_join (covers_join (covers_one cut150) (covers_one cut151)) (covers_join (covers_one cut152) (covers_join (covers_one cut153) (covers_one cut154)))) (covers_join (covers_join (covers_one cut155) (covers_one cut156)) (covers_join (covers_one cut157) (covers_join (covers_one cut158) (covers_one cut159))))))
end PiPrefix.Window
