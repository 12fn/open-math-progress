import Coverage
namespace PiPrefix.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem cut200 : ok 200 := by decide +kernel
private theorem cut201 : ok 201 := by decide +kernel
private theorem cut202 : ok 202 := by decide +kernel
private theorem cut203 : ok 203 := by decide +kernel
private theorem cut204 : ok 204 := by decide +kernel
private theorem cut205 : ok 205 := by decide +kernel
private theorem cut206 : ok 206 := by decide +kernel
private theorem cut207 : ok 207 := by decide +kernel
private theorem cut208 : ok 208 := by decide +kernel
private theorem cut209 : ok 209 := by decide +kernel
private theorem cut210 : ok 210 := by decide +kernel
private theorem cut211 : ok 211 := by decide +kernel
private theorem cut212 : ok 212 := by decide +kernel
private theorem cut213 : ok 213 := by decide +kernel
private theorem cut214 : ok 214 := by decide +kernel
private theorem cut215 : ok 215 := by decide +kernel
private theorem cut216 : ok 216 := by decide +kernel
private theorem cut217 : ok 217 := by decide +kernel
private theorem cut218 : ok 218 := by decide +kernel
private theorem cut219 : ok 219 := by decide +kernel
theorem group10 : Covers 200 20 :=
  (covers_join (covers_join (covers_join (covers_join (covers_one cut200) (covers_one cut201)) (covers_join (covers_one cut202) (covers_join (covers_one cut203) (covers_one cut204)))) (covers_join (covers_join (covers_one cut205) (covers_one cut206)) (covers_join (covers_one cut207) (covers_join (covers_one cut208) (covers_one cut209))))) (covers_join (covers_join (covers_join (covers_one cut210) (covers_one cut211)) (covers_join (covers_one cut212) (covers_join (covers_one cut213) (covers_one cut214)))) (covers_join (covers_join (covers_one cut215) (covers_one cut216)) (covers_join (covers_one cut217) (covers_join (covers_one cut218) (covers_one cut219))))))
end PiPrefix.Window
