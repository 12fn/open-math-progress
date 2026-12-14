import Coverage
namespace PiPrefix.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem cut160 : ok 160 := by decide +kernel
private theorem cut161 : ok 161 := by decide +kernel
private theorem cut162 : ok 162 := by decide +kernel
private theorem cut163 : ok 163 := by decide +kernel
private theorem cut164 : ok 164 := by decide +kernel
private theorem cut165 : ok 165 := by decide +kernel
private theorem cut166 : ok 166 := by decide +kernel
private theorem cut167 : ok 167 := by decide +kernel
private theorem cut168 : ok 168 := by decide +kernel
private theorem cut169 : ok 169 := by decide +kernel
private theorem cut170 : ok 170 := by decide +kernel
private theorem cut171 : ok 171 := by decide +kernel
private theorem cut172 : ok 172 := by decide +kernel
private theorem cut173 : ok 173 := by decide +kernel
private theorem cut174 : ok 174 := by decide +kernel
private theorem cut175 : ok 175 := by decide +kernel
private theorem cut176 : ok 176 := by decide +kernel
private theorem cut177 : ok 177 := by decide +kernel
private theorem cut178 : ok 178 := by decide +kernel
private theorem cut179 : ok 179 := by decide +kernel
theorem group8 : Covers 160 20 :=
  (covers_join (covers_join (covers_join (covers_join (covers_one cut160) (covers_one cut161)) (covers_join (covers_one cut162) (covers_join (covers_one cut163) (covers_one cut164)))) (covers_join (covers_join (covers_one cut165) (covers_one cut166)) (covers_join (covers_one cut167) (covers_join (covers_one cut168) (covers_one cut169))))) (covers_join (covers_join (covers_join (covers_one cut170) (covers_one cut171)) (covers_join (covers_one cut172) (covers_join (covers_one cut173) (covers_one cut174)))) (covers_join (covers_join (covers_one cut175) (covers_one cut176)) (covers_join (covers_one cut177) (covers_join (covers_one cut178) (covers_one cut179))))))
end PiPrefix.Window
