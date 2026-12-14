import Coverage
namespace PiPrefix.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem cut240 : ok 240 := by decide +kernel
private theorem cut241 : ok 241 := by decide +kernel
private theorem cut242 : ok 242 := by decide +kernel
private theorem cut243 : ok 243 := by decide +kernel
private theorem cut244 : ok 244 := by decide +kernel
private theorem cut245 : ok 245 := by decide +kernel
private theorem cut246 : ok 246 := by decide +kernel
private theorem cut247 : ok 247 := by decide +kernel
private theorem cut248 : ok 248 := by decide +kernel
private theorem cut249 : ok 249 := by decide +kernel
private theorem cut250 : ok 250 := by decide +kernel
private theorem cut251 : ok 251 := by decide +kernel
private theorem cut252 : ok 252 := by decide +kernel
private theorem cut253 : ok 253 := by decide +kernel
private theorem cut254 : ok 254 := by decide +kernel
private theorem cut255 : ok 255 := by decide +kernel
private theorem cut256 : ok 256 := by decide +kernel
private theorem cut257 : ok 257 := by decide +kernel
private theorem cut258 : ok 258 := by decide +kernel
private theorem cut259 : ok 259 := by decide +kernel
theorem group12 : Covers 240 20 :=
  (covers_join (covers_join (covers_join (covers_join (covers_one cut240) (covers_one cut241)) (covers_join (covers_one cut242) (covers_join (covers_one cut243) (covers_one cut244)))) (covers_join (covers_join (covers_one cut245) (covers_one cut246)) (covers_join (covers_one cut247) (covers_join (covers_one cut248) (covers_one cut249))))) (covers_join (covers_join (covers_join (covers_one cut250) (covers_one cut251)) (covers_join (covers_one cut252) (covers_join (covers_one cut253) (covers_one cut254)))) (covers_join (covers_join (covers_one cut255) (covers_one cut256)) (covers_join (covers_one cut257) (covers_join (covers_one cut258) (covers_one cut259))))))
end PiPrefix.Window
