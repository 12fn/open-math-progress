import Coverage
namespace PiPrefix.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem cut280 : ok 280 := by decide +kernel
private theorem cut281 : ok 281 := by decide +kernel
private theorem cut282 : ok 282 := by decide +kernel
private theorem cut283 : ok 283 := by decide +kernel
private theorem cut284 : ok 284 := by decide +kernel
private theorem cut285 : ok 285 := by decide +kernel
private theorem cut286 : ok 286 := by decide +kernel
private theorem cut287 : ok 287 := by decide +kernel
private theorem cut288 : ok 288 := by decide +kernel
private theorem cut289 : ok 289 := by decide +kernel
private theorem cut290 : ok 290 := by decide +kernel
private theorem cut291 : ok 291 := by decide +kernel
private theorem cut292 : ok 292 := by decide +kernel
private theorem cut293 : ok 293 := by decide +kernel
private theorem cut294 : ok 294 := by decide +kernel
private theorem cut295 : ok 295 := by decide +kernel
private theorem cut296 : ok 296 := by decide +kernel
private theorem cut297 : ok 297 := by decide +kernel
private theorem cut298 : ok 298 := by decide +kernel
private theorem cut299 : ok 299 := by decide +kernel
theorem group14 : Covers 280 20 :=
  (covers_join (covers_join (covers_join (covers_join (covers_one cut280) (covers_one cut281)) (covers_join (covers_one cut282) (covers_join (covers_one cut283) (covers_one cut284)))) (covers_join (covers_join (covers_one cut285) (covers_one cut286)) (covers_join (covers_one cut287) (covers_join (covers_one cut288) (covers_one cut289))))) (covers_join (covers_join (covers_join (covers_one cut290) (covers_one cut291)) (covers_join (covers_one cut292) (covers_join (covers_one cut293) (covers_one cut294)))) (covers_join (covers_join (covers_one cut295) (covers_one cut296)) (covers_join (covers_one cut297) (covers_join (covers_one cut298) (covers_one cut299))))))
end PiPrefix.Window
