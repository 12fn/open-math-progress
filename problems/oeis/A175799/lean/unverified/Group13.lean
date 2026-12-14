import Coverage
namespace PiPrefix.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem cut260 : ok 260 := by decide +kernel
private theorem cut261 : ok 261 := by decide +kernel
private theorem cut262 : ok 262 := by decide +kernel
private theorem cut263 : ok 263 := by decide +kernel
private theorem cut264 : ok 264 := by decide +kernel
private theorem cut265 : ok 265 := by decide +kernel
private theorem cut266 : ok 266 := by decide +kernel
private theorem cut267 : ok 267 := by decide +kernel
private theorem cut268 : ok 268 := by decide +kernel
private theorem cut269 : ok 269 := by decide +kernel
private theorem cut270 : ok 270 := by decide +kernel
private theorem cut271 : ok 271 := by decide +kernel
private theorem cut272 : ok 272 := by decide +kernel
private theorem cut273 : ok 273 := by decide +kernel
private theorem cut274 : ok 274 := by decide +kernel
private theorem cut275 : ok 275 := by decide +kernel
private theorem cut276 : ok 276 := by decide +kernel
private theorem cut277 : ok 277 := by decide +kernel
private theorem cut278 : ok 278 := by decide +kernel
private theorem cut279 : ok 279 := by decide +kernel
theorem group13 : Covers 260 20 :=
  (covers_join (covers_join (covers_join (covers_join (covers_one cut260) (covers_one cut261)) (covers_join (covers_one cut262) (covers_join (covers_one cut263) (covers_one cut264)))) (covers_join (covers_join (covers_one cut265) (covers_one cut266)) (covers_join (covers_one cut267) (covers_join (covers_one cut268) (covers_one cut269))))) (covers_join (covers_join (covers_join (covers_one cut270) (covers_one cut271)) (covers_join (covers_one cut272) (covers_join (covers_one cut273) (covers_one cut274)))) (covers_join (covers_join (covers_one cut275) (covers_one cut276)) (covers_join (covers_one cut277) (covers_join (covers_one cut278) (covers_one cut279))))))
end PiPrefix.Window
