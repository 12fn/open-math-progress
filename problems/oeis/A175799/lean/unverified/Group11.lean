import Coverage
namespace PiPrefix.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem cut220 : ok 220 := by decide +kernel
private theorem cut221 : ok 221 := by decide +kernel
private theorem cut222 : ok 222 := by decide +kernel
private theorem cut223 : ok 223 := by decide +kernel
private theorem cut224 : ok 224 := by decide +kernel
private theorem cut225 : ok 225 := by decide +kernel
private theorem cut226 : ok 226 := by decide +kernel
private theorem cut227 : ok 227 := by decide +kernel
private theorem cut228 : ok 228 := by decide +kernel
private theorem cut229 : ok 229 := by decide +kernel
private theorem cut230 : ok 230 := by decide +kernel
private theorem cut231 : ok 231 := by decide +kernel
private theorem cut232 : ok 232 := by decide +kernel
private theorem cut233 : ok 233 := by decide +kernel
private theorem cut234 : ok 234 := by decide +kernel
private theorem cut235 : ok 235 := by decide +kernel
private theorem cut236 : ok 236 := by decide +kernel
private theorem cut237 : ok 237 := by decide +kernel
private theorem cut238 : ok 238 := by decide +kernel
private theorem cut239 : ok 239 := by decide +kernel
theorem group11 : Covers 220 20 :=
  (covers_join (covers_join (covers_join (covers_join (covers_one cut220) (covers_one cut221)) (covers_join (covers_one cut222) (covers_join (covers_one cut223) (covers_one cut224)))) (covers_join (covers_join (covers_one cut225) (covers_one cut226)) (covers_join (covers_one cut227) (covers_join (covers_one cut228) (covers_one cut229))))) (covers_join (covers_join (covers_join (covers_one cut230) (covers_one cut231)) (covers_join (covers_one cut232) (covers_join (covers_one cut233) (covers_one cut234)))) (covers_join (covers_join (covers_one cut235) (covers_one cut236)) (covers_join (covers_one cut237) (covers_join (covers_one cut238) (covers_one cut239))))))
end PiPrefix.Window
