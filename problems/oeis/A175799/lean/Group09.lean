import Coverage
namespace PiPrefix.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem cut180 : ok 180 := by decide +kernel
private theorem cut181 : ok 181 := by decide +kernel
private theorem cut182 : ok 182 := by decide +kernel
private theorem cut183 : ok 183 := by decide +kernel
private theorem cut184 : ok 184 := by decide +kernel
private theorem cut185 : ok 185 := by decide +kernel
private theorem cut186 : ok 186 := by decide +kernel
private theorem cut187 : ok 187 := by decide +kernel
private theorem cut188 : ok 188 := by decide +kernel
private theorem cut189 : ok 189 := by decide +kernel
private theorem cut190 : ok 190 := by decide +kernel
private theorem cut191 : ok 191 := by decide +kernel
private theorem cut192 : ok 192 := by decide +kernel
private theorem cut193 : ok 193 := by decide +kernel
private theorem cut194 : ok 194 := by decide +kernel
private theorem cut195 : ok 195 := by decide +kernel
private theorem cut196 : ok 196 := by decide +kernel
private theorem cut197 : ok 197 := by decide +kernel
private theorem cut198 : ok 198 := by decide +kernel
private theorem cut199 : ok 199 := by decide +kernel
theorem group9 : Covers 180 20 :=
  (covers_join (covers_join (covers_join (covers_join (covers_one cut180) (covers_one cut181)) (covers_join (covers_one cut182) (covers_join (covers_one cut183) (covers_one cut184)))) (covers_join (covers_join (covers_one cut185) (covers_one cut186)) (covers_join (covers_one cut187) (covers_join (covers_one cut188) (covers_one cut189))))) (covers_join (covers_join (covers_join (covers_one cut190) (covers_one cut191)) (covers_join (covers_one cut192) (covers_join (covers_one cut193) (covers_one cut194)))) (covers_join (covers_join (covers_one cut195) (covers_one cut196)) (covers_join (covers_one cut197) (covers_join (covers_one cut198) (covers_one cut199))))))
end PiPrefix.Window
