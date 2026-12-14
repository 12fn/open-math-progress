import Coverage
namespace PiPrefix.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem cut20 : ok 20 := by decide +kernel
private theorem cut21 : ok 21 := by decide +kernel
private theorem cut22 : ok 22 := by decide +kernel
private theorem cut23 : ok 23 := by decide +kernel
private theorem cut24 : ok 24 := by decide +kernel
private theorem cut25 : ok 25 := by decide +kernel
private theorem cut26 : ok 26 := by decide +kernel
private theorem cut27 : ok 27 := by decide +kernel
private theorem cut28 : ok 28 := by decide +kernel
private theorem cut29 : ok 29 := by decide +kernel
private theorem cut30 : ok 30 := by decide +kernel
private theorem cut31 : ok 31 := by decide +kernel
private theorem cut32 : ok 32 := by decide +kernel
private theorem cut33 : ok 33 := by decide +kernel
private theorem cut34 : ok 34 := by decide +kernel
private theorem cut35 : ok 35 := by decide +kernel
private theorem cut36 : ok 36 := by decide +kernel
private theorem cut37 : ok 37 := by decide +kernel
private theorem cut38 : ok 38 := by decide +kernel
private theorem cut39 : ok 39 := by decide +kernel
theorem group1 : Covers 20 20 :=
  (covers_join (covers_join (covers_join (covers_join (covers_one cut20) (covers_one cut21)) (covers_join (covers_one cut22) (covers_join (covers_one cut23) (covers_one cut24)))) (covers_join (covers_join (covers_one cut25) (covers_one cut26)) (covers_join (covers_one cut27) (covers_join (covers_one cut28) (covers_one cut29))))) (covers_join (covers_join (covers_join (covers_one cut30) (covers_one cut31)) (covers_join (covers_one cut32) (covers_join (covers_one cut33) (covers_one cut34)))) (covers_join (covers_join (covers_one cut35) (covers_one cut36)) (covers_join (covers_one cut37) (covers_join (covers_one cut38) (covers_one cut39))))))
end PiPrefix.Window
