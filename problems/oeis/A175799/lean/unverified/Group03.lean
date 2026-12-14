import Coverage
namespace PiPrefix.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem cut60 : ok 60 := by decide +kernel
private theorem cut61 : ok 61 := by decide +kernel
private theorem cut62 : ok 62 := by decide +kernel
private theorem cut63 : ok 63 := by decide +kernel
private theorem cut64 : ok 64 := by decide +kernel
private theorem cut65 : ok 65 := by decide +kernel
private theorem cut66 : ok 66 := by decide +kernel
private theorem cut67 : ok 67 := by decide +kernel
private theorem cut68 : ok 68 := by decide +kernel
private theorem cut69 : ok 69 := by decide +kernel
private theorem cut70 : ok 70 := by decide +kernel
private theorem cut71 : ok 71 := by decide +kernel
private theorem cut72 : ok 72 := by decide +kernel
private theorem cut73 : ok 73 := by decide +kernel
private theorem cut74 : ok 74 := by decide +kernel
private theorem cut75 : ok 75 := by decide +kernel
private theorem cut76 : ok 76 := by decide +kernel
private theorem cut77 : ok 77 := by decide +kernel
private theorem cut78 : ok 78 := by decide +kernel
private theorem cut79 : ok 79 := by decide +kernel
theorem group3 : Covers 60 20 :=
  (covers_join (covers_join (covers_join (covers_join (covers_one cut60) (covers_one cut61)) (covers_join (covers_one cut62) (covers_join (covers_one cut63) (covers_one cut64)))) (covers_join (covers_join (covers_one cut65) (covers_one cut66)) (covers_join (covers_one cut67) (covers_join (covers_one cut68) (covers_one cut69))))) (covers_join (covers_join (covers_join (covers_one cut70) (covers_one cut71)) (covers_join (covers_one cut72) (covers_join (covers_one cut73) (covers_one cut74)))) (covers_join (covers_join (covers_one cut75) (covers_one cut76)) (covers_join (covers_one cut77) (covers_join (covers_one cut78) (covers_one cut79))))))
end PiPrefix.Window
