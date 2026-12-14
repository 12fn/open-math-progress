import Coverage
namespace PiPrefix.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem cut80 : ok 80 := by decide +kernel
private theorem cut81 : ok 81 := by decide +kernel
private theorem cut82 : ok 82 := by decide +kernel
private theorem cut83 : ok 83 := by decide +kernel
private theorem cut84 : ok 84 := by decide +kernel
private theorem cut85 : ok 85 := by decide +kernel
private theorem cut86 : ok 86 := by decide +kernel
private theorem cut87 : ok 87 := by decide +kernel
private theorem cut88 : ok 88 := by decide +kernel
private theorem cut89 : ok 89 := by decide +kernel
private theorem cut90 : ok 90 := by decide +kernel
private theorem cut91 : ok 91 := by decide +kernel
private theorem cut92 : ok 92 := by decide +kernel
private theorem cut93 : ok 93 := by decide +kernel
private theorem cut94 : ok 94 := by decide +kernel
private theorem cut95 : ok 95 := by decide +kernel
private theorem cut96 : ok 96 := by decide +kernel
private theorem cut97 : ok 97 := by decide +kernel
private theorem cut98 : ok 98 := by decide +kernel
private theorem cut99 : ok 99 := by decide +kernel
theorem group4 : Covers 80 20 :=
  (covers_join (covers_join (covers_join (covers_join (covers_one cut80) (covers_one cut81)) (covers_join (covers_one cut82) (covers_join (covers_one cut83) (covers_one cut84)))) (covers_join (covers_join (covers_one cut85) (covers_one cut86)) (covers_join (covers_one cut87) (covers_join (covers_one cut88) (covers_one cut89))))) (covers_join (covers_join (covers_join (covers_one cut90) (covers_one cut91)) (covers_join (covers_one cut92) (covers_join (covers_one cut93) (covers_one cut94)))) (covers_join (covers_join (covers_one cut95) (covers_one cut96)) (covers_join (covers_one cut97) (covers_join (covers_one cut98) (covers_one cut99))))))
end PiPrefix.Window
