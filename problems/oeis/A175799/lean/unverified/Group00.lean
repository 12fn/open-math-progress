import Coverage
namespace PiPrefix.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem cut0 : ok 0 := by decide +kernel
private theorem cut1 : ok 1 := by decide +kernel
private theorem cut2 : ok 2 := by decide +kernel
private theorem cut3 : ok 3 := by decide +kernel
private theorem cut4 : ok 4 := by decide +kernel
private theorem cut5 : ok 5 := by decide +kernel
private theorem cut6 : ok 6 := by decide +kernel
private theorem cut7 : ok 7 := by decide +kernel
private theorem cut8 : ok 8 := by decide +kernel
private theorem cut9 : ok 9 := by decide +kernel
private theorem cut10 : ok 10 := by decide +kernel
private theorem cut11 : ok 11 := by decide +kernel
private theorem cut12 : ok 12 := by decide +kernel
private theorem cut13 : ok 13 := by decide +kernel
private theorem cut14 : ok 14 := by decide +kernel
private theorem cut15 : ok 15 := by decide +kernel
private theorem cut16 : ok 16 := by decide +kernel
private theorem cut17 : ok 17 := by decide +kernel
private theorem cut18 : ok 18 := by decide +kernel
private theorem cut19 : ok 19 := by decide +kernel
theorem group0 : Covers 0 20 :=
  (covers_join (covers_join (covers_join (covers_join (covers_one cut0) (covers_one cut1)) (covers_join (covers_one cut2) (covers_join (covers_one cut3) (covers_one cut4)))) (covers_join (covers_join (covers_one cut5) (covers_one cut6)) (covers_join (covers_one cut7) (covers_join (covers_one cut8) (covers_one cut9))))) (covers_join (covers_join (covers_join (covers_one cut10) (covers_one cut11)) (covers_join (covers_one cut12) (covers_join (covers_one cut13) (covers_one cut14)))) (covers_join (covers_join (covers_one cut15) (covers_one cut16)) (covers_join (covers_one cut17) (covers_join (covers_one cut18) (covers_one cut19))))))
end PiPrefix.Window
