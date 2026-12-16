import Coverage
namespace PiPrefix.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem cut40 : ok 40 := by decide +kernel
private theorem cut41 : ok 41 := by decide +kernel
private theorem cut42 : ok 42 := by decide +kernel
private theorem cut43 : ok 43 := by decide +kernel
private theorem cut44 : ok 44 := by decide +kernel
private theorem cut45 : ok 45 := by decide +kernel
private theorem cut46 : ok 46 := by decide +kernel
private theorem cut47 : ok 47 := by decide +kernel
private theorem cut48 : ok 48 := by decide +kernel
private theorem cut49 : ok 49 := by decide +kernel
private theorem cut50 : ok 50 := by decide +kernel
private theorem cut51 : ok 51 := by decide +kernel
private theorem cut52 : ok 52 := by decide +kernel
private theorem cut53 : ok 53 := by decide +kernel
private theorem cut54 : ok 54 := by decide +kernel
private theorem cut55 : ok 55 := by decide +kernel
private theorem cut56 : ok 56 := by decide +kernel
private theorem cut57 : ok 57 := by decide +kernel
private theorem cut58 : ok 58 := by decide +kernel
private theorem cut59 : ok 59 := by decide +kernel
theorem group2 : Covers 40 20 :=
  (covers_join (covers_join (covers_join (covers_join (covers_one cut40) (covers_one cut41)) (covers_join (covers_one cut42) (covers_join (covers_one cut43) (covers_one cut44)))) (covers_join (covers_join (covers_one cut45) (covers_one cut46)) (covers_join (covers_one cut47) (covers_join (covers_one cut48) (covers_one cut49))))) (covers_join (covers_join (covers_join (covers_one cut50) (covers_one cut51)) (covers_join (covers_one cut52) (covers_join (covers_one cut53) (covers_one cut54)))) (covers_join (covers_join (covers_one cut55) (covers_one cut56)) (covers_join (covers_one cut57) (covers_join (covers_one cut58) (covers_one cut59))))))
end PiPrefix.Window
