import Cup.StepArithDefs
namespace Cup
set_option maxRecDepth 100000
theorem t1 : (stepCase 0).N1 := by decide +kernel
theorem t2 : (stepCase 0).N2 := by decide +kernel
theorem t3 : (stepCase 0).N3 := by decide +kernel
theorem t5 : (stepCase 0).N5 := by decide +kernel
theorem t6 : (stepCase 0).N6 := by decide +kernel
end Cup
