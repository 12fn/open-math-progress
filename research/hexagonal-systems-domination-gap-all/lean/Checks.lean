import Tables
namespace HexTree
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

theorem ordinary : Sound G false := by
  constructor
  · unfold tipOK Local
    decide +kernel
  · unfold oneOK Local
    decide +kernel
  · unfold forkOK Local
    decide +kernel
  · unfold Finish
    decide +kernel

theorem prices : Bounds G I p := by
  constructor <;> decide +kernel

theorem independent : Sound I true := by
  constructor
  · unfold tipOK Local
    decide +kernel
  · unfold oneOK Local
    decide +kernel
  · unfold forkOK Local
    decide +kernel
  · unfold Finish
    decide +kernel

end HexTree
