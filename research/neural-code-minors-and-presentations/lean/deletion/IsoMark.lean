import Basic
namespace Jeffs
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem mark_target_iso : Iso (mark target) (mark copies) := by
  apply iso_of_check
  unfold isoCheck
  rw [parts]
  simp only [List.all_append, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

end Jeffs
