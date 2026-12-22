import Basic
namespace Jeffs
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem mark_target0 : (part 0).filter (has (mark target)) = [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 22, 24, 26, 32, 33, 36, 37, 40, 48, 49, 56, 64, 65, 66, 67, 68, 70, 96, 100] := by decide +kernel
theorem mark_target1 : (part 1).filter (has (mark target)) = [128, 129, 130, 131, 132, 134, 136, 140, 160, 168, 192, 193, 224] := by decide +kernel
theorem mark_target2 : (part 2).filter (has (mark target)) = [] := by decide +kernel
theorem mark_target3 : (part 3).filter (has (mark target)) = [] := by decide +kernel
theorem mark_target4 : (part 4).filter (has (mark target)) = [512, 513, 514, 515, 516, 517, 518, 520, 521, 522, 523, 524, 525, 528, 529, 530, 532, 533, 534, 536, 538, 544, 545, 548, 549, 552, 560, 561, 568, 576, 577, 578, 579, 580, 582, 608, 612] := by decide +kernel
theorem mark_target5 : (part 5).filter (has (mark target)) = [640, 641, 642, 643, 644, 646, 648, 652, 672, 680, 704, 705, 736] := by decide +kernel
theorem mark_target6 : (part 6).filter (has (mark target)) = [] := by decide +kernel
theorem mark_target7 : (part 7).filter (has (mark target)) = [] := by decide +kernel
theorem mark_target_delta : delta 10 (mark target) = [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 22, 24, 26, 32, 33, 36, 37, 40, 48, 49, 56, 64, 65, 66, 67, 68, 70, 96, 100, 128, 129, 130, 131, 132, 134, 136, 140, 160, 168, 192, 193, 224, 512, 513, 514, 515, 516, 517, 518, 520, 521, 522, 523, 524, 525, 528, 529, 530, 532, 533, 534, 536, 538, 544, 545, 548, 549, 552, 560, 561, 568, 576, 577, 578, 579, 580, 582, 608, 612, 640, 641, 642, 643, 644, 646, 648, 652, 672, 680, 704, 705, 736] := by
  unfold delta
  change (List.range 1024).filter _ = _
  rw [parts]
  simp only [List.filter_append, mark_target0, mark_target1, mark_target2, mark_target3, mark_target4, mark_target5, mark_target6, mark_target7]
  rfl

end Jeffs
