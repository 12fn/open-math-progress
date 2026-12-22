import Basic
namespace Jeffs
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem mark_copies0 : (part 0).filter (has (mark copies)) = [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 22, 24, 26, 32, 33, 36, 37, 40, 48, 49, 56, 64, 65, 66, 67, 68, 70, 96, 100] := by decide +kernel
theorem mark_copies1 : (part 1).filter (has (mark copies)) = [128, 129, 130, 131, 132, 134, 136, 140, 160, 168, 192, 193, 224] := by decide +kernel
theorem mark_copies2 : (part 2).filter (has (mark copies)) = [256, 257, 258, 259, 260, 261, 264, 265, 266, 267, 268, 269, 272, 273, 276, 277, 288, 289, 292, 293, 304, 305, 320, 321, 322, 323] := by decide +kernel
theorem mark_copies3 : (part 3).filter (has (mark copies)) = [384, 385, 386, 387, 448, 449] := by decide +kernel
theorem mark_copies4 : (part 4).filter (has (mark copies)) = [512, 513, 514, 515, 516, 517, 518, 520, 521, 522, 523, 524, 525, 528, 529, 530, 532, 533, 534, 536, 538, 544, 545, 548, 549, 552, 560, 561, 568, 576, 577, 578, 579, 580, 582, 608, 612] := by decide +kernel
theorem mark_copies5 : (part 5).filter (has (mark copies)) = [640, 641, 642, 643, 644, 646, 648, 652, 672, 680, 704, 705, 736] := by decide +kernel
theorem mark_copies6 : (part 6).filter (has (mark copies)) = [768, 769, 770, 771, 772, 773, 776, 777, 778, 779, 780, 781, 784, 785, 788, 789, 800, 801, 804, 805, 816, 817, 832, 833, 834, 835] := by decide +kernel
theorem mark_copies7 : (part 7).filter (has (mark copies)) = [896, 897, 898, 899, 960, 961] := by decide +kernel
theorem mark_copies_delta : delta 10 (mark copies) = [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 22, 24, 26, 32, 33, 36, 37, 40, 48, 49, 56, 64, 65, 66, 67, 68, 70, 96, 100, 128, 129, 130, 131, 132, 134, 136, 140, 160, 168, 192, 193, 224, 256, 257, 258, 259, 260, 261, 264, 265, 266, 267, 268, 269, 272, 273, 276, 277, 288, 289, 292, 293, 304, 305, 320, 321, 322, 323, 384, 385, 386, 387, 448, 449, 512, 513, 514, 515, 516, 517, 518, 520, 521, 522, 523, 524, 525, 528, 529, 530, 532, 533, 534, 536, 538, 544, 545, 548, 549, 552, 560, 561, 568, 576, 577, 578, 579, 580, 582, 608, 612, 640, 641, 642, 643, 644, 646, 648, 652, 672, 680, 704, 705, 736, 768, 769, 770, 771, 772, 773, 776, 777, 778, 779, 780, 781, 784, 785, 788, 789, 800, 801, 804, 805, 816, 817, 832, 833, 834, 835, 896, 897, 898, 899, 960, 961] := by
  unfold delta
  change (List.range 1024).filter _ = _
  rw [parts]
  simp only [List.filter_append, mark_copies0, mark_copies1, mark_copies2, mark_copies3, mark_copies4, mark_copies5, mark_copies6, mark_copies7]
  rfl


end Jeffs
