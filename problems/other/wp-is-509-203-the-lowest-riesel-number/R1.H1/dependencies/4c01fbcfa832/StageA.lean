import Trace
namespace RieselBatch

theorem extend {x : ℕ} {xs : List ℕ} (h : Success x) (hs : ∀ k ∈ xs, Success k) :
    ∀ k ∈ x :: xs, Success k := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl|he
  · exact h
  · exact hs _ he

def extraA : List ℕ := [1211, 8681, 10451, 13451, 16033, 19507, 22889, 24839, 24959, 29819, 36761, 43543, 44669, 46439, 46901, 50227, 50729, 50801, 52777, 58753, 59473, 63463, 64213, 65519, 76237, 85933, 86437, 94439, 94589, 96367, 97723, 108817, 115151, 115915, 122879, 125707, 126389, 129119, 131321, 132217, 136421, 139183, 142619, 156101, 157957, 164921, 164981, 165491, 166483, 168907, 169709, 175121, 180133, 183523, 186059, 192581, 194527, 194819, 195875, 204397, 205781, 207311, 209647, 212321, 213553, 217499, 220829, 220931, 225689, 228509, 236893, 237659, 239887, 241987, 245563, 246731, 247597, 248047, 250091, 253507, 260261, 263669, 266459, 282395, 283481, 288943, 290707, 291463, 293647, 295303, 299909, 300089, 301267, 303689, 305377, 306637, 307631, 310843, 312869, 317969, 322877, 325571, 326047, 335353, 345967, 348037, 352123, 353375, 355693, 363119, 363359, 364079, 369163, 373573, 375097, 379693, 400093, 401969]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneA : ∀ k ∈ extraA, Success k := by
  unfold extraA
  exact
    extend (by_trace 1211 25242 3 (by decide +kernel)) <|
    extend (by_trace 8681 8458 3 (by decide +kernel)) <|
    extend (by_trace 10451 19246 3 (by decide +kernel)) <|
    extend (by_trace 13451 10562 3 (by decide +kernel)) <|
    extend (by_trace 16033 8547 3 (by decide +kernel)) <|
    extend (by_trace 19507 9713 3 (by decide +kernel)) <|
    extend (by_trace 22889 16692 3 (by decide +kernel)) <|
    extend (by_trace 24839 20436 3 (by decide +kernel)) <|
    extend (by_trace 24959 8976 3 (by decide +kernel)) <|
    extend (by_trace 29819 13052 3 (by decide +kernel)) <|
    extend (by_trace 36761 12018 3 (by decide +kernel)) <|
    extend (by_trace 43543 9419 3 (by decide +kernel)) <|
    extend (by_trace 44669 8560 3 (by decide +kernel)) <|
    extend (by_trace 46439 15088 3 (by decide +kernel)) <|
    extend (by_trace 46901 9346 3 (by decide +kernel)) <|
    extend (by_trace 50227 11893 3 (by decide +kernel)) <|
    extend (by_trace 50729 14788 3 (by decide +kernel)) <|
    extend (by_trace 50801 8970 3 (by decide +kernel)) <|
    extend (by_trace 52777 8333 3 (by decide +kernel)) <|
    extend (by_trace 58753 11955 3 (by decide +kernel)) <|
    extend (by_trace 59473 10187 3 (by decide +kernel)) <|
    extend (by_trace 63463 17219 3 (by decide +kernel)) <|
    extend (by_trace 64213 13839 3 (by decide +kernel)) <|
    extend (by_trace 65519 11148 3 (by decide +kernel)) <|
    extend (by_trace 76237 13085 3 (by decide +kernel)) <|
    extend (by_trace 85933 14383 3 (by decide +kernel)) <|
    extend (by_trace 86437 8933 3 (by decide +kernel)) <|
    extend (by_trace 94439 12424 3 (by decide +kernel)) <|
    extend (by_trace 94589 13436 3 (by decide +kernel)) <|
    extend (by_trace 96367 9409 3 (by decide +kernel)) <|
    extend (by_trace 97723 9447 3 (by decide +kernel)) <|
    extend (by_trace 108817 9429 3 (by decide +kernel)) <|
    extend (by_trace 115151 10930 3 (by decide +kernel)) <|
    extend (by_trace 115915 16389 4 (by decide +kernel)) <|
    extend (by_trace 122879 8812 3 (by decide +kernel)) <|
    extend (by_trace 125707 19021 3 (by decide +kernel)) <|
    extend (by_trace 126389 15576 3 (by decide +kernel)) <|
    extend (by_trace 129119 19584 3 (by decide +kernel)) <|
    extend (by_trace 131321 16910 3 (by decide +kernel)) <|
    extend (by_trace 132217 15281 3 (by decide +kernel)) <|
    extend (by_trace 136421 13534 3 (by decide +kernel)) <|
    extend (by_trace 139183 8419 3 (by decide +kernel)) <|
    extend (by_trace 142619 18716 3 (by decide +kernel)) <|
    extend (by_trace 156101 10798 3 (by decide +kernel)) <|
    extend (by_trace 157957 16065 3 (by decide +kernel)) <|
    extend (by_trace 164921 13258 3 (by decide +kernel)) <|
    extend (by_trace 164981 17806 3 (by decide +kernel)) <|
    extend (by_trace 165491 14486 3 (by decide +kernel)) <|
    extend (by_trace 166483 16243 3 (by decide +kernel)) <|
    extend (by_trace 168907 9225 3 (by decide +kernel)) <|
    extend (by_trace 169709 18856 3 (by decide +kernel)) <|
    extend (by_trace 175121 13402 3 (by decide +kernel)) <|
    extend (by_trace 180133 19879 3 (by decide +kernel)) <|
    extend (by_trace 183523 15387 3 (by decide +kernel)) <|
    extend (by_trace 186059 14932 3 (by decide +kernel)) <|
    extend (by_trace 192581 11006 3 (by decide +kernel)) <|
    extend (by_trace 194527 11573 3 (by decide +kernel)) <|
    extend (by_trace 194819 15256 3 (by decide +kernel)) <|
    extend (by_trace 195875 9350 4 (by decide +kernel)) <|
    extend (by_trace 204397 8673 3 (by decide +kernel)) <|
    extend (by_trace 205781 8334 3 (by decide +kernel)) <|
    extend (by_trace 207311 8998 3 (by decide +kernel)) <|
    extend (by_trace 209647 8561 3 (by decide +kernel)) <|
    extend (by_trace 212321 13838 3 (by decide +kernel)) <|
    extend (by_trace 213553 12771 3 (by decide +kernel)) <|
    extend (by_trace 217499 11244 3 (by decide +kernel)) <|
    extend (by_trace 220829 15960 3 (by decide +kernel)) <|
    extend (by_trace 220931 8930 3 (by decide +kernel)) <|
    extend (by_trace 225689 10800 3 (by decide +kernel)) <|
    extend (by_trace 228509 9980 3 (by decide +kernel)) <|
    extend (by_trace 236893 14751 3 (by decide +kernel)) <|
    extend (by_trace 237659 15856 3 (by decide +kernel)) <|
    extend (by_trace 239887 13473 3 (by decide +kernel)) <|
    extend (by_trace 241987 11277 3 (by decide +kernel)) <|
    extend (by_trace 245563 10319 3 (by decide +kernel)) <|
    extend (by_trace 246731 12078 3 (by decide +kernel)) <|
    extend (by_trace 247597 9917 3 (by decide +kernel)) <|
    extend (by_trace 248047 11613 3 (by decide +kernel)) <|
    extend (by_trace 250091 15690 3 (by decide +kernel)) <|
    extend (by_trace 253507 10833 3 (by decide +kernel)) <|
    extend (by_trace 260261 16202 3 (by decide +kernel)) <|
    extend (by_trace 263669 9864 3 (by decide +kernel)) <|
    extend (by_trace 266459 8852 3 (by decide +kernel)) <|
    extend (by_trace 282395 11218 4 (by decide +kernel)) <|
    extend (by_trace 283481 9394 3 (by decide +kernel)) <|
    extend (by_trace 288943 9227 3 (by decide +kernel)) <|
    extend (by_trace 290707 8457 3 (by decide +kernel)) <|
    extend (by_trace 291463 10791 3 (by decide +kernel)) <|
    extend (by_trace 293647 11225 3 (by decide +kernel)) <|
    extend (by_trace 295303 11711 3 (by decide +kernel)) <|
    extend (by_trace 299909 8828 3 (by decide +kernel)) <|
    extend (by_trace 300089 15160 3 (by decide +kernel)) <|
    extend (by_trace 301267 12493 3 (by decide +kernel)) <|
    extend (by_trace 303689 10916 3 (by decide +kernel)) <|
    extend (by_trace 305377 11457 3 (by decide +kernel)) <|
    extend (by_trace 306637 10273 3 (by decide +kernel)) <|
    extend (by_trace 307631 8254 3 (by decide +kernel)) <|
    extend (by_trace 310843 10775 3 (by decide +kernel)) <|
    extend (by_trace 312869 16116 3 (by decide +kernel)) <|
    extend (by_trace 317969 14300 3 (by decide +kernel)) <|
    extend (by_trace 322877 8328 4 (by decide +kernel)) <|
    extend (by_trace 325571 10610 3 (by decide +kernel)) <|
    extend (by_trace 326047 8801 3 (by decide +kernel)) <|
    extend (by_trace 335353 14591 3 (by decide +kernel)) <|
    extend (by_trace 345967 10269 3 (by decide +kernel)) <|
    extend (by_trace 348037 9113 3 (by decide +kernel)) <|
    extend (by_trace 352123 14995 3 (by decide +kernel)) <|
    extend (by_trace 353375 9382 4 (by decide +kernel)) <|
    extend (by_trace 355693 10203 3 (by decide +kernel)) <|
    extend (by_trace 363119 9712 3 (by decide +kernel)) <|
    extend (by_trace 363359 9788 3 (by decide +kernel)) <|
    extend (by_trace 364079 9052 3 (by decide +kernel)) <|
    extend (by_trace 369163 9099 3 (by decide +kernel)) <|
    extend (by_trace 373573 9167 3 (by decide +kernel)) <|
    extend (by_trace 375097 12421 3 (by decide +kernel)) <|
    extend (by_trace 379693 9655 3 (by decide +kernel)) <|
    extend (by_trace 400093 12815 3 (by decide +kernel)) <|
    extend (by_trace 401969 14732 3 (by decide +kernel)) <|
    (by simp)

end RieselBatch
