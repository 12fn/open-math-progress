import StageA
namespace RieselBatch
def extraB : List ℕ := [230017, 233227, 236377, 244841, 262391, 278713, 302047, 306749, 313777, 318463, 323737, 329413, 353999, 360817, 414373, 415559, 417937, 420239, 424631, 430439, 434099, 435269, 437009, 449143, 457213, 459701, 463961, 471547, 482711, 489367, 491017, 501209, 502979, 507613]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneB : ∀ k ∈ extraB, Success k := by
  unfold extraB
  exact
    extend (by_trace 230017 20045 3 (by decide +kernel)) <|
    extend (by_trace 233227 16517 3 (by decide +kernel)) <|
    extend (by_trace 236377 19693 3 (by decide +kernel)) <|
    extend (by_trace 244841 17890 3 (by decide +kernel)) <|
    extend (by_trace 262391 19766 3 (by decide +kernel)) <|
    extend (by_trace 278713 17159 3 (by decide +kernel)) <|
    extend (by_trace 302047 19737 3 (by decide +kernel)) <|
    extend (by_trace 306749 18916 3 (by decide +kernel)) <|
    extend (by_trace 313777 16713 3 (by decide +kernel)) <|
    extend (by_trace 318463 17707 3 (by decide +kernel)) <|
    extend (by_trace 323737 18001 3 (by decide +kernel)) <|
    extend (by_trace 329413 16947 3 (by decide +kernel)) <|
    extend (by_trace 353999 16932 3 (by decide +kernel)) <|
    extend (by_trace 360817 18285 3 (by decide +kernel)) <|
    extend (by_trace 414373 10703 3 (by decide +kernel)) <|
    extend (by_trace 415559 11444 3 (by decide +kernel)) <|
    extend (by_trace 417937 14725 3 (by decide +kernel)) <|
    extend (by_trace 420239 9488 3 (by decide +kernel)) <|
    extend (by_trace 424631 13166 3 (by decide +kernel)) <|
    extend (by_trace 430439 15600 3 (by decide +kernel)) <|
    extend (by_trace 434099 10420 3 (by decide +kernel)) <|
    extend (by_trace 435269 16060 3 (by decide +kernel)) <|
    extend (by_trace 437009 10196 3 (by decide +kernel)) <|
    extend (by_trace 449143 13347 3 (by decide +kernel)) <|
    extend (by_trace 457213 12839 3 (by decide +kernel)) <|
    extend (by_trace 459701 8706 3 (by decide +kernel)) <|
    extend (by_trace 463961 9794 3 (by decide +kernel)) <|
    extend (by_trace 471547 15141 3 (by decide +kernel)) <|
    extend (by_trace 482711 15046 3 (by decide +kernel)) <|
    extend (by_trace 489367 11393 3 (by decide +kernel)) <|
    extend (by_trace 491017 9141 3 (by decide +kernel)) <|
    extend (by_trace 501209 10008 3 (by decide +kernel)) <|
    extend (by_trace 502979 9044 3 (by decide +kernel)) <|
    extend (by_trace 507613 15019 3 (by decide +kernel)) <|
    (by simp)

end RieselBatch
