import StageC
namespace RieselBatch
def extraD : List ℕ := [456959, 483907, 505649, 508979]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneD : ∀ k ∈ extraD, Success k := by
  unfold extraD
  exact
    extend (by_trace 456959 20016 3 (by decide +kernel)) <|
    extend (by_trace 483907 18089 3 (by decide +kernel)) <|
    extend (by_trace 505649 18644 3 (by decide +kernel)) <|
    extend (by_trace 508979 17088 3 (by decide +kernel)) <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneD
