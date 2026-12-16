import Third
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table104917 : List ℕ := eval% points 104917 340181 4096 27 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness104917 : Success 104917 := by
  apply prove_third 104917 340181 4096 table104917 27
  · iterate 27 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table148901 : List ℕ := eval% points 148901 360338 4096 29 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness148901 : Success 148901 := by
  apply prove_third 148901 360338 4096 table148901 29
  · iterate 29 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table443857 : List ℕ := eval% points 443857 369457 4096 30 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness443857 : Success 443857 := by
  apply prove_third 443857 369457 4096 table443857 30
  · iterate 30 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraU : List ℕ := [104917, 148901, 443857]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneU : ∀ k ∈ extraU, Success k := by
  unfold extraU
  exact
    extend witness104917 <|
    extend witness148901 <|
    extend witness443857 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneU
