import Third
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table27253 : List ℕ := eval% points 27253 272347 4096 22 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness27253 : Success 27253 := by
  apply prove_third 27253 272347 4096 table27253 22
  · iterate 22 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table130139 : List ℕ := eval% points 130139 280296 4096 22 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness130139 : Success 130139 := by
  apply prove_third 130139 280296 4096 table130139 22
  · iterate 22 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraR : List ℕ := [27253, 130139]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneR : ∀ k ∈ extraR, Success k := by
  unfold extraR
  exact
    extend witness27253 <|
    extend witness130139 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneR
