import Third
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table220063 : List ℕ := eval% points 220063 306335 4096 24 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness220063 : Success 220063 := by
  apply prove_third 220063 306335 4096 table220063 24
  · iterate 24 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table42779 : List ℕ := eval% points 42779 322908 4096 26 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness42779 : Success 42779 := by
  apply prove_third 42779 322908 4096 table42779 26
  · iterate 26 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table189463 : List ℕ := eval% points 189463 324103 4096 26 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness189463 : Success 189463 := by
  apply prove_third 189463 324103 4096 table189463 26
  · iterate 26 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraT : List ℕ := [220063, 42779, 189463]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneT : ∀ k ∈ extraT, Success k := by
  unfold extraT
  exact
    extend witness220063 <|
    extend witness42779 <|
    extend witness189463 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneT
