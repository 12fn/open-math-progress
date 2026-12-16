import Third
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table159371 : List ℕ := eval% points 159371 284166 4096 23 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness159371 : Success 159371 := by
  apply prove_third 159371 284166 4096 table159371 23
  · iterate 23 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table245051 : List ℕ := eval% points 245051 285750 4096 23 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness245051 : Success 245051 := by
  apply prove_third 245051 285750 4096 table245051 23
  · iterate 23 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table39269 : List ℕ := eval% points 39269 287048 4096 23 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness39269 : Success 39269 := by
  apply prove_third 39269 287048 4096 table39269 23
  · iterate 23 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table376993 : List ℕ := eval% points 376993 293603 4096 23 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness376993 : Success 376993 := by
  apply prove_third 376993 293603 4096 table376993 23
  · iterate 23 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table235601 : List ℕ := eval% points 235601 295338 4096 24 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness235601 : Success 235601 := by
  apply prove_third 235601 295338 4096 table235601 24
  · iterate 24 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraS : List ℕ := [159371, 245051, 39269, 376993, 235601]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneS : ∀ k ∈ extraS, Success k := by
  unfold extraS
  exact
    extend witness159371 <|
    extend witness245051 <|
    extend witness39269 <|
    extend witness376993 <|
    extend witness235601 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneS
