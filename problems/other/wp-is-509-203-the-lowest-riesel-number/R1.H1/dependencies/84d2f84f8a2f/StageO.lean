import Half
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table485773 : List ℕ := eval% guesses 485773 216487 4096 26 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness485773 : Success 485773 := by
  apply prove_row 485773 216487 4096 table485773 26
  · iterate 26 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table393209 : List ℕ := eval% guesses 393209 221216 4096 27 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness393209 : Success 393209 := by
  apply prove_row 393209 221216 4096 table393209 27
  · iterate 27 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table105697 : List ℕ := eval% guesses 105697 223233 4096 27 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness105697 : Success 105697 := by
  apply prove_row 105697 223233 4096 table105697 27
  · iterate 27 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table105569 : List ℕ := eval% guesses 105569 235200 4096 28 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness105569 : Success 105569 := by
  apply prove_row 105569 235200 4096 table105569 28
  · iterate 28 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table321043 : List ℕ := eval% guesses 321043 238303 4096 29 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness321043 : Success 321043 := by
  apply prove_row 321043 238303 4096 table321043 29
  · iterate 29 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table25229 : List ℕ := eval% guesses 25229 238652 4096 29 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness25229 : Success 25229 := by
  apply prove_row 25229 238652 4096 table25229 29
  · iterate 29 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraO : List ℕ := [485773, 393209, 105697, 105569, 321043, 25229]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneO : ∀ k ∈ extraO, Success k := by
  unfold extraO
  exact
    extend witness485773 <|
    extend witness393209 <|
    extend witness105697 <|
    extend witness105569 <|
    extend witness321043 <|
    extend witness25229 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneO
