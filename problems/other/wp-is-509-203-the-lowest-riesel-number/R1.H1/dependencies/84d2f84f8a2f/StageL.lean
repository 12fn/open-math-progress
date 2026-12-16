import Half
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table111763 : List ℕ := eval% guesses 111763 155551 4096 18 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness111763 : Success 111763 := by
  apply prove_row 111763 155551 4096 table111763 18
  · iterate 18 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table325859 : List ℕ := eval% guesses 325859 156148 4096 19 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness325859 : Success 325859 := by
  apply prove_row 325859 156148 4096 table325859 19
  · iterate 19 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table471127 : List ℕ := eval% guesses 471127 157629 4096 19 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness471127 : Success 471127 := by
  apply prove_row 471127 157629 4096 table471127 19
  · iterate 19 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table107167 : List ℕ := eval% guesses 107167 159161 4096 19 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness107167 : Success 107167 := by
  apply prove_row 107167 159161 4096 table107167 19
  · iterate 19 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table11519 : List ℕ := eval% guesses 11519 164444 4096 20 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness11519 : Success 11519 := by
  apply prove_row 11519 164444 4096 table11519 20
  · iterate 20 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table111253 : List ℕ := eval% guesses 111253 165379 4096 20 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness111253 : Success 111253 := by
  apply prove_row 111253 165379 4096 table111253 20
  · iterate 20 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraL : List ℕ := [111763, 325859, 471127, 107167, 11519, 111253]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneL : ∀ k ∈ extraL, Success k := by
  unfold extraL
  exact
    extend witness111763 <|
    extend witness325859 <|
    extend witness471127 <|
    extend witness107167 <|
    extend witness11519 <|
    extend witness111253 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneL
