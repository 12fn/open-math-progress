import Half
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table159821 : List ℕ := eval% guesses 159821 168770 4096 20 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness159821 : Success 159821 := by
  apply prove_row 159821 168770 4096 table159821 20
  · iterate 20 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table14459 : List ℕ := eval% guesses 14459 171144 4096 20 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness14459 : Success 14459 := by
  apply prove_row 14459 171144 4096 table14459 20
  · iterate 20 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table37837 : List ℕ := eval% guesses 37837 180873 4096 22 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness37837 : Success 37837 := by
  apply prove_row 37837 180873 4096 table37837 22
  · iterate 22 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table281143 : List ℕ := eval% guesses 281143 187639 4096 22 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness281143 : Success 281143 := by
  apply prove_row 281143 187639 4096 table281143 22
  · iterate 22 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraM : List ℕ := [159821, 14459, 37837, 281143]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneM : ∀ k ∈ extraM, Success k := by
  unfold extraM
  exact
    extend witness159821 <|
    extend witness14459 <|
    extend witness37837 <|
    extend witness281143 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneM
