import Half
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table285191 : List ℕ := eval% guesses 285191 201138 4096 24 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness285191 : Success 285191 := by
  apply prove_row 285191 201138 4096 table285191 24
  · iterate 24 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table331139 : List ℕ := eval% guesses 331139 201240 4096 24 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness331139 : Success 331139 := by
  apply prove_row 331139 201240 4096 table331139 24
  · iterate 24 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table370421 : List ℕ := eval% guesses 370421 201442 4096 24 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness370421 : Success 370421 := by
  apply prove_row 370421 201442 4096 table370421 24
  · iterate 24 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table132071 : List ℕ := eval% guesses 132071 202098 4096 24 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness132071 : Success 132071 := by
  apply prove_row 132071 202098 4096 table132071 24
  · iterate 24 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table408247 : List ℕ := eval% guesses 408247 205469 4096 25 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness408247 : Success 408247 := by
  apply prove_row 408247 205469 4096 table408247 25
  · iterate 25 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table132599 : List ℕ := eval% guesses 132599 206032 4096 25 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness132599 : Success 132599 := by
  apply prove_row 132599 206032 4096 table132599 25
  · iterate 25 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraN : List ℕ := [285191, 331139, 370421, 132071, 408247, 132599]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneN : ∀ k ∈ extraN, Success k := by
  unfold extraN
  exact
    extend witness285191 <|
    extend witness331139 <|
    extend witness370421 <|
    extend witness132071 <|
    extend witness408247 <|
    extend witness132599 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneN
