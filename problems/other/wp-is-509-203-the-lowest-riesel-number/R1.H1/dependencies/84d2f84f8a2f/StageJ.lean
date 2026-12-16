import Half
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table444847 : List ℕ := eval% guesses 444847 112497 4096 13 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness444847 : Success 444847 := by
  apply prove_row 444847 112497 4096 table444847 13
  · iterate 13 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table483479 : List ℕ := eval% guesses 483479 115376 4096 14 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness483479 : Success 483479 := by
  apply prove_row 483479 115376 4096 table483479 14
  · iterate 14 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table362707 : List ℕ := eval% guesses 362707 119925 4096 14 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness362707 : Success 362707 := by
  apply prove_row 362707 119925 4096 table362707 14
  · iterate 14 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table358889 : List ℕ := eval% guesses 358889 122900 4096 15 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness358889 : Success 358889 := by
  apply prove_row 358889 122900 4096 table358889 15
  · iterate 15 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table420067 : List ℕ := eval% guesses 420067 125733 4096 15 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness420067 : Success 420067 := by
  apply prove_row 420067 125733 4096 table420067 15
  · iterate 15 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table182939 : List ℕ := eval% guesses 182939 127180 4096 15 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness182939 : Success 182939 := by
  apply prove_row 182939 127180 4096 table182939 15
  · iterate 15 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraJ : List ℕ := [444847, 483479, 362707, 358889, 420067, 182939]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneJ : ∀ k ∈ extraJ, Success k := by
  unfold extraJ
  exact
    extend witness444847 <|
    extend witness483479 <|
    extend witness362707 <|
    extend witness358889 <|
    extend witness420067 <|
    extend witness182939 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneJ
