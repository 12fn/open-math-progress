import Half
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table392737 : List ℕ := eval% guesses 392737 248517 4096 30 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness392737 : Success 392737 := by
  apply prove_row 392737 248517 4096 table392737 30
  · iterate 30 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table81517 : List ℕ := eval% guesses 81517 258321 4096 31 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness81517 : Success 81517 := by
  apply prove_row 81517 258321 4096 table81517 31
  · iterate 31 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table144817 : List ℕ := eval% guesses 144817 258857 4096 31 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness144817 : Success 144817 := by
  apply prove_row 144817 258857 4096 table144817 31
  · iterate 31 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraQ : List ℕ := [392737, 81517, 144817]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneQ : ∀ k ∈ extraQ, Success k := by
  unfold extraQ
  exact
    extend witness392737 <|
    extend witness81517 <|
    extend witness144817 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneQ
