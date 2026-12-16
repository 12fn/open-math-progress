import Half
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table307211 : List ℕ := eval% guesses 307211 241978 4096 29 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness307211 : Success 307211 := by
  apply prove_row 307211 241978 4096 table307211 29
  · iterate 29 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table217807 : List ℕ := eval% guesses 217807 243537 4096 29 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness217807 : Success 217807 := by
  apply prove_row 217807 243537 4096 table217807 29
  · iterate 29 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table466783 : List ℕ := eval% guesses 466783 245839 4096 30 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness466783 : Success 466783 := by
  apply prove_row 466783 245839 4096 table466783 30
  · iterate 30 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraP : List ℕ := [307211, 217807, 466783]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneP : ∀ k ∈ extraP, Success k := by
  unfold extraP
  exact
    extend witness307211 <|
    extend witness217807 <|
    extend witness466783 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneP
