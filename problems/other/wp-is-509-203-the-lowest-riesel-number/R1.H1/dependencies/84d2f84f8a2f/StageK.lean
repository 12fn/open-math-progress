import Half
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table438523 : List ℕ := eval% guesses 438523 135415 4096 16 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness438523 : Success 438523 := by
  apply prove_row 438523 135415 4096 table438523 16
  · iterate 16 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table130297 : List ℕ := eval% guesses 130297 136645 4096 16 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness130297 : Success 130297 := by
  apply prove_row 130297 136645 4096 table130297 16
  · iterate 16 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table499031 : List ℕ := eval% guesses 499031 139894 4096 17 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness499031 : Success 499031 := by
  apply prove_row 499031 139894 4096 table499031 17
  · iterate 17 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table190229 : List ℕ := eval% guesses 190229 141576 4096 17 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness190229 : Success 190229 := by
  apply prove_row 190229 141576 4096 table190229 17
  · iterate 17 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table178747 : List ℕ := eval% guesses 178747 144789 4096 17 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness178747 : Success 178747 := by
  apply prove_row 178747 144789 4096 table178747 17
  · iterate 17 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table256267 : List ℕ := eval% guesses 256267 148941 4096 18 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness256267 : Success 256267 := by
  apply prove_row 256267 148941 4096 table256267 18
  · iterate 18 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table185767 : List ℕ := eval% guesses 185767 149009 4096 18 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness185767 : Success 185767 := by
  apply prove_row 185767 149009 4096 table185767 18
  · iterate 18 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraK : List ℕ := [438523, 130297, 499031, 190229, 178747, 256267, 185767]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneK : ∀ k ∈ extraK, Success k := by
  unfold extraK
  exact
    extend witness438523 <|
    extend witness130297 <|
    extend witness499031 <|
    extend witness190229 <|
    extend witness178747 <|
    extend witness256267 <|
    extend witness185767 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneK
