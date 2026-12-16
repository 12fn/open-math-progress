import Half
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table224891 : List ℕ := eval% guesses 224891 92214 4096 11 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness224891 : Success 224891 := by
  apply prove_row 224891 92214 4096 table224891 11
  · iterate 11 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table364331 : List ℕ := eval% guesses 364331 92626 4096 11 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness364331 : Success 364331 := by
  apply prove_row 364331 92626 4096 table364331 11
  · iterate 11 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table124439 : List ℕ := eval% guesses 124439 94176 4096 11 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness124439 : Success 124439 := by
  apply prove_row 124439 94176 4096 table124439 11
  · iterate 11 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table217963 : List ℕ := eval% guesses 217963 95111 4096 11 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness217963 : Success 217963 := by
  apply prove_row 217963 95111 4096 table217963 11
  · iterate 11 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table302111 : List ℕ := eval% guesses 302111 96282 4096 11 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness302111 : Success 302111 := by
  apply prove_row 302111 96282 4096 table302111 11
  · iterate 11 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table170069 : List ℕ := eval% guesses 170069 96828 4096 11 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness170069 : Success 170069 := by
  apply prove_row 170069 96828 4096 table170069 11
  · iterate 11 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table179743 : List ℕ := eval% guesses 179743 99731 4096 12 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness179743 : Success 179743 := by
  apply prove_row 179743 99731 4096 table179743 12
  · iterate 12 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table296321 : List ℕ := eval% guesses 296321 101594 4096 12 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness296321 : Success 296321 := by
  apply prove_row 296321 101594 4096 table296321 12
  · iterate 12 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table332201 : List ℕ := eval% guesses 332201 103498 4096 12 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness332201 : Success 332201 := by
  apply prove_row 332201 103498 4096 table332201 12
  · iterate 12 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table462079 : List ℕ := eval% guesses 462079 105187 4096 12 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness462079 : Success 462079 := by
  apply prove_row 462079 105187 4096 table462079 12
  · iterate 12 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table477311 : List ℕ := eval% guesses 477311 105214 4096 12 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness477311 : Success 477311 := by
  apply prove_row 477311 105214 4096 table477311 12
  · iterate 12 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table48703 : List ℕ := eval% guesses 48703 109415 4096 13 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness48703 : Success 48703 := by
  apply prove_row 48703 109415 4096 table48703 13
  · iterate 13 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table150103 : List ℕ := eval% guesses 150103 111391 4096 13 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness150103 : Success 150103 := by
  apply prove_row 150103 111391 4096 table150103 13
  · iterate 13 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraI : List ℕ := [224891, 364331, 124439, 217963, 302111, 170069, 179743, 296321, 332201, 462079, 477311, 48703, 150103]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneI : ∀ k ∈ extraI, Success k := by
  unfold extraI
  exact
    extend witness224891 <|
    extend witness364331 <|
    extend witness124439 <|
    extend witness217963 <|
    extend witness302111 <|
    extend witness170069 <|
    extend witness179743 <|
    extend witness296321 <|
    extend witness332201 <|
    extend witness462079 <|
    extend witness477311 <|
    extend witness48703 <|
    extend witness150103 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneI
