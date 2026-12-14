import Reach
import WalkInvariant
import OrbitCertificate

namespace OMA.S_oeis_a197988.Two0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def sampleFlip : Equiv.Perm (Fin 54) where
  toFun := fun d => (#[3, 33, 6, 0, 8, 36, 2, 11, 4, 13, 41, 7, 15, 9, 18, 12, 20, 47, 14, 23, 16, 25, 50, 19, 27, 21, 30, 24, 32, 53, 26, 35, 28, 1, 38, 31, 5, 42, 34, 46, 43, 10, 37, 40, 51, 49, 39, 17, 52, 45, 22, 44, 48, 29] : Array (Fin 54)).getD d.val 0
  invFun := fun d => (#[3, 33, 6, 0, 8, 36, 2, 11, 4, 13, 41, 7, 15, 9, 18, 12, 20, 47, 14, 23, 16, 25, 50, 19, 27, 21, 30, 24, 32, 53, 26, 35, 28, 1, 38, 31, 5, 42, 34, 46, 43, 10, 37, 40, 51, 49, 39, 17, 52, 45, 22, 44, 48, 29] : Array (Fin 54)).getD d.val 0
  left_inv := by intro d; fin_cases d <;> rfl
  right_inv := by intro d; fin_cases d <;> rfl

def sampleTurn : Equiv.Perm (Fin 54) where
  toFun := fun d => (#[1, 0, 3, 2, 5, 6, 4, 8, 7, 10, 11, 9, 13, 12, 15, 14, 17, 18, 16, 20, 19, 22, 23, 21, 25, 24, 27, 26, 29, 30, 28, 32, 31, 34, 35, 33, 37, 38, 36, 40, 41, 39, 43, 44, 42, 46, 47, 45, 49, 50, 48, 52, 53, 51] : Array (Fin 54)).getD d.val 0
  invFun := fun d => (#[1, 0, 3, 2, 6, 4, 5, 8, 7, 11, 9, 10, 13, 12, 15, 14, 18, 16, 17, 20, 19, 23, 21, 22, 25, 24, 27, 26, 30, 28, 29, 32, 31, 35, 33, 34, 38, 36, 37, 41, 39, 40, 44, 42, 43, 47, 45, 46, 50, 48, 49, 53, 51, 52] : Array (Fin 54)).getD d.val 0
  left_inv := by intro d; fin_cases d <;> rfl
  right_inv := by intro d; fin_cases d <;> rfl

abbrev sample : MapData := ⟨54, sampleFlip, sampleTurn, 0⟩


def turnOrbitTable : Fin 54 → Finset (Fin 54) := fun d => (#[ {0,1}, {0,1}, {2,3}, {2,3}, {4,5,6}, {4,5,6}, {4,5,6}, {7,8}, {7,8}, {9,10,11}, {9,10,11}, {9,10,11}, {12,13}, {12,13}, {14,15}, {14,15}, {16,17,18}, {16,17,18}, {16,17,18}, {19,20}, {19,20}, {21,22,23}, {21,22,23}, {21,22,23}, {24,25}, {24,25}, {26,27}, {26,27}, {28,29,30}, {28,29,30}, {28,29,30}, {31,32}, {31,32}, {33,34,35}, {33,34,35}, {33,34,35}, {36,37,38}, {36,37,38}, {36,37,38}, {39,40,41}, {39,40,41}, {39,40,41}, {42,43,44}, {42,43,44}, {42,43,44}, {45,46,47}, {45,46,47}, {45,46,47}, {48,49,50}, {48,49,50}, {48,49,50}, {51,52,53}, {51,52,53}, {51,52,53} ] : Array (Finset (Fin 54))).getD d.val ∅
def turnLabel (d : Fin 54) : ℕ := (#[ 0,0,1,1,2,2,2,3,3,4,4,4,5,5,6,6,7,7,7,8,8,9,9,9,10,10,11,11,12,12,12,13,13,14,14,14,15,15,15,16,16,16,17,17,17,18,18,18,19,19,19,20,20,20 ] : Array ℕ).getD d.val 0

def turnRepresentative (a : ℕ) : Fin 54 := (#[ 0,2,4,7,9,12,14,16,19,21,24,26,28,31,33,36,39,42,45,48,51 ] : Array (Fin 54)).getD a 0

def turnSteps (d : Fin 54) : ℕ := (#[ 0,1,0,1,0,2,1,0,1,0,2,1,0,1,0,1,0,2,1,0,1,0,2,1,0,1,0,1,0,2,1,0,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1 ] : Array ℕ).getD d.val 0

lemma turn_label_invariant : ∀ d, turnLabel (sample.turn d)=turnLabel d := by decide +kernel

lemma turn_paths : ∀ d, (sample.turn^turnSteps d) d=turnRepresentative (turnLabel d) := by
  intro d
  fin_cases d <;> decide +kernel

lemma turn_label_membership : ∀ d e, turnLabel d=turnLabel e ↔ e∈turnOrbitTable d := by decide +kernel

lemma turn_orbit_table (d : Fin 54) : orbit sample.turn d=turnOrbitTable d := by
  ext e
  rw [mem_orbit, sameCycle_iff_label sample.turn turnLabel turnRepresentative turnSteps
    turn_label_invariant turn_paths, turn_label_membership]
lemma turn_sameCycle (d e : Fin 54) : sample.turn.SameCycle d e ↔ e∈turnOrbitTable d := by
  rw [← mem_orbit, turn_orbit_table]

#print turn_orbit_table
#print turn_sameCycle
example : ∀ d, ¬ sample.turn.SameCycle d (sample.flip d) := by
  intro d
  rw [turn_sameCycle]
  trace_state
  fail_if_success trivial
  done
example : orbits sample.turn = Finset.univ.image turnOrbitTable := by
  unfold orbits
  trace_state
  simp only [turn_orbit_table]
  trace_state
  done
end OMA.S_oeis_a197988.Two0
