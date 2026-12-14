import SmallMaps
import CycleCertificate
namespace OMA.A198014Work
open OMA.S_oeis_a198014
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def vertexOne : Fin 40 → Fin 16 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 12, 11, 10, 13, 13, 10, 9, 8, 14, 14, 8, 7, 6, 5, 15, 15, 5, 4, 3, 2, 0, 13, 14, 15, 2, 1]
def faceOne : Fin 40 → Fin 6 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5]
def cycleOneRoot : Fin 16 → Fin 40 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 22, 28]
def cycleOneSteps : Fin 40 → ℕ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 1, 1, 2, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1]
theorem cycleOne (d e : Fin 40) :
    (patchOne.turn).SameCycle d e ↔ vertexOne d = vertexOne e := by
  apply sameCycle_iff_color (patchOne.turn) vertexOne cycleOneRoot cycleOneSteps
  · change ∀ a : Fin 40, _
    unfold patchOne
    decide
  · change ∀ a : Fin 40, @Eq (Fin 40) _ _
    unfold patchOne
    decide

def faceCycleOneRoot : Fin 6 → Fin 40 := ![0, 13, 18, 23, 29, 34]
def faceCycleOneSteps : Fin 40 → ℕ := ![0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1]
theorem faceCycleOne (d e : Fin 40) :
    (face patchOne).SameCycle d e ↔ faceOne d = faceOne e := by
  apply sameCycle_iff_color (face patchOne) faceOne faceCycleOneRoot faceCycleOneSteps
  · change ∀ a : Fin 40, _
    unfold patchOne
    decide
  · change ∀ a : Fin 40, @Eq (Fin 40) _ _
    unfold patchOne
    decide

theorem cycleOne_fun : patchOne.turn.SameCycle =
    (fun d e => vertexOne d = vertexOne e) := by
  funext d e
  exact propext (cycleOne d e)

theorem faceCycleOne_fun : (face patchOne).SameCycle =
    (fun d e => faceOne d = faceOne e) := by
  funext d e
  exact propext (faceCycleOne d e)

theorem orbitOne_fun : orbit patchOne.turn =
    (fun d : Fin 40 => Finset.univ.filter (fun e => vertexOne d = vertexOne e)) := by
  funext d
  ext e
  simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and]
  exact cycleOne d e

theorem faceOrbitOne_fun : orbit (face patchOne) =
    (fun d : Fin 40 => Finset.univ.filter (fun e => faceOne d = faceOne e)) := by
  funext d
  ext e
  simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and]
  exact faceCycleOne d e


end OMA.A198014Work
