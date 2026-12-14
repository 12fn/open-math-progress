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

def rootOne : Fin 17 → Fin 40 := ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def parentOne : Fin 17 → Fin 40 → Fin 40 := ![![0, 39, 38, 32, 31, 27, 25, 24, 21, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 23, 35, 22, 21, 7, 5, 29, 36, 37, 27, 3, 2, 38, 0, 17, 22, 33, 1, 0], ![0, 1, 38, 32, 31, 27, 26, 24, 21, 20, 16, 15, 14, 13, 11, 10, 18, 35, 35, 16, 8, 23, 36, 36, 21, 6, 5, 29, 37, 37, 27, 3, 2, 38, 34, 22, 28, 33, 1, 1], ![0, 1, 33, 32, 30, 27, 25, 24, 21, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 23, 35, 22, 21, 7, 5, 29, 36, 28, 27, 4, 2, 37, 0, 17, 22, 28, 33, 39], ![0, 39, 2, 31, 30, 27, 25, 24, 21, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 23, 35, 22, 21, 7, 5, 29, 36, 28, 27, 4, 3, 33, 0, 17, 22, 28, 38, 0], ![0, 39, 38, 3, 30, 27, 25, 24, 21, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 23, 35, 22, 21, 7, 5, 29, 36, 37, 27, 4, 32, 38, 0, 17, 22, 33, 1, 0], ![0, 39, 38, 32, 4, 27, 25, 24, 21, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 23, 35, 22, 21, 7, 5, 29, 36, 37, 27, 31, 2, 38, 0, 17, 22, 33, 1, 0], ![0, 39, 38, 32, 31, 5, 25, 24, 21, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 23, 35, 22, 21, 7, 6, 27, 36, 37, 30, 3, 2, 38, 0, 17, 22, 33, 1, 0], ![0, 39, 38, 32, 31, 27, 6, 24, 21, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 23, 35, 22, 21, 7, 26, 29, 36, 37, 27, 3, 2, 38, 0, 17, 22, 33, 1, 0], ![0, 39, 38, 32, 31, 27, 26, 7, 21, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 23, 35, 22, 21, 25, 5, 29, 36, 37, 27, 3, 2, 38, 0, 17, 22, 33, 1, 0], ![0, 39, 38, 32, 31, 27, 26, 25, 8, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 21, 35, 22, 24, 6, 5, 29, 36, 37, 27, 3, 2, 38, 0, 17, 22, 33, 1, 0], ![0, 39, 38, 32, 31, 27, 25, 24, 21, 9, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 20, 23, 35, 22, 21, 7, 5, 29, 36, 37, 27, 3, 2, 38, 0, 17, 22, 33, 1, 0], ![0, 39, 38, 32, 31, 27, 25, 24, 21, 20, 10, 14, 13, 0, 12, 11, 16, 34, 17, 19, 8, 23, 35, 22, 21, 7, 5, 29, 36, 37, 27, 3, 2, 38, 0, 17, 22, 33, 1, 0], ![0, 39, 38, 32, 31, 27, 25, 24, 21, 19, 16, 11, 13, 0, 12, 15, 18, 34, 17, 16, 9, 23, 35, 22, 21, 7, 5, 29, 36, 37, 27, 3, 2, 38, 0, 17, 22, 33, 1, 0], ![0, 39, 38, 32, 31, 27, 25, 24, 21, 19, 16, 15, 12, 0, 14, 10, 18, 34, 17, 16, 9, 23, 35, 22, 21, 7, 5, 29, 36, 37, 27, 3, 2, 38, 0, 17, 22, 33, 1, 0], ![0, 39, 38, 32, 31, 27, 26, 24, 20, 19, 15, 14, 13, 0, 12, 11, 10, 17, 18, 10, 9, 23, 36, 36, 21, 6, 5, 29, 37, 37, 27, 3, 2, 38, 0, 35, 28, 33, 1, 0], ![0, 39, 38, 32, 31, 27, 26, 24, 20, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 8, 22, 23, 8, 7, 5, 29, 37, 37, 27, 3, 2, 38, 0, 17, 36, 33, 1, 0], ![0, 39, 38, 32, 31, 30, 25, 24, 21, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 23, 35, 22, 21, 7, 6, 30, 28, 29, 4, 3, 2, 38, 0, 17, 22, 37, 1, 0]]
def heightOne : Fin 17 → Fin 40 → ℕ := ![![0, 2, 4, 6, 8, 8, 10, 8, 7, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 9, 7, 6, 6, 8, 7, 5, 4, 1, 3, 5, 5, 3, 1], ![0, 0, 2, 4, 6, 6, 8, 9, 8, 10, 10, 12, 14, 0, 13, 11, 9, 8, 8, 10, 9, 7, 6, 6, 8, 9, 7, 5, 4, 4, 6, 5, 3, 2, 0, 7, 5, 3, 1, 1], ![0, 0, 9, 11, 10, 9, 10, 8, 7, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 10, 8, 6, 7, 9, 11, 10, 8, 1, 3, 5, 7, 9, 0], ![0, 2, 0, 12, 10, 9, 10, 8, 7, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 10, 8, 6, 7, 9, 11, 13, 0, 1, 3, 5, 7, 0, 1], ![0, 2, 4, 0, 9, 8, 10, 8, 7, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 9, 7, 6, 6, 8, 10, 0, 4, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 0, 8, 10, 8, 7, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 9, 7, 6, 6, 8, 0, 5, 4, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 0, 10, 8, 7, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 11, 0, 6, 6, 0, 7, 5, 4, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 8, 0, 8, 7, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 0, 7, 6, 6, 8, 7, 5, 4, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 8, 10, 0, 7, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 0, 9, 7, 6, 6, 8, 7, 5, 4, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 8, 10, 12, 0, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 0, 4, 5, 0, 11, 9, 7, 6, 6, 8, 7, 5, 4, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 8, 10, 8, 7, 0, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 0, 6, 4, 5, 7, 9, 9, 7, 6, 6, 8, 7, 5, 4, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 8, 10, 8, 7, 9, 0, 4, 2, 1, 3, 5, 0, 2, 3, 0, 8, 6, 4, 5, 7, 9, 9, 7, 6, 6, 8, 7, 5, 4, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 8, 10, 8, 7, 6, 5, 0, 2, 1, 3, 0, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 9, 7, 6, 6, 8, 7, 5, 4, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 8, 10, 8, 7, 6, 5, 7, 0, 1, 0, 6, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 9, 7, 6, 6, 8, 7, 5, 4, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 8, 10, 11, 10, 8, 6, 4, 2, 1, 3, 5, 7, 0, 0, 7, 9, 9, 8, 8, 10, 11, 9, 7, 6, 6, 8, 7, 5, 4, 1, 0, 7, 5, 3, 1], ![0, 2, 4, 6, 8, 8, 10, 10, 8, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 9, 0, 0, 9, 11, 9, 7, 6, 6, 8, 7, 5, 4, 1, 3, 0, 5, 3, 1], ![0, 2, 4, 6, 8, 10, 10, 8, 7, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 11, 10, 0, 0, 9, 7, 5, 4, 1, 3, 5, 0, 3, 1]]

def allowedOne (v : Fin 17) (d : Fin 40) : Prop :=
  v.val = 0 ∨ (vertexOne d).val + 1 ≠ v.val

theorem descentOne : ∀ v d, allowedOne v d → d = rootOne v ∨
    (allowedOne v (parentOne v d) ∧ adjacent patchOne d (parentOne v d) ∧
      heightOne v (parentOne v d) < heightOne v d) := by
  simp only [allowedOne, adjacent, cycleOne]
  unfold patchOne
  decide

theorem connectedOne (d e : Fin 40) : Relation.ReflTransGen (adjacent patchOne) d e := by
  exact connected_of_descent (adjacent patchOne) (allowedOne 0) (rootOne 0)
    (parentOne 0) (heightOne 0)
    (adjacent_symm patchOne (fun d => (patchOne_flip d).1))
    (descentOne 0) d e (Or.inl rfl) (Or.inl rfl)

theorem biconnectedOne (v d e : Fin 40)
    (hd : ¬ patchOne.turn.SameCycle v d) (he : ¬ patchOne.turn.SameCycle v e) :
    Relation.ReflTransGen (avoiding patchOne v) d e := by
  let mode : Fin 17 := ⟨(vertexOne v).val+1, by omega⟩
  have allowed (a : Fin 40) : allowedOne mode a ↔ ¬ patchOne.turn.SameCycle v a := by
    simp only [allowedOne, cycleOne, mode]
    simp [Fin.ext_iff, eq_comm]
  apply connected_of_descent (avoiding patchOne v) (allowedOne mode) (rootOne mode)
    (parentOne mode) (heightOne mode)
    (avoiding_symm patchOne (fun d => (patchOne_flip d).1) v) _ d e
    ((allowed d).mpr hd) ((allowed e).mpr he)
  intro a ha
  rcases descentOne mode a ha with hh | ⟨hp,hs,hlt⟩
  · exact Or.inl hh
  · exact Or.inr ⟨hp,⟨(allowed a).mp ha,(allowed _).mp hp,hs⟩,hlt⟩

theorem vertexOne_surj : Function.Surjective vertexOne := by
  have hh : ∀ i, vertexOne (cycleOneRoot i) = i := by decide
  exact fun i => ⟨cycleOneRoot i,hh i⟩

theorem faceOne_surj : Function.Surjective faceOne := by
  have hh : ∀ i, faceOne (faceCycleOneRoot i) = i := by decide
  exact fun i => ⟨faceCycleOneRoot i,hh i⟩

theorem patchOne_vertex_count : (orbits patchOne.turn).card = 16 :=
  card_orbits_eq_of_color patchOne.turn vertexOne cycleOne vertexOne_surj

theorem patchOne_face_count : (orbits (face patchOne)).card = 6 :=
  card_orbits_eq_of_color (face patchOne) faceOne faceCycleOne faceOne_surj

theorem patchOne_orbits : orbits (face patchOne) =
    Finset.univ.image (fun i : Fin 6 => Finset.univ.filter (fun d => faceOne d = i)) :=
  orbits_eq_color_image (face patchOne) faceOne faceCycleOne faceOne_surj

theorem patchOne_vertices : 3 ≤ (orbits patchOne.turn).card := by
  rw [patchOne_vertex_count]
  decide

theorem patchOne_euler : (orbits patchOne.turn).card + (orbits (face patchOne)).card =
    patchOne.size / 2 + 2 := by
  rw [patchOne_vertex_count,patchOne_face_count]
  decide

theorem patchOne_face_simple : ∀ d e, (face patchOne).SameCycle d e →
    patchOne.turn.SameCycle d e → d = e := by
  rw [cycleOne_fun, faceCycleOne_fun]
  unfold patchOne
  decide

theorem patchOne_degrees : ∀ d, degree patchOne d = 3 ∨
    (degree patchOne d = 2 ∧ ∃ e ∈ outside patchOne, patchOne.turn.SameCycle d e) := by
  unfold degree outside
  rw [orbitOne_fun, faceOrbitOne_fun, cycleOne_fun]
  unfold patchOne
  decide

theorem patchOne_face_sizes : ∀ F ∈ inside patchOne, F.card = 5 ∨ F.card = 6 := by
  unfold inside outside
  rw [patchOne_orbits, faceOrbitOne_fun]
  unfold patchOne
  decide

theorem patchOne_pentagons : ((inside patchOne).filter (fun F => F.card = 5)).card = 3 := by
  unfold inside outside
  rw [patchOne_orbits, faceOrbitOne_fun]
  unfold patchOne
  decide

theorem patchOne_rim : ∃ d ∈ outside patchOne, ∃ F ∈ inside patchOne,
    F.card = 5 ∧ patchOne.flip d ∈ F := by
  unfold inside outside
  rw [patchOne_orbits, faceOrbitOne_fun]
  unfold patchOne
  decide

theorem patchOne_boundary : ∃ d ∈ outside patchOne,
    boundaryWord patchOne d = boundary 1 ∨ boundaryWord patchOne d = (boundary 1).reverse := by
  unfold boundaryWord degree outside
  rw [orbitOne_fun, faceOrbitOne_fun]
  unfold patchOne
  decide

theorem isPatchOne : IsPatch (boundary 1) patchOne :=
  ⟨patchOne_flip, patchOne_no_loops, patchOne_simple, connectedOne, patchOne_vertices,
    biconnectedOne, patchOne_euler, patchOne_face_simple, patchOne_degrees,
    patchOne_face_sizes, patchOne_pentagons, patchOne_rim, patchOne_boundary⟩

end OMA.A198014Work
