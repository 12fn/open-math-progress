import ExampleBase
namespace OMA.A198014Work
open OMA.S_oeis_a198014
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem orbitOne (d : Fin 40) : orbit patchOne.turn d =
    Finset.univ.filter (fun e => vertexOne e = vertexOne d) :=
  orbit_eq_color_fiber _ _ cycleOne d

theorem faceOrbitOne (d : Fin 40) : orbit (face patchOne) d =
    Finset.univ.filter (fun e => faceOne e = faceOne d) :=
  orbit_eq_color_fiber _ _ faceCycleOne d

theorem outsideOne : outside patchOne = Finset.univ.filter (fun e => faceOne e = 0) := by
  exact faceOrbitOne patchOne.root

theorem degreeOne (d : Fin 40) : degree patchOne d =
    (Finset.univ.filter (fun e => vertexOne e = vertexOne d)).card := by
  exact congrArg Finset.card (orbitOne d)

theorem insideOne : inside patchOne =
    (Finset.univ.image (fun i : Fin 6 => Finset.univ.filter (fun d => faceOne d = i))).erase
      (Finset.univ.filter (fun d => faceOne d = 0)) := by
  rw [inside,patchOne_orbits,outsideOne]
  rfl

theorem patchOne_vertices : 3 ≤ (orbits patchOne.turn).card := by
  rw [patchOne_vertex_count]
  decide

theorem patchOne_euler : (orbits patchOne.turn).card + (orbits (face patchOne)).card =
    patchOne.size / 2 + 2 := by
  rw [patchOne_vertex_count,patchOne_face_count]
  decide

theorem patchOne_face_simple : ∀ d e, (face patchOne).SameCycle d e →
    patchOne.turn.SameCycle d e → d = e := by
  have h : ∀ d e : Fin 40, faceOne d = faceOne e → vertexOne d = vertexOne e → d=e := by decide
  intro d e hf hv
  exact h d e ((faceCycleOne d e).mp hf) ((cycleOne d e).mp hv)

theorem patchOne_degrees : ∀ d, degree patchOne d = 3 ∨
    (degree patchOne d = 2 ∧ ∃ e ∈ outside patchOne, patchOne.turn.SameCycle d e) := by
  intro d
  rw [degreeOne d, outsideOne]
  have h : ∀ d : Fin 40,
      (Finset.univ.filter (fun e => vertexOne e = vertexOne d)).card = 3 ∨
      ((Finset.univ.filter (fun e => vertexOne e = vertexOne d)).card = 2 ∧
        ∃ e ∈ Finset.univ.filter (fun e => faceOne e = 0), vertexOne d = vertexOne e) := by decide
  rcases h d with hh | ⟨hh,e,he,hv⟩
  · exact Or.inl hh
  · exact Or.inr ⟨hh,e,he,(cycleOne d e).mpr hv⟩

theorem patchOne_face_sizes : ∀ F ∈ inside patchOne, F.card = 5 ∨ F.card = 6 := by
  intro F hF
  rw [insideOne] at hF
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hF)
  have hi : i ≠ 0 := by
    intro hi
    subst i
    exact (Finset.ne_of_mem_erase hF) rfl
  fin_cases i <;> first | contradiction | decide

theorem patchOne_pentagons : ((inside patchOne).filter (fun F => F.card = 5)).card = 3 := by
  rw [insideOne]
  unfold patchOne
  decide

theorem patchOne_rim : ∃ d ∈ outside patchOne, ∃ F ∈ inside patchOne,
    F.card = 5 ∧ patchOne.flip d ∈ F := by
  let F : Finset (Fin 40) := Finset.univ.filter (fun d : Fin 40 => faceOne d = (1 : Fin 6))
  rw [outsideOne,insideOne]
  refine ⟨(10 : Fin 40), by unfold patchOne; decide, F, ?_, ?_, ?_⟩
  · unfold patchOne
    decide
  · decide
  · unfold patchOne
    decide

theorem patchOne_boundary : ∃ d ∈ outside patchOne,
    boundaryWord patchOne d = boundary 1 ∨ boundaryWord patchOne d = (boundary 1).reverse := by
  refine ⟨(3 : Fin 40),?_,Or.inl ?_⟩
  · rw [outsideOne]
    unfold patchOne
    decide
  · unfold boundaryWord
    rw [outsideOne]
    have hh : ∀ j : ℕ, degree patchOne (((face patchOne)^j) (3 : Fin 40)) =
        (Finset.univ.filter (fun e => vertexOne e = vertexOne (((face patchOne)^j) (3 : Fin 40)))).card :=
      fun j => degreeOne _
    simp_rw [hh]
    unfold patchOne
    decide

theorem isPatchOne : IsPatch (boundary 1) patchOne :=
  ⟨patchOne_flip, patchOne_no_loops, patchOne_simple, connectedOne, patchOne_vertices,
    biconnectedOne, patchOne_euler, patchOne_face_simple, patchOne_degrees,
    patchOne_face_sizes, patchOne_pentagons, patchOne_rim, patchOne_boundary⟩

end OMA.A198014Work
