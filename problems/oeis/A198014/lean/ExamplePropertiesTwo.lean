import ExampleBaseTwo
namespace OMA.A198014Work
open OMA.S_oeis_a198014
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem orbitTwo (d : Fin 46) : orbit patchTwo.turn d =
    Finset.univ.filter (fun e => vertexTwo e = vertexTwo d) :=
  orbit_eq_color_fiber _ _ cycleTwo d

theorem faceOrbitTwo (d : Fin 46) : orbit (face patchTwo) d =
    Finset.univ.filter (fun e => faceTwo e = faceTwo d) :=
  orbit_eq_color_fiber _ _ faceCycleTwo d

theorem outsideTwo : outside patchTwo = Finset.univ.filter (fun e => faceTwo e = 0) := by
  exact faceOrbitTwo patchTwo.root

theorem degreeTwo (d : Fin 46) : degree patchTwo d =
    (Finset.univ.filter (fun e => vertexTwo e = vertexTwo d)).card := by
  exact congrArg Finset.card (orbitTwo d)

theorem insideTwo : inside patchTwo =
    (Finset.univ.image (fun i : Fin 7 => Finset.univ.filter (fun d => faceTwo d = i))).erase
      (Finset.univ.filter (fun d => faceTwo d = 0)) := by
  rw [inside,patchTwo_orbits,outsideTwo]
  rfl

theorem patchTwo_vertices : 3 ≤ (orbits patchTwo.turn).card := by
  rw [patchTwo_vertex_count]
  decide

theorem patchTwo_euler : (orbits patchTwo.turn).card + (orbits (face patchTwo)).card =
    patchTwo.size / 2 + 2 := by
  rw [patchTwo_vertex_count,patchTwo_face_count]
  decide

theorem patchTwo_face_simple : ∀ d e, (face patchTwo).SameCycle d e →
    patchTwo.turn.SameCycle d e → d = e := by
  have h : ∀ d e : Fin 46, faceTwo d = faceTwo e → vertexTwo d = vertexTwo e → d=e := by decide
  intro d e hf hv
  exact h d e ((faceCycleTwo d e).mp hf) ((cycleTwo d e).mp hv)

theorem patchTwo_degrees : ∀ d, degree patchTwo d = 3 ∨
    (degree patchTwo d = 2 ∧ ∃ e ∈ outside patchTwo, patchTwo.turn.SameCycle d e) := by
  intro d
  rw [degreeTwo d, outsideTwo]
  have h : ∀ d : Fin 46,
      (Finset.univ.filter (fun e => vertexTwo e = vertexTwo d)).card = 3 ∨
      ((Finset.univ.filter (fun e => vertexTwo e = vertexTwo d)).card = 2 ∧
        ∃ e ∈ Finset.univ.filter (fun e => faceTwo e = 0), vertexTwo d = vertexTwo e) := by decide
  rcases h d with hh | ⟨hh,e,he,hv⟩
  · exact Or.inl hh
  · exact Or.inr ⟨hh,e,he,(cycleTwo d e).mpr hv⟩

theorem patchTwo_face_sizes : ∀ F ∈ inside patchTwo, F.card = 5 ∨ F.card = 6 := by
  intro F hF
  rw [insideTwo] at hF
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hF)
  have hi : i ≠ 0 := by
    intro hi
    subst i
    exact (Finset.ne_of_mem_erase hF) rfl
  fin_cases i <;> first | contradiction | decide

theorem patchTwo_pentagons : ((inside patchTwo).filter (fun F => F.card = 5)).card = 3 := by
  rw [insideTwo]
  unfold patchTwo
  decide

theorem patchTwo_rim : ∃ d ∈ outside patchTwo, ∃ F ∈ inside patchTwo,
    F.card = 5 ∧ patchTwo.flip d ∈ F := by
  let F : Finset (Fin 46) := Finset.univ.filter (fun d : Fin 46 => faceTwo d = (1 : Fin 7))
  rw [outsideTwo,insideTwo]
  refine ⟨(11 : Fin 46), by unfold patchTwo; decide, F, ?_, ?_, ?_⟩
  · unfold patchTwo
    decide
  · decide
  · unfold patchTwo
    decide

theorem patchTwo_boundary : ∃ d ∈ outside patchTwo,
    boundaryWord patchTwo d = boundary 1 ∨ boundaryWord patchTwo d = (boundary 1).reverse := by
  refine ⟨(6 : Fin 46),?_,Or.inl ?_⟩
  · rw [outsideTwo]
    unfold patchTwo
    decide
  · unfold boundaryWord
    rw [outsideTwo]
    have hh : ∀ j : ℕ, degree patchTwo (((face patchTwo)^j) (6 : Fin 46)) =
        (Finset.univ.filter (fun e => vertexTwo e = vertexTwo (((face patchTwo)^j) (6 : Fin 46)))).card :=
      fun j => degreeTwo _
    simp_rw [hh]
    unfold patchTwo
    decide

theorem isPatchTwo : IsPatch (boundary 1) patchTwo :=
  ⟨patchTwo_flip, patchTwo_no_loops, patchTwo_simple, connectedTwo, patchTwo_vertices,
    biconnectedTwo, patchTwo_euler, patchTwo_face_simple, patchTwo_degrees,
    patchTwo_face_sizes, patchTwo_pentagons, patchTwo_rim, patchTwo_boundary⟩

end OMA.A198014Work
