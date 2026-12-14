import Oriented
import TwoClasses
namespace OMA.A198014Work
open OMA.S_oeis_a198014
set_option allowUnsafeReducibility true in
attribute [local reducible] patchOne patchTwo
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem canonical_start_preserved {M N : MapData} {n : ℕ}
    (hM : IsPatch (boundary n) M) (hN : IsPatch (boundary n) N) (hn : 0<n)
    (h : Fin M.size ≃ Fin N.size)
    (hf : ∀ d, h (M.flip d)=N.flip (h d))
    (ht : ∀ d, h (M.turn d)=N.turn (h d))
    (hr : (face N).SameCycle (h M.root) N.root)
    {d : Fin M.size} {e : Fin N.size}
    (hd : d ∈ outside M) (he : e ∈ outside N)
    (hdw : boundaryWord M d=boundary n) (hew : boundaryWord N e=boundary n) : h d=e := by
  apply canonical_start_unique hN hn _ he _ hew
  · exact mem_orbit.mpr (hr.symm.trans (face_cycle_preserving h hf ht (mem_orbit.mp hd)))
  · exact (boundaryWord_preserved h hf ht
      ((outside_card_boundary hN).trans (outside_card_boundary hM).symm) d).trans hdw

theorem mirror_face_card {M : MapData} (hf : ∀ d, M.flip (M.flip d)=d) (d : Fin M.size) :
    (orbit (face (mirror M)) d).card=(orbit (face M) (M.turn d)).card := by
  rw [← orbit_inverse (face M) (M.turn d),
    orbit_image_of_commuting (face (mirror M)) (face M).symm M.turn (mirror_face_commute hf),
    Finset.card_image_of_injective _ M.turn.injective]

theorem patchOne_start : (3 : Fin 40) ∈ outside patchOne ∧
    boundaryWord patchOne 3=boundary 1 := by
  constructor
  · rw [outsideOne]
    unfold patchOne
    decide
  · unfold boundaryWord
    rw [outsideOne]
    simp_rw [degreeOne]
    unfold patchOne
    decide

theorem mirrorOne_start : (25 : Fin 40) ∈ outside (mirror patchOne) ∧
    boundaryWord (mirror patchOne) 25=boundary 1 := by
  constructor
  · rw [mirror_outside_mem (fun d => (patchOne_flip d).1),outsideOne]
    unfold patchOne
    decide
  · unfold boundaryWord
    rw [mirror_outside (fun d => (patchOne_flip d).1),Finset.card_image_of_injective _ patchOne.turn.symm.injective,outsideOne]
    simp_rw [mirror_degree,degreeOne]
    unfold patchOne
    decide

theorem patchOne_chiral : ¬ OrientedIso patchOne (mirror patchOne) := by
  rintro ⟨h,hf,ht,hr⟩
  have hd : h 3=25 := canonical_start_preserved isPatchOne (mirror_isPatch isPatchOne)
    (by decide) h hf ht hr patchOne_start.1 mirrorOne_start.1 patchOne_start.2 mirrorOne_start.2
  have hface (d : Fin 40) : h (face patchOne d)=face (mirror patchOne) (h d) := by
    simp only [face,Equiv.Perm.mul_apply,ht,hf]
  have hc := congrArg Finset.card
    (orbit_image_of_commuting (face patchOne) (face (mirror patchOne)) h hface (patchOne.flip 3))
  rw [hf,hd,Finset.card_image_of_injective _ h.injective,
    mirror_face_card (fun d => (patchOne_flip d).1),faceOrbitOne,faceOrbitOne] at hc
  have h5 : (Finset.univ.filter (fun e => faceOne e=faceOne (patchOne.flip 3))).card=5 := by
    unfold patchOne
    decide
  have h6 : (Finset.univ.filter (fun e => faceOne e=faceOne (patchOne.turn (patchOne.flip 25)))).card=6 := by
    unfold patchOne
    decide
  rw [h5,h6] at hc
  omega

def reflectionTwo : Equiv.Perm (Fin 46) where
  toFun := ![43, 44, 45, 13, 14, 37, 38, 39, 31, 32, 33, 25, 26, 3, 4, 28, 21, 42, 23, 29, 35, 16, 41, 18, 36, 11, 12, 40, 15, 19, 30, 8, 9, 10, 34, 20, 24, 5, 6, 7, 27, 22, 17, 0, 1, 2]
  invFun := ![43, 44, 45, 13, 14, 37, 38, 39, 31, 32, 33, 25, 26, 3, 4, 28, 21, 42, 23, 29, 35, 16, 41, 18, 36, 11, 12, 40, 15, 19, 30, 8, 9, 10, 34, 20, 24, 5, 6, 7, 27, 22, 17, 0, 1, 2]
  left_inv := by decide
  right_inv := by decide

theorem patchTwo_symmetric : OrientedIso patchTwo (mirror patchTwo) := by
  refine ⟨reflectionTwo,?_,?_,?_⟩
  · unfold patchTwo reflectionTwo
    decide
  · unfold patchTwo reflectionTwo
    decide
  · rw [mirror_face_cycle (fun d => (patchTwo_flip d).1),faceCycleTwo]
    unfold patchTwo reflectionTwo
    decide

end OMA.A198014Work
