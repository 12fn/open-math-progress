import FirstBoundary
import Sample

namespace OMA.S_oeis_a197988

namespace CanonicalOne

def turn : Equiv.Perm (Fin 24) where
  toFun := ![9,10,18,12,13,19,15,16,20,0,1,2,3,4,5,6,7,8,11,14,17,22,23,21]
  invFun := ![9,10,11,12,13,14,15,16,17,0,1,18,3,4,19,6,7,20,2,5,8,23,21,22]
  left_inv := by decide
  right_inv := by decide

def flip : Equiv.Perm (Fin 24) where
  toFun := ![10,11,12,13,14,15,16,17,9,8,0,1,2,3,4,5,6,7,21,22,23,18,19,20]
  invFun := ![10,11,12,13,14,15,16,17,9,8,0,1,2,3,4,5,6,7,21,22,23,18,19,20]
  left_inv := by decide
  right_inv := by decide

abbrev map : MapData := ⟨24,flip,turn,0⟩

end CanonicalOne

namespace FirstFrame
variable {M : MapData} (B : FirstFrame M)

def canonicalMap : Fin 24 → Fin M.size := ![B.x 0,B.x 1,B.x 2,B.x 3,B.x 4,B.x 5,B.x 6,B.x 7,B.x 8,M.turn.symm (B.x 0),M.turn.symm (B.x 1),M.turn.symm (B.x 2),M.turn.symm (B.x 3),M.turn.symm (B.x 4),M.turn.symm (B.x 5),M.turn.symm (B.x 6),M.turn.symm (B.x 7),M.turn.symm (B.x 8),M.turn (B.corner 0),M.turn (B.corner 1),M.turn (B.corner 2),B.inward 0,B.inward 1,B.inward 2]

lemma inward_turn (hM : IsPatch (boundary 1) M) (i : Fin 3) :
    M.turn (B.inward i)=B.inward (i+1) := by
  apply B.all_arcs_pentagonal hM
  obtain ⟨j,hj⟩ := B.rim_supplies_pentagon hM
  exact ⟨j,B.arc_pentagon hM j hj⟩

lemma canonicalMap_turn (hM : IsPatch (boundary 1) M) :
    ∀ d, B.canonicalMap (CanonicalOne.map.turn d)=M.turn (B.canonicalMap d) := by
  intro d
  fin_cases d
  · change M.turn.symm (B.x 0)=M.turn (B.x 0)
    apply degree_two_inverse
    simpa using B.valence 0
  · change M.turn.symm (B.x 1)=M.turn (B.x 1)
    apply degree_two_inverse
    simpa using B.valence 1
  · rfl
  · change M.turn.symm (B.x 3)=M.turn (B.x 3)
    apply degree_two_inverse
    simpa using B.valence 3
  · change M.turn.symm (B.x 4)=M.turn (B.x 4)
    apply degree_two_inverse
    simpa using B.valence 4
  · rfl
  · change M.turn.symm (B.x 6)=M.turn (B.x 6)
    apply degree_two_inverse
    simpa using B.valence 6
  · change M.turn.symm (B.x 7)=M.turn (B.x 7)
    apply degree_two_inverse
    simpa using B.valence 7
  · rfl
  · exact (M.turn.apply_symm_apply _).symm
  · exact (M.turn.apply_symm_apply _).symm
  · exact (M.turn.apply_symm_apply _).symm
  · exact (M.turn.apply_symm_apply _).symm
  · exact (M.turn.apply_symm_apply _).symm
  · exact (M.turn.apply_symm_apply _).symm
  · exact (M.turn.apply_symm_apply _).symm
  · exact (M.turn.apply_symm_apply _).symm
  · exact (M.turn.apply_symm_apply _).symm
  · change M.turn.symm (B.corner 0)=M.turn (M.turn (B.corner 0))
    apply M.turn.injective
    rw [M.turn.apply_symm_apply,degree_three_turn_thrice (B.corner_degree 0)]
  · change M.turn.symm (B.corner 1)=M.turn (M.turn (B.corner 1))
    apply M.turn.injective
    rw [M.turn.apply_symm_apply,degree_three_turn_thrice (B.corner_degree 1)]
  · change M.turn.symm (B.corner 2)=M.turn (M.turn (B.corner 2))
    apply M.turn.injective
    rw [M.turn.apply_symm_apply,degree_three_turn_thrice (B.corner_degree 2)]
  · have hh := B.inward_turn hM 0
    rw [show (0:Fin 3)+1=1 by decide] at hh
    exact hh.symm
  · have hh := B.inward_turn hM 1
    rw [show (1:Fin 3)+1=2 by decide] at hh
    exact hh.symm
  · have hh := B.inward_turn hM 2
    rw [show (2:Fin 3)+1=0 by decide] at hh
    exact hh.symm

lemma canonicalMap_flip (hM : IsPatch (boundary 1) M) :
    ∀ d, B.canonicalMap (CanonicalOne.map.flip d)=M.flip (B.canonicalMap d) := by
  intro d
  fin_cases d
  · have hh := B.flip_boundary 0
    rw [show (0:Fin 9)+1=1 by decide] at hh
    exact hh.symm
  · have hh := B.flip_boundary 1
    rw [show (1:Fin 9)+1=2 by decide] at hh
    exact hh.symm
  · have hh := B.flip_boundary 2
    rw [show (2:Fin 9)+1=3 by decide] at hh
    exact hh.symm
  · have hh := B.flip_boundary 3
    rw [show (3:Fin 9)+1=4 by decide] at hh
    exact hh.symm
  · have hh := B.flip_boundary 4
    rw [show (4:Fin 9)+1=5 by decide] at hh
    exact hh.symm
  · have hh := B.flip_boundary 5
    rw [show (5:Fin 9)+1=6 by decide] at hh
    exact hh.symm
  · have hh := B.flip_boundary 6
    rw [show (6:Fin 9)+1=7 by decide] at hh
    exact hh.symm
  · have hh := B.flip_boundary 7
    rw [show (7:Fin 9)+1=8 by decide] at hh
    exact hh.symm
  · have hh := B.flip_boundary 8
    rw [show (8:Fin 9)+1=0 by decide] at hh
    exact hh.symm
  · have hh := B.flip_boundary 8
    rw [show (8:Fin 9)+1=0 by decide] at hh
    change B.x 8=M.flip (M.turn.symm (B.x 0))
    rw [← hh,(hM.1 (B.x 8)).1]
  · have hh := B.flip_boundary 0
    rw [show (0:Fin 9)+1=1 by decide] at hh
    change B.x 0=M.flip (M.turn.symm (B.x 1))
    rw [← hh,(hM.1 (B.x 0)).1]
  · have hh := B.flip_boundary 1
    rw [show (1:Fin 9)+1=2 by decide] at hh
    change B.x 1=M.flip (M.turn.symm (B.x 2))
    rw [← hh,(hM.1 (B.x 1)).1]
  · have hh := B.flip_boundary 2
    rw [show (2:Fin 9)+1=3 by decide] at hh
    change B.x 2=M.flip (M.turn.symm (B.x 3))
    rw [← hh,(hM.1 (B.x 2)).1]
  · have hh := B.flip_boundary 3
    rw [show (3:Fin 9)+1=4 by decide] at hh
    change B.x 3=M.flip (M.turn.symm (B.x 4))
    rw [← hh,(hM.1 (B.x 3)).1]
  · have hh := B.flip_boundary 4
    rw [show (4:Fin 9)+1=5 by decide] at hh
    change B.x 4=M.flip (M.turn.symm (B.x 5))
    rw [← hh,(hM.1 (B.x 4)).1]
  · have hh := B.flip_boundary 5
    rw [show (5:Fin 9)+1=6 by decide] at hh
    change B.x 5=M.flip (M.turn.symm (B.x 6))
    rw [← hh,(hM.1 (B.x 5)).1]
  · have hh := B.flip_boundary 6
    rw [show (6:Fin 9)+1=7 by decide] at hh
    change B.x 6=M.flip (M.turn.symm (B.x 7))
    rw [← hh,(hM.1 (B.x 6)).1]
  · have hh := B.flip_boundary 7
    rw [show (7:Fin 9)+1=8 by decide] at hh
    change B.x 7=M.flip (M.turn.symm (B.x 8))
    rw [← hh,(hM.1 (B.x 7)).1]
  · rfl
  · rfl
  · rfl
  · exact (hM.1 (M.turn (B.corner 0))).1.symm
  · exact (hM.1 (M.turn (B.corner 1))).1.symm
  · exact (hM.1 (M.turn (B.corner 2))).1.symm

lemma canonicalMap_surjective (hM : IsPatch (boundary 1) M) : Function.Surjective B.canonicalMap :=
  map_connected_surjective (M:=CanonicalOne.map) (N:=M) hM.2.2.2.1 B.canonicalMap (B.canonicalMap_turn hM) (B.canonicalMap_flip hM)

include B in
lemma size_eq_twenty_four (hM : IsPatch (boundary 1) M) : M.size=24 := by
  have hlow := size_lower_bound hM
  have hupp := Fintype.card_le_of_surjective _ (B.canonicalMap_surjective hM)
  simp only [Fintype.card_fin] at hupp
  omega

lemma canonicalMap_bijective (hM : IsPatch (boundary 1) M) : Function.Bijective B.canonicalMap := by
  have hs := B.canonicalMap_surjective hM
  refine ⟨?_,hs⟩
  exact hs.injective_of_finite (finCongr (B.size_eq_twenty_four hM).symm)

noncomputable def canonicalEquiv (hM : IsPatch (boundary 1) M) : Fin 24 ≃ Fin M.size :=
  Equiv.ofBijective B.canonicalMap (B.canonicalMap_bijective hM)

end FirstFrame

lemma size_first_patch {M : MapData} (hM : IsPatch (boundary 1) M) : M.size=24 := by
  obtain ⟨B⟩ := exists_firstFrame hM
  exact B.size_eq_twenty_four hM

lemma finite_classes_one : Finite (Classes (boundary 1)) :=
  finite_classes_of_bound _ 24 (fun _ h => (size_first_patch h).le)

lemma first_patches_isomorphic {M N : MapData}
    (hM : IsPatch (boundary 1) M) (hN : IsPatch (boundary 1) N) : Isomorphic M N := by
  obtain ⟨B⟩ := exists_firstFrame hM
  obtain ⟨C⟩ := exists_firstFrame hN
  let e := B.canonicalEquiv hM
  let f := C.canonicalEquiv hN
  let h := e.symm.trans f
  have heturn : ∀ d, e (CanonicalOne.map.turn d)=M.turn (e d) := B.canonicalMap_turn hM
  have heflip : ∀ d, e (CanonicalOne.map.flip d)=M.flip (e d) := B.canonicalMap_flip hM
  have hfturn : ∀ d, f (CanonicalOne.map.turn d)=N.turn (f d) := C.canonicalMap_turn hN
  have hfflip : ∀ d, f (CanonicalOne.map.flip d)=N.flip (f d) := C.canonicalMap_flip hN
  have hiturn (d) : e.symm (M.turn d)=CanonicalOne.map.turn (e.symm d) := by
    apply e.injective
    rw [e.apply_symm_apply,heturn,e.apply_symm_apply]
  have hiflip (d) : e.symm (M.flip d)=CanonicalOne.map.flip (e.symm d) := by
    apply e.injective
    rw [e.apply_symm_apply,heflip,e.apply_symm_apply]
  have hturn (d) : h (M.turn d)=N.turn (h d) := by
    change f (e.symm (M.turn d))=N.turn (f (e.symm d))
    rw [hiturn,hfturn]
  have hflip (d) : h (M.flip d)=N.flip (h d) := by
    change f (e.symm (M.flip d))=N.flip (f (e.symm d))
    rw [hiflip,hfflip]
  refine ⟨h,hflip,Or.inl ⟨hturn,?_⟩⟩
  have hrM : (face M).SameCycle (e 0) M.root := ((mem_orbit _ _ _).1 (B.onBoundary 0)).symm
  have hrN : (face N).SameCycle (f 0) N.root := ((mem_orbit _ _ _).1 (C.onBoundary 0)).symm
  have hface (d) : h (face M d)=face N (h d) := by
    simp only [face,Equiv.Perm.mul_apply,hturn,hflip]
  have hh := map_perm_sameCycle (face M) (face N) h hface hrM
  have he0 : h (e 0)=f 0 := by simp [h]
  rw [he0] at hh
  exact hh.symm.trans hrN

lemma classes_one_subsingleton : Subsingleton (Classes (boundary 1)) := by
  constructor
  intro a b
  induction a using Quot.inductionOn with
  | h a =>
    induction b using Quot.inductionOn with
    | h b => exact Quot.sound (first_patches_isomorphic a.property b.property)

lemma card_classes_one : Nat.card (Classes (boundary 1))=1 := by
  let := classes_one_subsingleton
  let := classes_one_nonempty
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

end OMA.S_oeis_a197988
