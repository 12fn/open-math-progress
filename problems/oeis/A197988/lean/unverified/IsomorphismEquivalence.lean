import Reflections

namespace OMA.S_oeis_a197988

lemma reverse_turn_inverse {M N : MapData} (e : Fin M.size ≃ Fin N.size)
    (ht : ∀ d, e (M.turn d)=N.turn.symm (e d)) (d : Fin M.size) :
    e (M.turn.symm d)=N.turn (e d) := by
  have hh := ht (M.turn.symm d)
  rw [M.turn.apply_symm_apply] at hh
  simpa only [N.turn.apply_symm_apply] using (congrArg N.turn hh).symm

lemma reverse_face_map {M N : MapData} {word : List ℕ} (hN : IsPatch word N)
    (e : Fin M.size ≃ Fin N.size)
    (hf : ∀ d, e (M.flip d)=N.flip (e d))
    (ht : ∀ d, e (M.turn d)=N.turn.symm (e d)) (d : Fin M.size) :
    N.flip (e (face M d))=(face N).symm (N.flip (e d)) := by
  change N.flip (e (M.turn (M.flip d)))=N.flip.symm (N.turn.symm (N.flip (e d)))
  rw [ht,hf,flip_inverse hN]

namespace RimReverseIsomorphism

def symm {M N : MapData} {word : List ℕ} (f : RimReverseIsomorphism M N)
    (hM : IsPatch word M) : RimReverseIsomorphism N M where
  equiv := f.equiv.symm
  flip_eq d := by
    apply f.equiv.injective
    rw [f.equiv.apply_symm_apply,f.flip_eq,f.equiv.apply_symm_apply]
  turn_eq d := by
    apply f.equiv.injective
    rw [f.equiv.apply_symm_apply,reverse_turn_inverse f.equiv f.turn_eq,
      f.equiv.apply_symm_apply]
  root_cycle := by
    have hf (d) : f.equiv.symm (N.flip d)=M.flip (f.equiv.symm d) := by
      apply f.equiv.injective
      rw [f.equiv.apply_symm_apply,f.flip_eq,f.equiv.apply_symm_apply]
    have ht (d) : f.equiv.symm (N.turn d)=M.turn.symm (f.equiv.symm d) := by
      apply f.equiv.injective
      rw [f.equiv.apply_symm_apply,reverse_turn_inverse f.equiv f.turn_eq,
        f.equiv.apply_symm_apply]
    have hh := map_perm_sameCycle (face N) (face M).symm
      (fun d => M.flip (f.equiv.symm d)) (reverse_face_map hM f.equiv.symm hf ht) f.root_cycle
    have hh' := Equiv.Perm.sameCycle_inv.mp hh
    rw [hf,f.equiv.symm_apply_apply,(hM.1 M.root).1] at hh'
    exact hh'.symm

end RimReverseIsomorphism

lemma isomorphic_refl (M : MapData) : Isomorphic M M := by
  exact ⟨Equiv.refl _,fun _ => rfl,Or.inl ⟨fun _ => rfl,Equiv.Perm.SameCycle.refl _ _⟩⟩

lemma isomorphic_symm {word : List ℕ} {M N : MapData} (hM : IsPatch word M)
    (h : Isomorphic M N) : Isomorphic N M := by
  obtain ⟨f|f⟩ := isomorphic_iff_signed.mp h
  · exact isomorphic_iff_signed.mpr ⟨Sum.inl f.symm⟩
  · exact isomorphic_iff_signed.mpr ⟨Sum.inr (f.symm hM)⟩

lemma isomorphic_trans {word : List ℕ} {M N P : MapData}
    (hP : IsPatch word P) (hMN : Isomorphic M N) (hNP : Isomorphic N P) :
    Isomorphic M P := by
  obtain ⟨f|f⟩ := isomorphic_iff_signed.mp hMN
  all_goals obtain ⟨g|g⟩ := isomorphic_iff_signed.mp hNP
  · refine ⟨f.equiv.trans g.equiv,?_,Or.inl ⟨?_,?_⟩⟩
    · intro d; exact (congrArg g.equiv (f.flip_eq d)).trans (g.flip_eq _)
    · intro d; exact (congrArg g.equiv (f.turn_eq d)).trans (g.turn_eq _)
    · exact (map_perm_sameCycle _ _ _ (directIsomorphism_preserves_face g.toDirectIsomorphism)
        f.root_cycle).trans g.root_cycle
  · refine ⟨f.equiv.trans g.equiv,?_,Or.inr ⟨?_,?_⟩⟩
    · intro d; exact (congrArg g.equiv (f.flip_eq d)).trans (g.flip_eq _)
    · intro d; exact (congrArg g.equiv (f.turn_eq d)).trans (g.turn_eq _)
    · have hh := map_perm_sameCycle (face N) (face P).symm
        (fun d => P.flip (g.equiv d)) (g.conjugates_face hP) f.root_cycle
      exact (Equiv.Perm.sameCycle_inv.mp hh).trans g.root_cycle
  · refine ⟨f.equiv.trans g.equiv,?_,Or.inr ⟨?_,?_⟩⟩
    · intro d; exact (congrArg g.equiv (f.flip_eq d)).trans (g.flip_eq _)
    · intro d
      change g.equiv (f.equiv (M.turn d))=P.turn.symm (g.equiv (f.equiv d))
      rw [f.turn_eq]
      apply P.turn.injective
      rw [P.turn.apply_symm_apply,← g.turn_eq,N.turn.apply_symm_apply]
    · have hh := map_perm_sameCycle _ _ _ (directIsomorphism_preserves_face g.toDirectIsomorphism)
        f.root_cycle
      rw [g.flip_eq] at hh
      exact hh.trans g.root_cycle
  · refine ⟨f.equiv.trans g.equiv,?_,Or.inl ⟨?_,?_⟩⟩
    · intro d; exact (congrArg g.equiv (f.flip_eq d)).trans (g.flip_eq _)
    · intro d
      change g.equiv (f.equiv (M.turn d))=P.turn (g.equiv (f.equiv d))
      rw [f.turn_eq,reverse_turn_inverse g.equiv g.turn_eq]
    · have hh := map_perm_sameCycle (face N) (face P).symm
        (fun d => P.flip (g.equiv d)) (g.conjugates_face hP) f.root_cycle
      have hh' := Equiv.Perm.sameCycle_inv.mp hh
      rw [g.flip_eq,(hP.1 _).1] at hh'
      exact hh'.trans g.root_cycle

lemma patch_isomorphic_equivalence (word : List ℕ) :
    Equivalence (fun M N : {M // IsPatch word M} => Isomorphic M.val N.val) := by
  refine ⟨fun M => isomorphic_refl M.val,fun {M N} h => isomorphic_symm M.property h,
    fun {M N P} h1 h2 => isomorphic_trans P.property h1 h2⟩

lemma class_eq_iff_isomorphic {word : List ℕ} (M N : {M // IsPatch word M}) :
    (Quot.mk _ M : Classes word)=Quot.mk _ N ↔ Isomorphic M.val N.val := by
  exact Quot.eq.trans (patch_isomorphic_equivalence word).eqvGen_iff

end OMA.S_oeis_a197988
