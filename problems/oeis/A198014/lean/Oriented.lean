import Mirror
namespace OMA.A198014Work
open OMA.S_oeis_a198014

def OrientedIso (M N : MapData) : Prop :=
  ∃ h : Fin M.size ≃ Fin N.size, (∀ d, h (M.flip d)=N.flip (h d)) ∧
    (∀ d, h (M.turn d)=N.turn (h d)) ∧ (face N).SameCycle (h M.root) N.root

theorem OrientedIso.toIso {M N : MapData} (h : OrientedIso M N) : Isomorphic M N := by
  obtain ⟨f,hf,ht,hr⟩ := h
  exact ⟨f,hf,Or.inl ⟨ht,hr⟩⟩

theorem OrientedIso.refl (M : MapData) : OrientedIso M M :=
  ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl,Equiv.Perm.SameCycle.refl _ _⟩

theorem OrientedIso.symm {M N : MapData} (h : OrientedIso M N) : OrientedIso N M := by
  obtain ⟨f,hf,ht,hr⟩ := h
  have hif := inverse_commuting M.flip N.flip f hf
  have hit := inverse_commuting M.turn N.turn f ht
  exact ⟨f.symm,hif,hit,by simpa using (face_cycle_preserving f.symm hif hit hr).symm⟩

theorem OrientedIso.trans {M N P : MapData} (h : OrientedIso M N) (k : OrientedIso N P) :
    OrientedIso M P := by
  obtain ⟨f,hf,ht,hr⟩ := h
  obtain ⟨g,kf,kt,kr⟩ := k
  exact ⟨f.trans g,fun d => by change g (f (M.flip d))=P.flip (g (f d)); rw [hf,kf],
    fun d => by change g (f (M.turn d))=P.turn (g (f d)); rw [ht,kt],
    (face_cycle_preserving g kf kt hr).trans kr⟩

theorem negative_face_iff {N : MapData} (hf : ∀ d, N.flip (N.flip d)=d) (d : Fin N.size) :
    (face N).SameCycle (N.flip d) N.root ↔
      (face (mirror N)).SameCycle d (mirror N).root := by
  rw [mirror_face_cycle hf]
  have hd : face N (N.flip d)=N.turn d := by simp [face,Equiv.Perm.mul_apply,hf]
  change (face N).SameCycle (N.flip d) N.root ↔
    (face N).SameCycle (N.turn d) (face N N.root)
  rw [← hd]
  constructor
  · exact fun hh => hh.apply_left.apply_right
  · intro hh
    simpa using hh.symm_apply_left.symm_apply_right

theorem isomorphic_iff_oriented_or_mirror {M N : MapData}
    (hf : ∀ d, N.flip (N.flip d)=d) :
    Isomorphic M N ↔ OrientedIso M N ∨ OrientedIso M (mirror N) := by
  constructor
  · rintro ⟨f,hf',ht⟩
    rcases ht with ⟨ht,hr⟩ | ⟨ht,hr⟩
    · exact Or.inl ⟨f,hf',ht,hr⟩
    · exact Or.inr ⟨f,hf',ht,(negative_face_iff hf _).mp hr⟩
  · rintro (h | h)
    · exact h.toIso
    · obtain ⟨f,hf',ht,hr⟩ := h
      exact ⟨f,hf',Or.inr ⟨ht,(negative_face_iff hf _).mpr hr⟩⟩

theorem OrientedIso.mirror {M N : MapData} (hfN : ∀ d, N.flip (N.flip d)=d)
    (h : OrientedIso M N) : OrientedIso (mirror M) (mirror N) := by
  obtain ⟨f,hf,ht,hr⟩ := h
  refine ⟨f,hf,commuting_inverse M.turn N.turn f ht,?_⟩
  rw [mirror_face_cycle hfN]
  have hh := hr.apply_left.apply_right
  change (face N).SameCycle (N.turn (f (M.flip M.root))) (N.turn (N.flip N.root))
  rw [hf]
  exact hh

abbrev Patch (w : List ℕ) := {M : MapData // IsPatch w M}

def orientedSetoid (w : List ℕ) : Setoid (Patch w) where
  r P Q := OrientedIso P.val Q.val
  iseqv := ⟨fun P => OrientedIso.refl P.val,fun h => h.symm,fun h k => h.trans k⟩

def OrientedClasses (w : List ℕ) := Quotient (orientedSetoid w)

def patchMirror {w : List ℕ} (P : Patch w) : Patch w := ⟨mirror P.val,mirror_isPatch P.property⟩

theorem patchMirror_involutive (w : List ℕ) : Function.Involutive (@patchMirror w) := by
  intro P
  apply Subtype.ext
  exact mirror_mirror (fun d => (P.property.1 d).1)

def reflectClass (w : List ℕ) : OrientedClasses w → OrientedClasses w :=
  Quotient.map patchMirror (fun P Q h => h.mirror (fun d => (Q.property.1 d).1))

theorem reflectClass_involutive (w : List ℕ) : Function.Involutive (reflectClass w) := by
  intro c
  refine Quotient.inductionOn c ?_
  intro P
  change Quotient.mk (orientedSetoid w) (patchMirror (patchMirror P))=Quotient.mk _ P
  rw [patchMirror_involutive w]

def forgetOrientation (w : List ℕ) : OrientedClasses w → Classes w :=
  Quotient.lift (fun P => Quot.mk _ P) (fun P Q h => Quot.sound h.toIso)

theorem forgetOrientation_reflect (w : List ℕ) (c : OrientedClasses w) :
    forgetOrientation w (reflectClass w c)=forgetOrientation w c := by
  refine Quotient.inductionOn c ?_
  intro P
  exact (Quot.sound (r := fun P Q : Patch w => Isomorphic P.val Q.val) (mirror_isomorphic P.val)).symm

end OMA.A198014Work
