import Rigidity
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem commuting_inverse {α β : Type*} (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : α → β) (hh : ∀ d, h (r d) = s (h d)) (d : α) :
    h (r.symm d) = s.symm (h d) := by
  apply s.injective
  rw [← hh,r.apply_symm_apply,s.apply_symm_apply]

theorem inverse_commuting {α β : Type*} (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : α ≃ β) (hh : ∀ d, h (r d) = s (h d)) (d : β) :
    h.symm (s d) = r (h.symm d) := by
  apply h.injective
  rw [h.apply_symm_apply,hh,h.apply_symm_apply]

theorem face_cycle_preserving {M N : MapData} (h : Fin M.size → Fin N.size)
    (hf : ∀ d, h (M.flip d) = N.flip (h d))
    (ht : ∀ d, h (M.turn d) = N.turn (h d))
    {d e : Fin M.size} (he : (face M).SameCycle d e) :
    (face N).SameCycle (h d) (h e) := by
  apply commuting_sameCycle (face M) (face N) h _ he
  intro d
  simp only [face,Equiv.Perm.mul_apply,ht,hf]

theorem face_cycle_reversing {M N : MapData} (h : Fin M.size → Fin N.size)
    (hMf : ∀ d, M.flip (M.flip d) = d)
    (hf : ∀ d, h (M.flip d) = N.flip (h d))
    (ht : ∀ d, h (M.turn d) = N.turn.symm (h d))
    {d e : Fin M.size} (he : (face M).SameCycle d e) :
    (face N).SameCycle (N.flip (h d)) (N.flip (h e)) := by
  have hstep : ∀ d, N.flip (h (face M d)) = (face N).symm (N.flip (h d)) := by
    intro d
    apply (face N).injective
    have hff : N.flip (N.flip (h d)) = h d := by rw [← hf,← hf,hMf]
    have hff' : N.flip (N.flip (h (face M d))) = h (face M d) := by rw [← hf,← hf,hMf]
    change N.turn (N.flip (N.flip (h (face M d)))) = _
    rw [hff',Equiv.apply_symm_apply]
    change N.turn (h (M.turn (M.flip d))) = N.flip (h d)
    rw [ht,N.turn.apply_symm_apply,hf]
  exact (commuting_sameCycle (face M) (face N).symm (fun d => N.flip (h d)) hstep he).of_inv

theorem isomorphic_refl (M : MapData) : Isomorphic M M := by
  exact ⟨Equiv.refl _,fun _ => rfl,Or.inl ⟨fun _ => rfl,Equiv.Perm.SameCycle.refl _ _⟩⟩

theorem isomorphic_trans {M N P : MapData}
    (hNf : ∀ d, N.flip (N.flip d) = d)
    (hPf : ∀ d, P.flip (P.flip d) = d)
    (hMN : Isomorphic M N) (hNP : Isomorphic N P) : Isomorphic M P := by
  obtain ⟨f,hff,htf⟩ := hMN
  obtain ⟨g,hgf,htg⟩ := hNP
  refine ⟨f.trans g,?_,?_⟩
  · intro d
    change g (f (M.flip d)) = P.flip (g (f d))
    rw [hff,hgf]
  · rcases htf with ⟨hft,hrf⟩ | ⟨hft,hrf⟩ <;>
      rcases htg with ⟨hgt,hrg⟩ | ⟨hgt,hrg⟩
    · left
      constructor
      · intro d
        change g (f (M.turn d)) = P.turn (g (f d))
        rw [hft,hgt]
      · exact (face_cycle_preserving g hgf hgt hrf).trans hrg
    · right
      constructor
      · intro d
        change g (f (M.turn d)) = P.turn.symm (g (f d))
        rw [hft,hgt]
      · exact (face_cycle_reversing g hNf hgf hgt hrf).trans hrg
    · right
      constructor
      · intro d
        change g (f (M.turn d)) = P.turn.symm (g (f d))
        rw [hft,commuting_inverse N.turn P.turn g hgt]
      · have hh := face_cycle_preserving g hgf hgt hrf
        rw [hgf] at hh
        exact hh.trans hrg
    · left
      constructor
      · intro d
        change g (f (M.turn d)) = P.turn (g (f d))
        rw [hft,commuting_inverse N.turn P.turn.symm g hgt]
        rfl
      · have hh := face_cycle_reversing g hNf hgf hgt hrf
        rw [hgf,hPf] at hh
        exact hh.trans hrg

theorem isomorphic_symm {M N : MapData}
    (hNf : ∀ d, N.flip (N.flip d) = d)
    (h : Isomorphic M N) : Isomorphic N M := by
  obtain ⟨f,hf,ht⟩ := h
  have hif := inverse_commuting M.flip N.flip f hf
  refine ⟨f.symm,hif,?_⟩
  rcases ht with ⟨ht,hr⟩ | ⟨ht,hr⟩
  · have hit := inverse_commuting M.turn N.turn f ht
    exact Or.inl ⟨hit,by simpa using (face_cycle_preserving f.symm hif hit hr).symm⟩
  · have hit : ∀ d, f.symm (N.turn d) = M.turn.symm (f.symm d) := by
      intro d
      have hh := inverse_commuting M.turn N.turn.symm f ht
      simpa using commuting_inverse N.turn.symm M.turn f.symm hh d
    refine Or.inr ⟨hit,?_⟩
    have hh := face_cycle_reversing f.symm hNf hif hit hr
    rw [hif,f.symm_apply_apply] at hh
    have hMf (d : Fin M.size) : M.flip (M.flip d) = d := by
      apply f.injective
      rw [hf,hf,hNf]
    rw [hMf] at hh
    exact hh.symm

theorem patch_isomorphic_equivalence (w : List ℕ) : Equivalence
    (fun P Q : {M : MapData // IsPatch w M} => Isomorphic P.val Q.val) := by
  refine ⟨fun M => isomorphic_refl M.val,?_,?_⟩
  · intro M N h
    exact isomorphic_symm (fun d => (N.property.1 d).1) h
  · intro M N P hMN hNP
    exact isomorphic_trans (fun d => (N.property.1 d).1) (fun d => (P.property.1 d).1) hMN hNP

end OMA.A198014Work
